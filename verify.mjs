// Checks IRL's Lean proofs with nothing but the pinned Lean release and bubblewrap, as IRL's own gate does
// (lean/README.md has every step by hand):
//
//   node verify.mjs axioms   every theorem the record names is in the build and rests on at most Lean's three
//                            standard axioms (propext, Classical.choice, Quot.sound): no sorry, nothing custom
//   node verify.mjs axioms cosmos   the same for cosmos/ (run `lake build` in cosmos/ first)
//   node verify.mjs judge    Lean's comparator judges every open-problem solution and every guard in targets/
//                            against a challenge restating each statement unproved, in a bubblewrap sandbox, with
//                            --paranoid (six kernels); then two planted bad solutions must each be refused
//
// Run `lake build` in lean/ first, with the release's bin directory on PATH (`lake` must be found).
//
// The judge below is IRL's scripts/lean-judge.mjs with only its two paths changed. The practice of judging a
// submission against a trusted copy of its statement is bigospeedrun/verifier's; the tool is Lean's.
import { spawnSync } from "node:child_process";
import { cpSync, existsSync, mkdtempSync, readdirSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join } from "node:path";

const lean = new URL("./lean/", import.meta.url).pathname;
const cosmos = new URL("./cosmos/", import.meta.url).pathname;
const targets = new URL("./targets/", import.meta.url).pathname;
const STANDARD = ["propext", "Classical.choice", "Quot.sound"];

/** The sandbox the comparator needs, or null when it isn't installed. */
export function bwrapVersion() {
  const r = spawnSync(process.env.COMPARATOR_BWRAP || "bwrap", ["--version"], { encoding: "utf8" });
  return r.status === 0 ? r.stdout.trim() : null;
}

/** The guards on the statements (targets/Guards.lean): each theorem's name and its signature, which the
challenge restates unproved. A guard's statement is its own specification; the judge checks its proof. */
export function guards() {
  const src = readFileSync(join(targets, "Guards.lean"), "utf8");
  return [...src.matchAll(/^theorem (\w+)([\s\S]*?):= by/gm)].map((m) => ({ name: `IRL.Targets.Guards.${m[1]}`, signature: m[2].trimEnd() }));
}

/** The solutions present, as the theorem names the challenge restates. */
export function solutionNames() {
  return readdirSync(join(targets, "Solutions"))
    .filter((f) => /^OP\d{3}\.lean$/.test(f))
    .sort()
    .map((f) => f.slice(0, -".lean".length));
}

/** `plant` replaces one solution file's text, to show the judge says no (`refusals` below). */
export function judge({ bin, paranoid = true, plant = null }) {
  const sandbox = bwrapVersion();
  if (!sandbox) return { ok: false, missing: "bwrap", out: "the judge needs bubblewrap: sudo apt-get install bubblewrap" };
  const problems = solutionNames();
  const guarded = guards();
  const names = [...problems.map((p) => `IRL.Targets.${p}.solves`), ...guarded.map((g) => g.name)];
  const dir = mkdtempSync(join(tmpdir(), "irl-judge-"));
  const started = Date.now();
  try {
    cpSync(join(lean, "Irl"), join(dir, "Irl"), { recursive: true });
    cpSync(join(lean, "Irl.lean"), join(dir, "Irl.lean"));
    cpSync(join(lean, "lean-toolchain"), join(dir, "lean-toolchain"));
    if (existsSync(join(lean, ".lake", "build"))) cpSync(join(lean, ".lake", "build"), join(dir, ".lake", "build"), { recursive: true });
    cpSync(join(targets, "Targets.lean"), join(dir, "Targets.lean"));
    for (const p of problems) cpSync(join(targets, "Solutions", `${p}.lean`), join(dir, "Solutions", `${p}.lean`));
    cpSync(join(targets, "Guards.lean"), join(dir, "Guards.lean"));
    if (plant) writeFileSync(join(dir, "Solutions", `${plant.problem}.lean`), plant.text);
    writeFileSync(
      join(dir, "lakefile.toml"),
      ['name = "irljudge"', 'defaultTargets = ["Challenge", "Solution"]', ""]
        // A misspelled name in a statement must fail, not become a variable.
        .concat(["[leanOptions]", "autoImplicit = false", "relaxedAutoImplicit = false", ""])
        .concat(["Irl", "Targets", "Guards", "Challenge", "Solution"].flatMap((n) => ["[[lean_lib]]", `name = "${n}"`, ""]))
        .concat(["[[lean_lib]]", 'name = "Solutions"', 'globs = ["Solutions.+"]', ""])
        .join("\n"),
    );
    writeFileSync(
      join(dir, "lake-manifest.json"),
      `${JSON.stringify({ version: "1.3.0", packagesDir: ".lake/packages", packages: [], name: "irljudge", lakeDir: ".lake", fixedToolchain: false })}\n`,
    );
    // The challenge: each problem's Target, unproved. The comparator checks the solution's theorem of the same name
    // has exactly this type, with every definition it mentions the same in both environments.
    writeFileSync(
      join(dir, "Challenge.lean"),
      [
        "import Targets",
        ...problems.map((p) => `theorem IRL.Targets.${p}.solves : IRL.Targets.${p}.Target := sorry`),
        "open Irl IRL.Targets",
        ...guarded.map((g) => `theorem ${g.name}${g.signature} := sorry`),
        "",
      ].join("\n"),
    );
    writeFileSync(join(dir, "Solution.lean"), [...problems.map((p) => `import Solutions.${p}`), "import Guards", ""].join("\n"));
    writeFileSync(
      join(dir, "comparator.json"),
      `${JSON.stringify({ challenge_module: "Challenge", solution_module: "Solution", theorem_names: names, permitted_axioms: ["propext", "Quot.sound", "Classical.choice"] })}\n`,
    );
    const r = spawnSync(join(bin, "lake"), ["comparator", ...(paranoid ? ["--paranoid"] : [])], {
      cwd: dir,
      env: { ...process.env, PATH: `${bin}:${process.env.PATH}` },
      encoding: "utf8",
      maxBuffer: 1 << 28,
    });
    const out = (r.stdout ?? "") + (r.stderr ?? "");
    const kernels = [...out.matchAll(/^(.+) kernel accepts the solution$/gm)].map((m) => m[1]);
    const checked = out.match(/^checked (\d+) declarations$/m); // lean4lean counts what it checked
    return {
      ok: r.status === 0 && out.includes("Your solution is okay!"),
      sandbox,
      solutions: names.filter((n) => n.endsWith(".solves")),
      guards: guarded.map((g) => g.name),
      kernels,
      declarations: checked ? Number(checked[1]) : null,
      ms: Date.now() - started,
      out,
    };
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

/** The judge is shown to say no: a solution proving a different statement under the right name, and one resting on
an axiom of its own, are each planted in place of IRL-001's and must be refused, for the reason given. */
export function refusals({ bin }) {
  const plants = [
    { why: "a different statement", expect: "statement do not match",
      text: "import Irl\nimport «Targets»\nnamespace IRL.Targets.OP001\ntheorem solves : True := trivial\nend IRL.Targets.OP001\n" },
    { why: "an added axiom", expect: "Illegal axiom",
      text: "import Irl\nimport «Targets»\nnamespace IRL.Targets.OP001\naxiom cheat : Target\ntheorem solves : Target := cheat\nend IRL.Targets.OP001\n" },
  ];
  return plants.map(({ why, expect, text }) => {
    const v = judge({ bin, paranoid: false, plant: { problem: "OP001", text } });
    return { why, refused: !v.ok && v.out.includes(expect) };
  });
}

// ---- the command line ----------------------------------------------------------------------------------------------
function lakeBin() {
  const r = spawnSync("sh", ["-c", "command -v lake"], { encoding: "utf8" });
  if (r.status !== 0) {
    console.error("lake isn't on PATH: put the Lean release's bin directory first (lean/README.md, step 1)");
    process.exit(2);
  }
  return dirname(r.stdout.trim());
}

function axioms(bin, dir = lean) {
  const record = JSON.parse(readFileSync(join(dir, "results.json"), "utf8"));
  const r = spawnSync(join(bin, "lake"), ["env", "lean", "Check.lean"], { cwd: dir, encoding: "utf8", maxBuffer: 1 << 26 });
  const out = (r.stdout ?? "") + (r.stderr ?? "");
  if (r.status !== 0) throw new Error(`Check.lean failed:\n${out}`);
  let failed = 0;
  for (const name of Object.keys(record.theorems)) {
    const none = out.includes(`'${name}' does not depend on any axioms`);
    const m = out.match(new RegExp(`'${name.replace(/\./g, "\\.")}' depends on axioms: \\[([^\\]]*)\\]`));
    const used = none ? [] : m ? m[1].split(",").map((s) => s.trim()) : null;
    const outside = used ? used.filter((a) => !STANDARD.includes(a)) : null;
    if (!used) console.log(`${name}: NOT FOUND by Check.lean`);
    else if (outside.length) console.log(`${name}: uses ${outside.join(", ")}`);
    else console.log(`${name}: ${used.length ? used.join(", ") : "no axioms"}`);
    if (!used || outside.length) failed += 1;
  }
  const total = Object.keys(record.theorems).length;
  console.log(failed ? `FAIL: ${failed} of ${total} theorems` : `ok: all ${total} theorems the record names, on Lean's standard axioms at most`);
  return failed === 0;
}

const command = process.argv[2];
if (command === "axioms") process.exit(axioms(lakeBin(), process.argv[3] === "cosmos" ? cosmos : lean) ? 0 : 1);
else if (command === "judge") {
  const bin = lakeBin();
  const v = judge({ bin, paranoid: true });
  if (!v.ok) {
    console.log(v.out.slice(-4000));
    console.log("FAIL: the judge did not accept the solutions and guards");
    process.exit(1);
  }
  console.log(`ok: ${v.solutions.length} solutions and ${v.guards.length} guards accepted by lake comparator --paranoid (${v.kernels.join(", ")}), in ${v.sandbox}`);
  const refused = refusals({ bin });
  for (const x of refused) console.log(`${x.refused ? "ok" : "FAIL"}: the judge refuses a solution with ${x.why}`);
  process.exit(refused.every((x) => x.refused) ? 0 : 1);
} else {
  console.error("usage: node verify.mjs axioms [cosmos] | judge");
  process.exit(2);
}
