import Irl

/-!
Audit restatement, written independently from the code: the transport cost between the two one-step walks at the
ends of a tree edge (src/server/curvature.js: graphOf, walk, distances, transportCost, edgeCurvature).
-/

namespace IRL.Audit.OP008

/-- `graphOf`'s result on `n` vertices: `w a b` is the weight stored at `adj.get(a).get(b)`, and 0 when `b` is not a
neighbour of `a`. `symm` is the two `set` calls (`touch(a).set(b, weight); touch(b).set(a, weight)`), `nonneg` with
`Adj` below is "weight must be positive", `noLoop` is `if (a === b) throw`. -/
structure WGraph (n : Nat) where
  w : Fin n → Fin n → Rat
  symm : ∀ a b, w a b = w b a
  nonneg : ∀ a b, 0 ≤ w a b
  noLoop : ∀ a, w a a = 0

variable {n : Nat}

/-- `b` is a key of `adj.get(a)`: an edge a–b, of positive weight. -/
def WGraph.Adj (G : WGraph n) (a b : Fin n) : Prop := 0 < G.w a b

/-- A sum over all the vertices (the loops `for (const w of nb.values())`, and the flow's sums over S and T). -/
def sumFin (f : Fin n → Rat) : Rat := ((List.finRange n).map f).foldl (· + ·) 0

/-- `walk`'s `total`: the sum of the weights at x (W_x). Non-neighbours add 0. -/
def WGraph.total (G : WGraph n) (x : Fin n) : Rat := sumFin (G.w x)

/-- `adj.get(x).size`: the number of neighbours of x (d_x). -/
def WGraph.degree (G : WGraph n) (x : Fin n) : Nat :=
  ((List.finRange n).filter (fun z => decide (0 < G.w x z))).length

/-- `walk(graph, x)`: `m.set(z, fdiv(w, total))`, the chance of stepping from x to z; 0 off the neighbours, which
`transportCost` drops (`filter(([, m]) => m.n > 0n)`). No laziness: nothing stays at x (`noLoop`). -/
def WGraph.walk (G : WGraph n) (x z : Fin n) : Rat := G.w x z / G.total x

/-- A list of vertices each joined to the next by an edge: a route Dijkstra's relaxations in `distances` can follow
(`for (const [z, w] of adj.get(best))`). -/
def WGraph.IsWalk (G : WGraph n) : List (Fin n) → Prop
  | [] => False
  | [_] => True
  | a :: b :: rest => G.Adj a b ∧ WGraph.IsWalk G (b :: rest)

/-- A route's length: each edge of weight w is 1/w long (`fadd(dBest, fdiv(ONE, w))` in `distances`). -/
def WGraph.len (G : WGraph n) : List (Fin n) → Rat
  | a :: b :: rest => 1 / G.w a b + WGraph.len G (b :: rest)
  | _ => 0

/-- A route from a to b. -/
def WGraph.Joins (G : WGraph n) (a b : Fin n) (p : List (Fin n)) : Prop :=
  G.IsWalk p ∧ p.head? = some a ∧ p.getLast? = some b

/-- What `distances(graph, a).get(b)` returns: the length of a shortest route from a to b (some route has this
length, none is shorter). -/
def WGraph.IsDist (G : WGraph n) (a b : Fin n) (d : Rat) : Prop :=
  (∃ p, G.Joins a b p ∧ G.len p = d) ∧ ∀ p, G.Joins a b p → d ≤ G.len p

/-- A tree: any two vertices are joined by a route, and by only one that repeats no vertex. (The graphs the header of
curvature.js calls trees; `graphOf` itself accepts any graph.) -/
def WGraph.IsTree (G : WGraph n) : Prop :=
  (∀ a b, ∃ p, G.Joins a b p) ∧
  ∀ a b p q, G.Joins a b p → G.Joins a b q → p.Nodup → q.Nodup → p = q

/-- A transport plan from the walk at x to the walk at y: `π a b` is the mass moved from a to b. In `transportCost`
this is the flow on the arc from source a to target b: never negative (`cap`), each source a sends its supply `m_x(a)`,
each target b takes its demand `m_y(b)`. The code scales masses by L to integers; a plan here is the flow divided
by L, and any rational plan is allowed (the optimum is the same: a transport problem with whole supplies has a whole
optimal flow). -/
def IsPlan (G : WGraph n) (x y : Fin n) (π : Fin n → Fin n → Rat) : Prop :=
  (∀ a b, 0 ≤ π a b) ∧
  (∀ a, sumFin (fun b => π a b) = G.walk x a) ∧
  (∀ b, sumFin (fun a => π a b) = G.walk y b)

/-- A plan's cost: mass times the distance it moves (`addArc(2 + i, 2 + S.length + j, total, dist(s, t))`, with
`dist(s, t) = far.get(s).get(t)` in `edgeCurvature`). -/
def planCost (dist : Fin n → Fin n → Rat) (π : Fin n → Fin n → Rat) : Rat :=
  sumFin (fun a => sumFin (fun b => π a b * dist a b))

/-- |q| in the rationals. -/
def absRat (q : Rat) : Rat := if 0 ≤ q then q else -q

/-- The closed form claimed for `w1` in `edgeCurvature(graph, x, y)` on a tree:
(d_x − 1)/W_x + (d_y − 1)/W_y + |1 − w/W_x − w/W_y| / w. -/
def closedForm (G : WGraph n) (x y : Fin n) : Rat :=
  ((G.degree x : Rat) - 1) / G.total x + ((G.degree y : Rat) - 1) / G.total y
    + absRat (1 - G.w x y / G.total x - G.w x y / G.total y) / G.w x y

/-- On every edge x–y of every finite weighted tree, with `dist` the shortest-path lengths, every transport plan
between the two walks costs at least the closed form, and some plan costs exactly it: W₁(m_x, m_y), the value
`transportCost(mx, my, …)` returns inside `edgeCurvature`, is the closed form. -/
def Statement : Prop :=
  ∀ (n : Nat) (G : WGraph n) (dist : Fin n → Fin n → Rat),
    G.IsTree →
    (∀ a b, G.IsDist a b (dist a b)) →
    ∀ x y : Fin n, G.Adj x y →
      (∀ π, IsPlan G x y π → closedForm G x y ≤ planCost dist π) ∧
      (∃ π, IsPlan G x y π ∧ planCost dist π = closedForm G x y)

/-! Non-vacuity: the single edge 0–1 of weight 2 (`graphOf([[0, 1, 2]])`). All of m_0, which sits on vertex 1, moves
to vertex 0, where m_1 sits: a plan, and its cost is the closed form, 1/2 (curvature 1 − (1/2)·2 = 0, a leaf's edge). -/

/-- The graph `graphOf([[0, 1, 2]])`. -/
def edge2 : WGraph 2 where
  w := fun a b => if a = b then 0 else 2
  symm := by decide
  nonneg := by intro a b; split <;> decide
  noLoop := by decide

/-- Its shortest-path lengths: 0 to itself, 1/2 across the edge. -/
def dist2 (a b : Fin 2) : Rat := if a = b then 0 else 1 / 2

/-- The plan: one unit of mass from vertex 1 to vertex 0. -/
def plan2 (a b : Fin 2) : Rat := if a = 1 ∧ b = 0 then 1 else 0

example : edge2.Adj 0 1 := by
  show (0 : Rat) < 2
  decide

theorem sumFin_two (f : Fin 2 → Rat) : sumFin f = 0 + f 0 + f 1 := rfl

theorem degree_edge2 : edge2.degree 0 = 1 ∧ edge2.degree 1 = 1 := by decide

example : IsPlan edge2 0 1 plan2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b; unfold plan2; split <;> decide
  · intro a
    match a with
    | 0 => simp [sumFin_two, plan2, WGraph.walk, WGraph.total, edge2]; grind
    | 1 => simp [sumFin_two, plan2, WGraph.walk, WGraph.total, edge2]; grind
  · intro b
    match b with
    | 0 => simp [sumFin_two, plan2, WGraph.walk, WGraph.total, edge2]; grind
    | 1 => simp [sumFin_two, plan2, WGraph.walk, WGraph.total, edge2]; grind

example : planCost dist2 plan2 = closedForm edge2 0 1 := by
  have h0 : edge2.degree 0 = 1 := degree_edge2.1
  have h1 : edge2.degree 1 = 1 := degree_edge2.2
  unfold closedForm
  rw [h0, h1]
  simp [planCost, sumFin_two, plan2, dist2, absRat, WGraph.total, edge2]
  grind

end IRL.Audit.OP008
