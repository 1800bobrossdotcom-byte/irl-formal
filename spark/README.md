# Tetelestai's MAC and AMD check, in SPARK

`src/tetelestai_mac.ads` and `.adb`: the one-time MAC over GF(2^128), reduced by x^128 + x^7 + x^2 + x + 1.
`src/tetelestai_amd.ads` and `.adb`: the recovery shares' AMD tamper check over the same field. Each file's header says
what GNATprove shows about it and what it doesn't. `src/mac_cli.adb` runs both on hex input.

In IRL's own repository these run beside the JavaScript they were written from, on the same inputs: 20,000 tags,
6,000 verifications, 20,000 field products, 5,000 AMD encodings and 19,000 decodings in IRL's last run, none
different. That agreement is a test, not a proof: neither this code nor the JavaScript is proved equal to the Lean
model in `../lean`.

## Prove it

GNAT and gprbuild (on Ubuntu, `sudo apt-get install gnat-13 gprbuild`), and GNATprove 14.1.0-1 from
https://github.com/alire-project/GNAT-FSF-builds/releases/download/gnatprove-14.1.0-1/gnatprove-x86_64-linux-14.1.0-1.tar.gz
(SHA-256 `f6ca6f8c214802b301cc7d9723f73fd088e26c4f0d80c7126993f27bf80494d4`), its `bin` directory on `PATH`. Then, here:

```
gnatprove -P tetelestai.gpr -j0 --report=statistics -u tetelestai_mac.adb tetelestai_amd.adb
gprbuild -P tetelestai.gpr
```

`--checks-as-errors=on` (in `tetelestai.gpr`) makes any unproved check an error. `obj/gnatprove/gnatprove.out` lists
every check and how it was proved.

## Timing

Neither unit has a branch or memory access that depends on the key or the message (the field's multiplication adds
through a mask, not an `if`), so neither unit's timing does. That is by construction: GNATprove doesn't prove timing.
IRL's JavaScript MAC used to branch on the key, which matters for version 2 key books, whose hash key lasts the book's
life; it now follows the same design, and a test times it.
