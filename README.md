# erdos-768-replay

Reproducibility package for **Erdős Problem 768** (Sylow divisor condition),
built as a *reader submission* on [mathmining.xyz](https://mathmining.xyz):
a Lean 4 project that

1. **vendors verbatim** the Lean formalization of Eric Li's resolution of
   Problem 768 (ported to Lean/Mathlib 4.33.0 by *plby*, Apache 2.0),
2. **restates word-for-word** the Formal Conjectures statement of the problem
   (`FC768.lean`, from `google-deepmind/formal-conjectures` blob
   `fb351a524a8102ed396301801b7dc317b0e6c436`; the untouched original is
   pinned in `reference/FC-768.lean`),
3. **proves the FC statement** from the vendored theorem via a kernel-checked
   bridge (`src/Erdos768Bridge.lean`),
4. **audits axioms**: only `propext`, `Classical.choice`, `Quot.sound`
   (guarded with `#guard_msgs`, both for the bridge theorem and for the
   vendored `AxiomCheck.lean`, which runs as part of the build),
5. **includes negative controls**: four altered targets in `controls/` that
   must fail the direct assignment with a type mismatch.

## Credits and scope

* **Mathematics**: Eric Li, *The Sylow Divisor Condition: a Resolution of
  Erdős Problem 768*, arXiv:2606.24872. The proof is Eric Li's.
* **Lean formalization**: plby, `plby/lean-proofs`, commit
  `8822f7ddef30fadbd92e1c6ab4ed897af356af5e`, subtree
  `src/latest/ErdosProblems/Erdos768` (+ the minimal import closure from
  `src/latest/ErdosProblems/Erdos49/PNT` and `src/latest/PrimeNumberTheoremAnd`),
  Apache 2.0. Vendored byte-identical under `src/`.
* **Problem statement**: Formal Conjectures Authors, Apache 2.0.
* **This repository's contribution**: the comparison and verification
  procedure — the restatement, the bridge, the build, the axiom audit and
  the controls. All mathematical and formalization credit stays with the
  authors above.

The only deviations from the FC file are documented in `FC768.lean`'s header
(namespace rename `Erdos768` → `FC768` to avoid a collision with the vendored
namespace, and removal of FC-only tooling syntax). Everything else is verbatim.

## How to verify

* Toolchain: `leanprover/lean4:v4.33.0` (see `lean-toolchain`).
* `lake build` — the committed `lake-manifest.json` pins mathlib `v4.33.0`
  (rev `db584cd6d46c92f209a44c0f1c829460d327499d`) and its eight locked
  dependencies. Building mathlib's oleans can be accelerated with
  `lake exe cache get` inside `.lake/packages/mathlib` (Mathlib's own cache
  tooling); the build below this line was verified against a cached mathlib.
* The build runs the axiom guards. `FC768.erdos_768` and
  `Erdos768.erdos_768` (the vendored main theorem) must both depend only on
  `[propext, Classical.choice, Quot.sound]`.
* Negative controls (each MUST fail with a type mismatch):

  ```
  lake env lean controls/Control1.lean   # sign flipped
  lake env lean controls/Control2.lean   # scale missing log log factor
  lake env lean controls/Control3.lean   # ∀ᶠ strengthened to ∀
  lake env lean controls/Control4.lean   # o(1) replaced by o(0)
  ```

## Layout

```
lean-toolchain, lakefile.lean, lake-manifest.json
src/FC768.lean                    FC statement restated (defs + tests, verbatim)
src/Erdos768Bridge.lean           FC theorem (verbatim) + bridge proof + axiom guard
src/ErdosProblems/Erdos768/       vendored, byte-identical (16 .lean + LICENSE + formalization.yaml)
src/ErdosProblems/Erdos49/PNT/    vendored import closure (9 .lean)
src/PrimeNumberTheoremAnd/        vendored import closure (5 .lean)
reference/FC-768.lean             untouched FC blob fb351a52 (reference only, not built)
controls/Control1..4.lean         altered targets that must fail
SHA256SUMS                        hashes of all files (sha256sum -c SHA256SUMS)
```

Signed: DerFredy <l13ndr3@gmail.com>.
