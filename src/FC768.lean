import Mathlib

/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-!
# Erdős Problem 768 — Formal Conjectures statement (restated for this repository)

Verbatim restatement of `FormalConjectures/ErdosProblems/768.lean` from
`google-deepmind/formal-conjectures`, blob `fb351a524a8102ed396301801b7dc317b0e6c436`
(the untouched original is pinned in `reference/FC-768.lean`).

Documented deviations from the original file (see also `NOTICE`):

* namespace `Erdos768` renamed to `FC768` (collision with the vendored
  `ErdosProblems.Erdos768` namespace of the plby/lean-proofs port);
* FC-only tooling syntax removed: `module`, `public import FormalConjecturesUtil`,
  `@[expose] public section`, and `@[category ...]` attributes;
* `import Mathlib` replaces the FC import header.

All definitions and test theorems are otherwise verbatim, including docstrings
and proofs.  The main theorem `erdos_768` is stated word-for-word and proved
in `Erdos768Bridge.lean`.

*References:*
- [erdosproblems.com/768](https://www.erdosproblems.com/768)
- [Er74b] Erdős, P., *Remarks on some problems in number theory*.
  Math. Balkanica (1974), 197–202.
-/

namespace FC768

open Filter Asymptotics

/-- The defining property of $A$: for every prime $p \mid n$, there is some $d \mid n$ with
$d>1$ and $d \equiv 1 \pmod p$. -/
def HasErdos768Property (n : ℕ) : Prop :=
  ∀ p, p.Prime → p ∣ n → ∃ d, d ∣ n ∧ 1 < d ∧ d % p = 1

/-- The divisors $3$, $10$ and $6$ witness the property for the prime factors of $30$. -/
theorem hasErdos768Property_thirty : HasErdos768Property 30 := by
  intro p hp hpd
  have hp_le : p ≤ 30 := Nat.le_of_dvd (by decide) hpd
  refine ⟨if p = 2 then 3 else if p = 3 then 10 else 6, ?_⟩
  interval_cases p <;> norm_num at *

/-- A prime has no divisor other than $1$ that is congruent to $1$ modulo itself. -/
theorem not_hasErdos768Property_prime {p : ℕ} (hp : p.Prime) :
    ¬ HasErdos768Property p := by
  intro h
  obtain ⟨d, hd, hgt, hmod⟩ := h p hp (dvd_refl p)
  rcases (Nat.dvd_prime hp).mp hd with rfl | rfl
  · omega
  · simp at hmod

/-- The counting function $\lvert A \cap [1,N]\rvert$. -/
noncomputable def erdos768Count (N : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 N).filter HasErdos768Property).card

/-- The normalized density $\lvert A \cap [1,N]\rvert/N$. -/
noncomputable def erdos768Density (N : ℕ) : ℝ :=
  (erdos768Count N : ℝ) / (N : ℝ)

/-- The scale $\sqrt{\log N}\log\log N$ appearing in the conjecture. -/
noncomputable def erdos768Scale (N : ℕ) : ℝ :=
  Real.sqrt (Real.log (N : ℝ)) * Real.log (Real.log (N : ℝ))

end FC768
