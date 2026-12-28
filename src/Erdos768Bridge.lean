import Mathlib
import FC768
import ErdosProblems.Erdos768.Main

/-!
# Erdős Problem 768 — bridge from Eric Li's formalization to the FC statement

This file states the Formal Conjectures version of Erdős Problem 768 word-for-word
(see `FC768.lean` for the restatement and its documented deviations) and proves it
from `Erdos768.erdos_768`, the main theorem of

* Eric Li, *The Sylow Divisor Condition: a Resolution of Erdős Problem 768*,
  arXiv:2606.24872,

as ported to Lean/Mathlib 4.33.0 by plby in `plby/lean-proofs`
(commit `8822f7ddef30fadbd92e1c6ab4ed897af356af5e`, subtree
`src/latest/ErdosProblems/Erdos768`, Apache 2.0), vendored verbatim under `src/`.

The bridge is a statement-level translation, fully checked by the kernel:

* the FC counting function `FC768.erdos768Count N` equals the ported `Acount (N : ℝ)`
  (`Nat.floor_natCast` + definitional equality of the two predicates);
* the ported theorem restricts from `ℝ` to `ℕ` along the natural embedding;
* the FC form `∃ c > 0, ∃ error =o[atTop] 1, ∀ᶠ N, density N = exp (-(c + error N) * scale N)`
  is obtained with `c := c₀ = 1 / (2 √(log 2))` and
  `error N := log (N / A(N)) / S(N) - c₀`, which tends to `0`
  (`Asymptotics.isLittleO_one_iff`).

All mathematical credit stays with Eric Li (proof) and the Formal Conjectures
authors (statement); see `NOTICE`.
-/

open Filter Asymptotics

namespace Erdos768Bridge

/-- The error term obtained from the main theorem of Eric Li's formalization:
`error N = log (N / A(N)) / S(N) - c₀`, which tends to `0`. -/
noncomputable def bridgeError (N : ℕ) : ℝ :=
  Real.log ((N : ℝ) / (Erdos768.Acount (N : ℝ) : ℝ)) / Erdos768.Sscale (N : ℝ) - Erdos768.c₀

theorem bridgeError_tendsto_zero : Tendsto bridgeError atTop (nhds 0) := by
  have h1 : Tendsto (fun N : ℕ ↦
        Real.log ((N : ℝ) / (Erdos768.Acount (N : ℝ) : ℝ)) / Erdos768.Sscale (N : ℝ))
      atTop (nhds Erdos768.c₀) :=
    Erdos768.erdos_768.comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun N : ℕ ↦
        Real.log ((N : ℝ) / (Erdos768.Acount (N : ℝ) : ℝ)) / Erdos768.Sscale (N : ℝ) - Erdos768.c₀)
      atTop (nhds (Erdos768.c₀ - Erdos768.c₀)) :=
    h1.sub tendsto_const_nhds
  have h3 : bridgeError = (fun N : ℕ ↦
      Real.log ((N : ℝ) / (Erdos768.Acount (N : ℝ) : ℝ)) / Erdos768.Sscale (N : ℝ) -
        Erdos768.c₀) := by
    funext N
    rfl
  rw [h3]
  simpa using h2

/-- The FC counting function coincides with the ported `Acount` at natural numbers. -/
theorem count_eq (N : ℕ) : FC768.erdos768Count N = Erdos768.Acount (N : ℝ) := by
  classical
  simp only [FC768.erdos768Count, Erdos768.Acount, Nat.floor_natCast]
  rfl

end Erdos768Bridge

namespace FC768

theorem c₀_pos : 0 < Erdos768.c₀ := by
  have h : Real.log 2 > 0 := Real.log_pos (by norm_num)
  change 0 < 1 / (2 * Real.sqrt (Real.log 2))
  exact one_div_pos.mpr (mul_pos zero_lt_two (Real.sqrt_pos.mpr h))

/-- **Erdős Problem 768 — the Formal Conjectures statement, proved.**

Stated word-for-word as in `FormalConjectures/ErdosProblems/768.lean`
(blob `fb351a524a8102ed396301801b7dc317b0e6c436`); the namespace is `FC768`
(documented deviation, see `FC768.lean` and `NOTICE`).  The proof bridges
`Erdos768.erdos_768` (Eric Li, arXiv:2606.24872, ported by plby) to the
catalogue form. -/
theorem erdos_768 : ∃ c > 0, ∃ error : ℕ → ℝ,
    error =o[atTop] (fun _ ↦ (1 : ℝ)) ∧ ∀ᶠ N in atTop,
      erdos768Density N = Real.exp (-(c + error N) * erdos768Scale N) := by
  refine ⟨Erdos768.c₀, c₀_pos, Erdos768Bridge.bridgeError, ?_, ?_⟩
  · rw [isLittleO_one_iff]
    exact Erdos768Bridge.bridgeError_tendsto_zero
  · have hS : ∀ᶠ N : ℕ in atTop, 0 < Erdos768.Sscale (N : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually Erdos768.eventually_Sscale_pos
    filter_upwards [Filter.eventually_ge_atTop 1, hS] with N hN hSpos
    have hN' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hA : 1 ≤ Erdos768.Acount (N : ℝ) := Erdos768.one_le_Acount hN'
    have hNp : (0 : ℝ) < (N : ℝ) := by exact_mod_cast lt_of_lt_of_le zero_lt_one hN
    have hAp : (0 : ℝ) < (Erdos768.Acount (N : ℝ) : ℝ) :=
      by exact_mod_cast lt_of_lt_of_le zero_lt_one hA
    have hN0 : (N : ℝ) ≠ 0 := ne_of_gt hNp
    have hA0 : (Erdos768.Acount (N : ℝ) : ℝ) ≠ 0 := ne_of_gt hAp
    have hS0 : Erdos768.Sscale (N : ℝ) ≠ 0 := ne_of_gt hSpos
    calc erdos768Density N
        = (Erdos768.Acount (N : ℝ) : ℝ) / (N : ℝ) := by
          rw [erdos768Density, Erdos768Bridge.count_eq]
      _ = Real.exp (Real.log ((Erdos768.Acount (N : ℝ) : ℝ) / (N : ℝ))) :=
          (Real.exp_log (div_pos hAp hNp)).symm
      _ = Real.exp (Real.log (Erdos768.Acount (N : ℝ)) - Real.log (N : ℝ)) := by
          rw [Real.log_div hA0 hN0]
      _ = Real.exp (-Real.log ((N : ℝ) / (Erdos768.Acount (N : ℝ) : ℝ))) := by
          congr 1
          rw [Real.log_div hN0 hA0]
          ring
      _ = Real.exp (-((Erdos768.c₀ + Erdos768Bridge.bridgeError N) * Erdos768.Sscale (N : ℝ))) := by
          congr 1
          simp only [Erdos768Bridge.bridgeError]
          field_simp [hS0]
          ring
      _ = Real.exp (-(Erdos768.c₀ + Erdos768Bridge.bridgeError N) * erdos768Scale N) := by
          congr 1
          simp [erdos768Scale, Erdos768.Sscale]
          ring

end FC768

-- The bridge theorem must depend only on the three standard Lean axioms
-- (no `sorryAx`): the guard below fails the build otherwise.
/-- info: 'FC768.erdos_768' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FC768.erdos_768
