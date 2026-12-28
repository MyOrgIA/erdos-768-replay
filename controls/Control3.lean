import Erdos768Bridge

open Filter Asymptotics

namespace Control3

-- ALTERED TARGET 3 (`∀ᶠ N in atTop` strengthened to `∀ N`; false at N = 0).
-- The direct assignment below MUST fail with a type mismatch.
theorem control : ∃ c > 0, ∃ error : ℕ → ℝ,
    error =o[atTop] (fun _ ↦ (1 : ℝ)) ∧ ∀ N,
      FC768.erdos768Density N = Real.exp (-(c + error N) * FC768.erdos768Scale N) :=
  FC768.erdos_768

end Control3
