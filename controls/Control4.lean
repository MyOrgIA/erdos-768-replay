import Erdos768Bridge

open Filter Asymptotics

namespace Control4

-- ALTERED TARGET 4 (`error =o[atTop] 1` replaced by `error =o[atTop] 0`, i.e.
-- `error` eventually exactly zero; false statement).
-- The direct assignment below MUST fail with a type mismatch.
theorem control : ∃ c > 0, ∃ error : ℕ → ℝ,
    error =o[atTop] (fun _ ↦ (0 : ℝ)) ∧ ∀ᶠ N in atTop,
      FC768.erdos768Density N = Real.exp (-(c + error N) * FC768.erdos768Scale N) :=
  FC768.erdos_768

end Control4
