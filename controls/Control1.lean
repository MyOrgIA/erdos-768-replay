import Erdos768Bridge

open Filter Asymptotics

namespace Control1

-- ALTERED TARGET 1 (sign flipped; the altered statement is false).
-- The direct assignment below MUST fail with a type mismatch.
theorem control : ∃ c > 0, ∃ error : ℕ → ℝ,
    error =o[atTop] (fun _ ↦ (1 : ℝ)) ∧ ∀ᶠ N in atTop,
      FC768.erdos768Density N = Real.exp ((c + error N) * FC768.erdos768Scale N) :=
  FC768.erdos_768

end Control1
