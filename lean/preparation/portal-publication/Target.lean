import Mathlib

def wishpool_target_prop : Prop := (
∀ k : ℕ, 1 ≤ k → Irrational (∑' n : ℕ,
  (ArithmeticFunction.sigma k (n + 1) : ℝ) / (Nat.factorial (n + 1) : ℝ))
)
