import Target
import Erdos252Proof

theorem wishpool_solution : wishpool_target_prop := by
  intro k hk
  have h := Erdos252.erdos_252 k
  rw [Erdos252.summable_sigma_factorial k |>.tsum_eq_zero_add] at h
  simpa using h
