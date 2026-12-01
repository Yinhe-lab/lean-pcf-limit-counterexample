import Mathlib.Analysis.Real.Pi.Leibniz
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Tactic

open Filter Finset
open scoped Topology

namespace EndpointTransfer

/-- Pairing adjacent terms avoids any rearrangement of the conditionally convergent series. -/
theorem grouped_leibniz_partial_sum (n : ℕ) :
    ∑ j ∈ range n, 3 / ((4 * (j : ℝ) + 1) * (4 * (j : ℝ) + 3)) =
      (3 / 2 : ℝ) * ∑ i ∈ range (2 * n), (-1 : ℝ) ^ i / (2 * (i : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, show 2 * (n + 1) = 2 * n + 1 + 1 by omega,
      sum_range_succ, sum_range_succ, ih]
    have heven : (-1 : ℝ) ^ (2 * n) = 1 := by rw [pow_mul]; norm_num
    rw [pow_succ, heven]
    push_cast
    have hn : 0 ≤ (n : ℝ) := by positivity
    field_simp
    ring

/-- The endpoint of the positive grouped series, including index zero through index N. -/
theorem tendsto_grouped_leibniz :
    Tendsto (fun N : ℕ => ∑ j ∈ range (N + 1),
      3 / ((4 * (j : ℝ) + 1) * (4 * (j : ℝ) + 3))) atTop (𝓝 (3 * Real.pi / 8)) := by
  have hsub : Tendsto (fun N : ℕ => 2 * (N + 1)) atTop atTop :=
    tendsto_atTop_mono (fun N => show N ≤ 2 * (N + 1) by omega) tendsto_id
  have h := (Real.tendsto_sum_pi_div_four.comp hsub).const_mul (3 / 2 : ℝ)
  simp only [Function.comp_apply, ← grouped_leibniz_partial_sum] at h
  convert h using 2
  ring

theorem irrational_grouped_limit : Irrational (3 * Real.pi / 8) := by
  simpa only [Nat.cast_ofNat] using
    ((irrational_pi.natCast_mul (m := 3) (by decide)).div_natCast (m := 8) (by decide))

#print axioms tendsto_grouped_leibniz
#print axioms irrational_grouped_limit

end EndpointTransfer
