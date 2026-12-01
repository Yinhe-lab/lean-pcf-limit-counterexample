import Leibniz

open Filter Finset
open scoped Topology

namespace LeibnizPCF

noncomputable def weightA (n : ℕ) : ℝ := 3 / ((4 * (n : ℝ) + 1) * (4 * (n : ℝ) + 3))

noncomputable def weightB (n : ℕ) : ℝ := (weightA n + 3) / 4

theorem limitA_formula :
    Tendsto (fun n : ℕ => 12 / (∑ j ∈ range (n + 1), weightA j) - 12)
      atTop (𝓝 (32 / Real.pi - 12)) := by
  have hA : Tendsto (fun n : ℕ => ∑ j ∈ range (n + 1), weightA j)
      atTop (𝓝 (3 * Real.pi / 8)) := EndpointTransfer.tendsto_grouped_leibniz
  have hden : 3 * Real.pi / 8 ≠ 0 := by positivity
  have hval : 12 / (3 * Real.pi / 8) = 32 / Real.pi := by
    field_simp [Real.pi_ne_zero]
    ring
  simpa only [Pi.div_apply, hval] using
    ((tendsto_const_nhds (x := (12 : ℝ))).div hA hden).sub_const 12

theorem limitB_formula :
    Tendsto (fun n : ℕ => 12 / (∑ j ∈ range (n + 1), weightB j) - 12)
      atTop (𝓝 (-12 : ℝ)) := by
  have hlower (n : ℕ) : (3/4 : ℝ) * (n : ℝ) ≤ ∑ j ∈ range (n + 1), weightB j := by
    calc
      (3/4 : ℝ) * n ≤ ∑ _j ∈ range (n + 1), (3/4 : ℝ) := by simp; linarith
      _ ≤ _ := sum_le_sum fun j _ => by
        have hj : 0 ≤ weightA j := by unfold weightA; positivity
        unfold weightB
        linarith
  have hB : Tendsto (fun n : ℕ => ∑ j ∈ range (n + 1), weightB j) atTop atTop :=
    tendsto_atTop_mono hlower (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  simpa using (hB.const_div_atTop 12).sub_const 12

theorem irrational_limitA : Irrational (32 / Real.pi - 12) := by
  simpa only [Rat.cast_ofNat] using
    ((irrational_pi.ratCast_div (q := 32) (by decide)).sub_ratCast 12)

theorem no_rat_mobius (a b c d : ℚ) :
    32 / Real.pi - 12 ≠ (((a * (-12) + b) / (c * (-12) + d) : ℚ) : ℝ) :=
  irrational_limitA.ne_rat _

/-- Homogeneous form, including transformations that have a pole at the rational endpoint. -/
theorem no_rat_mobius_homogeneous (a b c d : ℚ) (hdet : a*d - b*c ≠ 0) :
    ((a * (-12) + b : ℚ) : ℝ) ≠ (32 / Real.pi - 12) * ((c * (-12) + d : ℚ) : ℝ) := by
  intro h
  by_cases hden : c * (-12) + d = 0
  · have hzero : ((c * (-12) + d : ℚ) : ℝ) = 0 := by exact_mod_cast hden
    rw [hzero, mul_zero] at h
    have hnum : a * (-12) + b = 0 := by exact_mod_cast h
    apply hdet
    linear_combination a * hden - c * hnum
  · have hden' : ((c * (-12) + d : ℚ) : ℝ) ≠ 0 := by exact_mod_cast hden
    apply no_rat_mobius a b c d
    rw [Rat.cast_div]
    exact (eq_div_iff hden').mpr h.symm

#print axioms limitA_formula
#print axioms limitB_formula
#print axioms no_rat_mobius
#print axioms no_rat_mobius_homogeneous

end LeibnizPCF
