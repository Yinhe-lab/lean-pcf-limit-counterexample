import Continuants
import LeibnizGauge
import LeibnizEndpoints

/-! A rationally gauge-equivalent pair of integer-polynomial continued
fractions with a rational limit on just one side. Step n here is step n+1
in a one-based product. The endpoint is the ratio of the actual last column. -/
namespace LeibnizPCF
open Filter
open scoped Topology

private theorem d_pos (x : ℝ) (hx : 0 ≤ x) : 0 < d x := by
  unfold d
  positivity

private theorem e_shift (x : ℝ) : e (x+1) = 1 + d x := by
  unfold d e
  ring

private theorem e_pos (n : ℕ) : 0 < e (n : ℝ) := by
  cases n with
  | zero => norm_num [e]
  | succ n =>
    rw [Nat.cast_succ, e_shift]
    exact add_pos zero_lt_one (d_pos _ (by positivity))

private theorem t_pos (n : ℕ) : 0 < t (n : ℝ) :=
  mul_pos (d_pos _ (by positivity)) (e_pos n)

private theorem wA_pos (n : ℕ) : 0 < weightA n := by
  change 0 < 3 / d (n : ℝ)
  exact div_pos (by norm_num) (d_pos _ (by positivity))

private theorem wB_pos (n : ℕ) : 0 < weightB n :=
  div_pos (add_pos (wA_pos n) (by norm_num)) (by norm_num)

private theorem ratioA (n : ℕ) :
    fA (n : ℝ) * weightA n = t (↑(n+1) : ℝ) * weightA (n+1) := by
  change d _ * (1+d _) * (3 / d _) = d _ * e _ * (3 / d _)
  rw [Nat.cast_succ, e_shift]
  have h := (d_pos (n : ℝ) (by positivity)).ne'
  have h' := (d_pos ((n : ℝ)+1) (by positivity)).ne'
  field_simp [h, h']

private theorem ratioB (n : ℕ) :
    fB (n : ℝ) * weightB n = t (↑(n+1) : ℝ) * weightB (n+1) := by
  change d _ * (1+d _) * ((3 / d _ + 3)/4) = d _ * e _ * ((3 / d _ + 3)/4)
  rw [Nat.cast_succ, e_shift]
  have h := (d_pos (n : ℝ) (by positivity)).ne'
  have h' := (d_pos ((n : ℝ)+1) (by positivity)).ne'
  field_simp [h, h']

abbrev steps (f : ℝ → ℝ) (n : ℕ) := step (n : ℝ) f

private theorem steps_eq (f : ℝ → ℝ) :
    steps f = Continuants.companion (fun n => t (n : ℝ)) (fun n => f (n : ℝ)) := by
  funext n
  simp [steps, step, Continuants.companion]

private theorem apply_formula (f : ℝ → ℝ) (w : ℕ → ℝ) (hw0 : w 0 = 1)
    (hw : ∀ n, 0 < w n) (hr : ∀ n : ℕ, f (n : ℝ) * w n = t (↑(n+1) : ℝ) * w (n+1))
    (n : ℕ) :
    Continuants.product (steps f) n 1 1 ≠ 0 ∧
    Continuants.endpoint (steps f) n = 12 / Continuants.total w n - 12 := by
  rw [steps_eq]
  simpa only [Nat.cast_zero, show t (0 : ℝ) = 12 by norm_num [t,d,e]] using
    Continuants.endpoint_formula _ _ _ hw0 hr t_pos hw n

theorem finite_A (n : ℕ) :
    Continuants.product (steps fA) n 1 1 ≠ 0 ∧
    Continuants.endpoint (steps fA) n = 12 / Continuants.total weightA n - 12 :=
  apply_formula fA weightA (by norm_num [weightA]) wA_pos ratioA n

theorem finite_B (n : ℕ) :
    Continuants.product (steps fB) n 1 1 ≠ 0 ∧
    Continuants.endpoint (steps fB) n = 12 / Continuants.total weightB n - 12 :=
  apply_formula fB weightB (by norm_num [weightB, weightA]) wB_pos ratioB n

theorem step_dets_pos (n : ℕ) :
    0 < (steps fA n).det ∧ 0 < (steps fB n).det := by
  have h := d_pos (n : ℝ) (by positivity)
  have h' := d_pos ((n : ℝ)+1) (by positivity)
  have ht := t_pos n
  simp [steps, step, Matrix.det_fin_two, fA, fB]
  constructor <;> positivity

private theorem anti_from_weights (f : ℝ → ℝ) (w : ℕ → ℝ)
    (hw : ∀ n, 0 < w n)
    (h : ∀ n, Continuants.endpoint (steps f) n = 12 / Continuants.total w n - 12) :
    StrictAnti (Continuants.endpoint (steps f)) := by
  apply strictAnti_nat_of_succ_lt
  intro n
  rw [h, h]
  apply sub_lt_sub_right
  have hp : 0 < Continuants.total w n :=
    Finset.sum_pos (fun j _ => hw j) (by simp)
  have hlt : Continuants.total w n < Continuants.total w (n+1) := by
    unfold Continuants.total
    rw [Finset.sum_range_succ _ (n+1)]
    exact lt_add_of_pos_right _ (hw _)
  exact div_lt_div_of_pos_left (by norm_num) hp hlt

/-- This statement uses both actual matrix product endpoints. The last clause
rules out every invertible rational Möbius transformation, including a pole. -/
theorem irrational_pair :
    (let x := (Polynomial.X : Polynomial ℤ)
     e x • (step x fA * U (x+1)) = e (x+1) • (U x * step x fB)) ∧
    (∀ n : ℕ, 0 < e (n : ℝ) ∧ 0 < (U (n : ℝ)).det ∧
      0 < (steps fA n).det ∧ 0 < (steps fB n).det) ∧
    (∀ n, Continuants.product (steps fA) n 1 1 ≠ 0 ∧
            Continuants.product (steps fB) n 1 1 ≠ 0) ∧
    StrictAnti (Continuants.endpoint (steps fA)) ∧ StrictAnti (Continuants.endpoint (steps fB)) ∧
    Tendsto (Continuants.endpoint (steps fA)) atTop (𝓝 (32 / Real.pi - 12)) ∧
    Tendsto (Continuants.endpoint (steps fB)) atTop (𝓝 (-12)) ∧
    (∀ a b c d' : ℚ, a*d' - b*c ≠ 0 →
      ((a * (-12) + b : ℚ) : ℝ) ≠ (32 / Real.pi - 12) * ((c * (-12) + d' : ℚ) : ℝ)) := by
  refine ⟨gauge_identity _, fun n => ⟨e_pos n, U_det_pos n, step_dets_pos n⟩,
    fun n => ⟨(finite_A n).1, (finite_B n).1⟩,
    anti_from_weights _ _ wA_pos (fun n => (finite_A n).2),
    anti_from_weights _ _ wB_pos (fun n => (finite_B n).2), ?_, ?_, ?_⟩
  · exact limitA_formula.congr (fun n => (finite_A n).2.symm)
  · exact limitB_formula.congr (fun n => (finite_B n).2.symm)
  · exact no_rat_mobius_homogeneous

#print axioms irrational_pair
end LeibnizPCF
