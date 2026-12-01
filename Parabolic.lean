import Mathlib.Tactic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! A polynomial coboundary of two constant integer companion matrices.
Time k = 0 is the initial time (n = 1 in the one-based convention).
The endpoint is the ratio of the entries of the last column. -/
namespace Parabolic

open Filter Matrix
open scoped Topology

abbrev M (R : Type*) := Matrix (Fin 2) (Fin 2) R

def A (R : Type*) [CommRing R] : M R := !![0, -1; 1, 2]
def B (R : Type*) [CommRing R] : M R := !![0, -1; 1, -2]

def P {R : Type*} [CommRing R] (x : R) : M R := !![1-x, -x; x, 1+x]
def Q {R : Type*} [CommRing R] (x : R) : M R := !![1-x, x; -x, 1+x]

def W {R : Type*} [CommRing R] (x : R) : M R :=
  !![1-2*x^2, 2*x*(x+1); 2*x*(x-1), 1-2*x^2]

variable {R : Type*} [CommRing R]

theorem det_A : (A R).det = 1 := by
  simp [A, det_fin_two_of]

theorem det_B : (B R).det = 1 := by
  simp [B, det_fin_two_of]

theorem det_W (x : R) : (W x).det = 1 := by
  simp [W, det_fin_two_of]
  ring

theorem initial_W : W (0 : R) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [W]

theorem coboundary (x : R) : A R * W (x+1) = -(W x * B R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [A, B, W, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem product_A (k : ℕ) : A R ^ k = P (k : R) := by
  induction k with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P]
  | succ k ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, A, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem product_B (k : ℕ) : B R ^ k = ((-1 : R)^k) • Q (k : R) := by
  induction k with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q]
  | succ k ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q, B, Matrix.mul_apply, Fin.sum_univ_two, pow_succ] <;> ring

noncomputable def endpoint (S : M ℝ) : ℝ := S 0 1 / S 1 1

noncomputable def mobius (S : M ℝ) (x : ℝ) : ℝ :=
  (S 0 0 * x + S 0 1) / (S 1 0 * x + S 1 1)

theorem denom_A (k : ℕ) : ((A ℝ)^k) 1 1 ≠ 0 := by
  rw [product_A]
  change 1 + (k : ℝ) ≠ 0
  positivity

theorem denom_B (k : ℕ) : ((B ℝ)^k) 1 1 ≠ 0 := by
  rw [product_B]
  change (-1 : ℝ)^k * (1 + (k : ℝ)) ≠ 0
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (by positivity)

theorem endpoint_A (k : ℕ) : endpoint ((A ℝ)^k) = -((k : ℝ)/(k+1)) := by
  rw [endpoint, product_A]
  change -(k : ℝ) / (1+k) = -((k : ℝ)/(k+1))
  rw [add_comm (1 : ℝ), neg_div]

theorem endpoint_B (k : ℕ) : endpoint ((B ℝ)^k) = (k : ℝ)/(k+1) := by
  rw [endpoint, product_B]
  change ((-1 : ℝ)^k * k) / ((-1 : ℝ)^k * (1+k)) = (k : ℝ)/(k+1)
  rw [mul_div_mul_left _ _ (pow_ne_zero _ (by norm_num : (-1 : ℝ) ≠ 0)), add_comm (1 : ℝ)]

theorem limit_A : Tendsto (fun k : ℕ => endpoint ((A ℝ)^k)) atTop (𝓝 (-1)) := by
  simpa only [endpoint_A] using (tendsto_natCast_div_add_atTop (1 : ℝ)).neg

theorem limit_B : Tendsto (fun k : ℕ => endpoint ((B ℝ)^k)) atTop (𝓝 1) := by
  simpa only [endpoint_B] using tendsto_natCast_div_add_atTop (1 : ℝ)

theorem specified_witness_fails :
    (∀ x : ℤ, A ℤ * W (x+1) = -(W x * B ℤ)) ∧
    (A ℤ).det = 1 ∧ (B ℤ).det = 1 ∧ (∀ x : ℤ, (W x).det = 1) ∧
    W (0 : ℤ) = 1 ∧
    (∀ k : ℕ, ((A ℝ)^k) 1 1 ≠ 0 ∧ ((B ℝ)^k) 1 1 ≠ 0) ∧
    Tendsto (fun k : ℕ => endpoint ((A ℝ)^k)) atTop (𝓝 (-1)) ∧
    Tendsto (fun k : ℕ => endpoint ((B ℝ)^k)) atTop (𝓝 1) ∧
    mobius (W (0 : ℝ)) 1 ≠ -1 := by
  refine ⟨coboundary, det_A, det_B, det_W, initial_W, fun k => ⟨denom_A k, denom_B k⟩,
    limit_A, limit_B, ?_⟩
  norm_num [mobius, W]

#print axioms specified_witness_fails

end Parabolic
