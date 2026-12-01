import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Section 3 of endpoint-transfer.tex, the pair with parameters 0 and 1.
The cleared witness identity and determinant are polynomial identities:
the variable and its coefficients may be evaluated in any commutative ring. -/
namespace ManuscriptPair

open Matrix

abbrev M (R : Type*) := Matrix (Fin 2) (Fin 2) R
variable {R : Type*} [CommRing R]

def P (n : R) : R := (4*n-3)^2*(4*n-1)^2*(8*n+3)
def Q (n : R) : R := (4*n)^2*(4*n+2)^2*(8*n-5)
def H (n : R) : R := (1+n^2)*P n - (n-1)^2*Q n
def T (n : R) : R := Q (n+1)*H n
def F0 (n : R) : R := P (n+1)*H n
def F1 (n : R) : R := H (n+1)*P n

def companion (a b : R) : M R := !![0, b; 1, a]
def step (F : R → R) (n : R) : M R :=
  companion (T n+F n) (-T (n-1)*F n)

def m (n : R) : R := P n*H (n-1)
def U (n : R) : M R :=
  !![H (n-1)*(P n-(n-1)^2*Q n), -n^2*P n*Q n*(H (n-1))^2;
     (n-1)^2, (1+n^2)*m n]

private theorem H_formula (n : R) :
    H n = (1+n^2)*P n - (n-1)^2*Q n := rfl

theorem cleared_witness (n : R) :
    m n • (step F0 n * U (n+1)) = m (n+1) • (U n * step F1 n) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [step, companion, F0, F1, T, U, m,
      H_formula (n+1), H_formula n] <;> ring

theorem det_U (n : R) :
    (U n).det = P n * H n * (H (n-1))^2 := by
  simp [U, m, det_fin_two_of, H_formula n]
  ring

theorem det_cleared (n : R) : P n * (U n).det = H n * (m n)^2 := by
  rw [det_U]
  unfold m
  ring

theorem T_zero : T (0 : ℤ) = 46656 := by norm_num [T, H, P, Q]

theorem initial_U : U (1 : ℤ) = m (1 : ℤ) • !![1, -46656; 0, 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [U, m, H, P, Q]

private theorem H_successor (x : R) :
    H (x+1) = P (x+1) + (x+1)^2*(99+1128*x+2912*x^2+1536*x^3) := by
  unfold H P Q
  ring

theorem positive_P_H (k : ℕ) : 0 < P (k : ℤ) ∧ 0 < H (k : ℤ) := by
  cases k with
  | zero => norm_num [P, H, Q]
  | succ k =>
    push_cast
    have ppos : 0 < P ((k : ℤ)+1) := by
      rw [show P ((k : ℤ)+1) = (4*k+1 : ℤ)^2 * (4*k+3)^2 * (8*k+11) by
        unfold P
        ring]
      positivity
    refine ⟨ppos, ?_⟩
    rw [H_successor]
    positivity

theorem positive_m_det (k : ℕ) :
    0 < m ((k : ℤ)+1) ∧ 0 < (U ((k : ℤ)+1)).det := by
  obtain ⟨_, h₀⟩ := positive_P_H k
  obtain ⟨p₁, h₁⟩ := positive_P_H (k+1)
  push_cast at p₁ h₁
  rw [det_U, m, add_sub_cancel_right]
  constructor <;> positivity

section Normalized

variable {K : Type*} [Field K]

def V (n : K) : M K := (m n)⁻¹ • U n

theorem normalized_witness (n : K) (h₀ : m n ≠ 0) (h₁ : m (n+1) ≠ 0) :
    step F0 n * V (n+1) = V n * step F1 n := by
  rw [V, V, Matrix.mul_smul, Matrix.smul_mul]
  have h := congrArg (fun S : M K => (m n * m (n+1))⁻¹ • S) (cleared_witness n)
  have e₀ : (m n * m (n+1))⁻¹ * m n = (m (n+1))⁻¹ := by field_simp
  have e₁ : (m n * m (n+1))⁻¹ * m (n+1) = (m n)⁻¹ := by field_simp
  simpa only [smul_smul, e₀, e₁] using h

theorem normalized_det (n : K) (hm : m n ≠ 0) (hp : P n ≠ 0) :
    (V n).det = H n / P n := by
  rw [V, Matrix.det_smul, Fintype.card_fin]
  field_simp
  linear_combination det_cleared n

end Normalized

#print axioms cleared_witness
#print axioms det_U
#print axioms positive_m_det
#print axioms normalized_witness
#print axioms normalized_det

end ManuscriptPair
