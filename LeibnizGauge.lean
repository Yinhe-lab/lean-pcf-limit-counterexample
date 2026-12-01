import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integer-polynomial matrices for the paired Leibniz sums. -/
namespace LeibnizPCF

variable {R : Type*} [CommRing R]

def d (x : R) : R := (4*x+1)*(4*x+3)
def e (x : R) : R := (4*x-3)*(4*x-1)+1
def t (x : R) : R := d x * e x
def fA (x : R) : R := d x * (1+d x)
def fB (x : R) : R := d x * (1+d (x+1))

/-- Companion matrix for a partial numerator and denominator. -/
def step (x : R) (f : R → R) : Matrix (Fin 2) (Fin 2) R :=
  !![0, -(t x * f x); 1, t (x+1)+f x]

/-- The polynomial witness carrying the A system to the B system. -/
def U (x : R) : Matrix (Fin 2) (Fin 2) R :=
  !![e x * (1+d x-x*d x), -(e x*t x*(x*d x)); x-1, e x*(1+x*d x)]

theorem gauge_identity (x : R) :
    e x • (step x fA * U (x+1)) = e (x+1) • (U x * step x fB) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [step, U, fA, fB, t, d, e] <;> ring

theorem U_det (x : R) : (U x).det = (e x)^2 * (1+d x) := by
  simp [Matrix.det_fin_two, U, t, d, e]
  ring

theorem e_sq (x : R) : e x = 4*(2*x-1)^2 := by
  unfold e
  ring

theorem one_add_d (x : R) : 1+d x = 4*(2*x+1)^2 := by
  unfold d
  ring

/-- Every natural index gives an invertible witness over the reals. -/
theorem U_det_pos (n : ℕ) : 0 < (U (n : ℝ)).det := by
  rw [U_det, e_sq, one_add_d]
  cases n with
  | zero => norm_num
  | succ n =>
    simp only [Nat.cast_succ]
    rw [show 2*((n : ℝ)+1)-1 = 2*(n : ℝ)+1 by ring]
    positivity

#print axioms gauge_identity
#print axioms U_det
#print axioms U_det_pos

end LeibnizPCF
