import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Algebra.Order.Polynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Exact column cancellation and its limiting consequence in a common finite real chart. -/
namespace EndpointTransfer
open Filter
open scoped Topology

/-- Determinant of two columns, in the order supplied. -/
def bracket {K : Type*} [CommRing K] (u v : K × K) : K :=
  u.1 * v.2 - v.1 * u.2

/-- A column of the product of a two-column matrix by a witness. -/
def mix {K : Type*} [CommRing K] (u v : K × K) (a b : K) : K × K :=
  (a*u.1 + b*v.1, a*u.2 + b*v.2)

/-- Denominator-free projective identity, including columns at infinity. -/
theorem four_point_homogeneous {K : Type*} [CommRing K] (u v : K × K)
    (a b c d : K) :
    b*c * bracket v u * bracket (mix u v b d) (mix u v a c) =
    -(a*d-b*c) * bracket v (mix u v b d) * bracket u (mix u v a c) := by
  simp only [bracket, mix]
  ring

def value {K : Type*} [Field K] (u : K × K) : K := u.1 / u.2

private theorem value_sub {K : Type*} [Field K] (u v : K × K)
    (hu : u.2 ≠ 0) (hv : v.2 ≠ 0) :
    value u - value v = bracket u v / (u.2 * v.2) := by
  unfold value bracket
  field_simp

/-- The affine identity in the manuscript. All four nonzero-denominator
assumptions are explicit, and no convergence assumption is required. -/
theorem four_point_affine {K : Type*} [Field K] (u v : K × K)
    (a b c d : K) (hu : u.2 ≠ 0) (hv : v.2 ≠ 0)
    (hU : (mix u v a c).2 ≠ 0) (hV : (mix u v b d).2 ≠ 0) :
    b*c * (value v-value u) * (value (mix u v b d)-value (mix u v a c)) =
      -(a*d-b*c) * (value v-value (mix u v b d)) * (value u-value (mix u v a c)) := by
  rw [value_sub _ _ hv hu, value_sub _ _ hV hU, value_sub _ _ hv hV, value_sub _ _ hu hU]
  field_simp [hu, hv, hU, hV]
  simpa only [neg_mul] using four_point_homogeneous u v a b c d

/-- A limiting criterion. The weight is minus the product of the off-diagonal
witness entries divided by its determinant. An eventual identity suffices,
so finitely many poles of the chosen chart are harmless. -/
theorem transfer_of_weighted_increment {x y w : ℕ → ℝ} {X Y : ℝ}
    (hx : Tendsto x atTop (𝓝 X)) (hy : Tendsto y atTop (𝓝 Y))
    (hweight : Tendsto (fun n => w n * (x (n+1) - x n)) atTop (𝓝 0))
    (heq : ∀ᶠ n in atTop, w n * (x (n+1)-x n) * (y (n+1)-y n) =
      (x (n+1)-y (n+1)) * (x n-y n)) : X = Y := by
  have hx' : Tendsto (fun n => x (n+1)) atTop (𝓝 X) := hx.comp (tendsto_add_atTop_nat 1)
  have hy' : Tendsto (fun n => y (n+1)) atTop (𝓝 Y) := hy.comp (tendsto_add_atTop_nat 1)
  have hzero : (0:ℝ) = (X-Y)*(X-Y) := by
    have hleft := hweight.mul (hy'.sub hy)
    simpa using tendsto_nhds_unique_of_eventuallyEq hleft
      ((hx'.sub hy').mul (hx.sub hy)) heq
  have := mul_self_eq_zero.mp hzero.symm
  exact sub_eq_zero.mp this

/-- In particular, if the weight has a finite limit, then transfer holds. -/
theorem transfer_of_finite_weight {x y w : ℕ → ℝ} {X Y W : ℝ}
    (hx : Tendsto x atTop (𝓝 X)) (hy : Tendsto y atTop (𝓝 Y))
    (hw : Tendsto w atTop (𝓝 W))
    (heq : ∀ᶠ n in atTop, w n * (x (n+1)-x n) * (y (n+1)-y n) =
      (x (n+1)-y (n+1)) * (x n-y n)) : X = Y := by
  apply transfer_of_weighted_increment hx hy _ heq
  have hx' : Tendsto (fun n => x (n+1)) atTop (𝓝 X) := hx.comp (tendsto_add_atTop_nat 1)
  simpa using hw.mul (hx'.sub hx)

/-- A real rational weight with nonpositive degree difference has a finite limit. -/
private theorem rational_weight_limit (P Q : Polynomial ℝ) (h : P.degree ≤ Q.degree) :
    ∃ L : ℝ, Tendsto (fun n : ℕ => P.eval (n : ℝ) / Q.eval (n : ℝ)) atTop (𝓝 L) := by
  rcases lt_or_eq_of_le h with hlt | heq
  · exact ⟨0, (Polynomial.div_tendsto_atTop_zero_of_degree_lt hlt).comp
      tendsto_natCast_atTop_atTop⟩
  · exact ⟨_, (Polynomial.div_tendsto_atTop_leadingCoeff_div_of_degree_eq heq).comp
      tendsto_natCast_atTop_atTop⟩

/-- The degree cutoff for convergent finite endpoints and a rational weight P/Q. -/
theorem transfer_of_degree_le {x y : ℕ → ℝ} {X Y : ℝ} (P Q : Polynomial ℝ)
    (hdegree : P.degree ≤ Q.degree)
    (hx : Tendsto x atTop (𝓝 X)) (hy : Tendsto y atTop (𝓝 Y))
    (heq : ∀ᶠ n : ℕ in atTop, P.eval (n : ℝ) / Q.eval (n : ℝ) *
      (x (n+1)-x n) * (y (n+1)-y n) = (x (n+1)-y (n+1)) * (x n-y n)) : X = Y := by
  obtain ⟨_, hw⟩ := rational_weight_limit P Q hdegree
  exact transfer_of_finite_weight hx hy hw heq

/-- Decay after multiplication by every monomial implies decay after
multiplication by every polynomial. -/
private theorem polynomial_times_error {x : ℕ → ℝ} {X : ℝ}
    (hfast : ∀ k : ℕ, Tendsto (fun n : ℕ => (n : ℝ)^k * (x n-X)) atTop (𝓝 0))
    (P : Polynomial ℝ) : Tendsto (fun n : ℕ => P.eval (n : ℝ) * (x n-X)) atTop (𝓝 0) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simpa [add_mul] using hp.add hq
  | monomial k a =>
    have ha : Tendsto (fun _ : ℕ => a) atTop (𝓝 a) := tendsto_const_nhds
    simpa [Polynomial.eval_monomial, mul_assoc] using ha.mul (hfast k)

/-- Superpolynomial decay of the first endpoint forces transfer for every
rational weight P/Q with Q a nonzero polynomial. -/
theorem transfer_of_superpolynomial {x y : ℕ → ℝ} {X Y : ℝ} (P Q : Polynomial ℝ)
    (hQ : Q ≠ 0) (hy : Tendsto y atTop (𝓝 Y))
    (hfast : ∀ k : ℕ, Tendsto (fun n : ℕ => (n : ℝ)^k * (x n-X)) atTop (𝓝 0))
    (heq : ∀ᶠ n : ℕ in atTop, P.eval (n : ℝ) / Q.eval (n : ℝ) *
      (x (n+1)-x n) * (y (n+1)-y n) = (x (n+1)-y (n+1)) * (x n-y n)) : X = Y := by
  have hx : Tendsto x atTop (𝓝 X) := by
    have h0 := (hfast 0).add (tendsto_const_nhds (x := X))
    simpa using h0
  apply transfer_of_weighted_increment hx hy _ heq
  have shifted := (polynomial_times_error hfast (P.comp (Polynomial.X-1))).comp
    (tendsto_add_atTop_nat 1)
  have hshift : Tendsto (fun n : ℕ => P.eval (n : ℝ) * (x (n+1)-X)) atTop (𝓝 0) := by
    simpa [Function.comp_def, Polynomial.eval_comp] using shifted
  have hinc : Tendsto (fun n : ℕ => P.eval (n : ℝ) * (x (n+1)-x n)) atTop (𝓝 0) := by
    have diff (n : ℕ) : P.eval (n : ℝ) * (x (n+1)-X) - P.eval (n : ℝ) * (x n-X) =
        P.eval (n : ℝ) * (x (n+1)-x n) := by ring
    simpa only [diff, sub_zero] using hshift.sub (polynomial_times_error hfast P)
  obtain ⟨L, hrec⟩ := rational_weight_limit 1 Q (by
    rw [Polynomial.degree_one, Polynomial.zero_le_degree_iff]
    exact hQ)
  simpa [div_eq_mul_inv, mul_left_comm, mul_assoc, mul_comm] using hrec.mul hinc

/-- The superpolynomial hypothesis can be imposed on either endpoint. -/
theorem transfer_of_either_superpolynomial {x y : ℕ → ℝ} {X Y : ℝ} (P Q : Polynomial ℝ)
    (hQ : Q ≠ 0) (hx : Tendsto x atTop (𝓝 X)) (hy : Tendsto y atTop (𝓝 Y))
    (hfast : (∀ k : ℕ, Tendsto (fun n : ℕ => (n : ℝ)^k * (x n-X)) atTop (𝓝 0)) ∨
             (∀ k : ℕ, Tendsto (fun n : ℕ => (n : ℝ)^k * (y n-Y)) atTop (𝓝 0)))
    (heq : ∀ᶠ n : ℕ in atTop, P.eval (n : ℝ) / Q.eval (n : ℝ) *
      (x (n+1)-x n) * (y (n+1)-y n) = (x (n+1)-y (n+1)) * (x n-y n)) : X = Y := by
  rcases hfast with hf | hf
  · exact transfer_of_superpolynomial P Q hQ hy hf heq
  · apply Eq.symm
    apply transfer_of_superpolynomial P Q hQ hx hf
    filter_upwards [heq] with n hn
    calc
      _ = P.eval (n : ℝ) / Q.eval (n : ℝ) * (x (n+1)-x n) * (y (n+1)-y n) := by ring
      _ = (x (n+1)-y (n+1)) * (x n-y n) := hn
      _ = _ := by ring

#print axioms four_point_homogeneous
#print axioms four_point_affine
#print axioms transfer_of_weighted_increment
#print axioms transfer_of_finite_weight
#print axioms transfer_of_degree_le
#print axioms transfer_of_superpolynomial
#print axioms transfer_of_either_superpolynomial

end EndpointTransfer
