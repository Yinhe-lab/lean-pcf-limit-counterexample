import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Notation

/-! Last-column ratios of products of inflated integer companion matrices.
The formulas below are over the reals so they apply directly to convergence. -/
namespace Continuants

open Matrix
abbrev M := Matrix (Fin 2) (Fin 2) ℝ

noncomputable def companion (s f : ℕ → ℝ) (n : ℕ) : M :=
  !![0, -(s n * f n); 1, s (n+1) + f n]

noncomputable def product (C : ℕ → M) : ℕ → M
  | 0 => 1
  | n+1 => product C n * C n

noncomputable def scale (s : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => scale s n * s (n+1)

noncomputable def total (w : ℕ → ℝ) (n : ℕ) := ∑ j ∈ Finset.range (n+1), w j

noncomputable def endpoint (C : ℕ → M) (n : ℕ) :=
  product C n 0 1 / product C n 1 1

private theorem row_step (s f : ℕ → ℝ) (n : ℕ) (i : Fin 2) :
    let G := product (companion s f)
    G (n+1) i 0 = G n i 1 ∧ G (n+1) i 1 =
      (s (n+1) + f n) * G n i 1 - s n * f n * G n i 0 := by
  dsimp only
  simp [product, companion, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem row_formula (s f w : ℕ → ℝ) (h0 : w 0 = 1)
    (h : ∀ n, f n * w n = s (n+1) * w (n+1)) (i : Fin 2) (n : ℕ) :
    let G := product (companion s f)
    let v := (1 : M) i 1
    let delta := v - s 0 * (1 : M) i 0
    G n i 1 - s n * G n i 0 = scale s n * w n * delta ∧
      G n i 1 = scale s n * (v + (total w n - 1) * delta) := by
  dsimp only
  induction n with
  | zero => simp [product, scale, total, h0]
  | succ n ih =>
    obtain ⟨hprev, hcur⟩ := row_step s f n i
    have ht : total w (n+1) = total w n + w (n+1) := Finset.sum_range_succ ..
    let G := product (companion s f)
    let δ := (1 : M) i 1 - s 0 * (1 : M) i 0
    have hd : G (n+1) i 1 - s (n+1) * G (n+1) i 0 =
        scale s (n+1) * w (n+1) * δ := by
      change product _ _ _ _ - _ * product _ _ _ _ = _
      rw [hprev, hcur]
      calc
        _ = f n * (G n i 1 - s n * G n i 0) := by dsimp only [G]; ring
        _ = scale s n * (f n * w n) * δ := by rw [show G n i 1 - s n * G n i 0 = _ from ih.1]; ring
        _ = _ := by rw [h]; simp only [scale]; ring
    refine ⟨hd, ?_⟩
    change G (n+1) i 1 = _
    calc
      _ = s (n+1) * G n i 1 + scale s (n+1) * w (n+1) * δ := by
        change G (n+1) i 0 = G n i 1 at hprev
        rw [hprev] at hd
        linarith only [hd]
      _ = _ := by
        rw [show G n i 1 = _ from ih.2, ht]
        dsimp only [scale, δ]
        ring

theorem endpoint_formula (s f w : ℕ → ℝ) (h0 : w 0 = 1)
    (h : ∀ n, f n * w n = s (n+1) * w (n+1)) (hs : ∀ n, 0 < s n)
    (hw : ∀ n, 0 < w n) (n : ℕ) :
    product (companion s f) n 1 1 ≠ 0 ∧
    endpoint (companion s f) n = s 0 / total w n - s 0 := by
  have hsc : ∀ k, 0 < scale s k := by
    intro k; induction k with
    | zero => norm_num [scale]
    | succ k ih => exact mul_pos ih (hs _)
  have hsum : 0 < total w n := Finset.sum_pos (fun j _ => hw j) (by simp)
  have hp := (row_formula s f w h0 h 0 n).2
  have hq := (row_formula s f w h0 h 1 n).2
  simp at hp hq
  constructor
  · rw [hq]
    convert (mul_ne_zero (ne_of_gt (hsc n)) (ne_of_gt hsum)) using 1
  · unfold endpoint
    rw [hp, hq]
    field_simp [ne_of_gt (hsc n), ne_of_gt hsum]
    ring

#print axioms endpoint_formula
end Continuants
