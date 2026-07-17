import Erdos130.Definitions
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The rational product model

This file formalizes the elementary metric part of the product construction used
for the finite Johnson-graph blocks.  A rational parameter `t` gives

`x(t) = 1 + i * (2t / (1 - t^2))`, `q(t) = x(t)⁻¹`,

and a finite set `S` is represented by the product of the `q(t_j)` for `j ∈ S`.
The main theorem below says that two sets obtained from the same core by adding
different indices have a positive rational distance (provided their parameters
give different values of `a`).  The equality is an equality of the actual
Euclidean norm on `ℂ`, not merely of squared norms.
-/

namespace Erdos130.ProductModel

open scoped BigOperators

noncomputable section

/-- We use the complex plane as the Euclidean plane. -/
abbrev Plane := ℂ

/-- Cartesian coordinates, in the common point type used by the project. -/
def toPoint (w : Plane) : Erdos130.Point := (w.re, w.im)

/-- The explicit Cartesian squared distance agrees with complex norm-square. -/
theorem sqDist_toPoint (w₁ w₂ : Plane) :
    Erdos130.sqDist (toPoint w₁) (toPoint w₂) =
      Complex.normSq (w₁ - w₂) := by
  simp [Erdos130.sqDist, toPoint, Complex.normSq_apply, pow_two]

/-- The project's explicit Euclidean distance agrees with the complex norm. -/
theorem euclideanDist_toPoint (w₁ w₂ : Plane) :
    Erdos130.euclideanDist (toPoint w₁) (toPoint w₂) = ‖w₁ - w₂‖ := by
  rw [Erdos130.euclideanDist, sqDist_toPoint, Complex.norm_def]

/-- The rational ordinate in the standard rational parametrization. -/
def a (t : ℚ) : ℚ := 2 * t / (1 - t ^ 2)

/-- The point `1 + i a(t)`. -/
def x (t : ℚ) : Plane := 1 + Complex.I * (a t : ℂ)

/-- The reciprocal factor used in the product construction. -/
def q (t : ℚ) : Plane := (x t)⁻¹

/-- The point assigned to a finite set of indices. -/
def z {ι : Type*} (t : ι → ℚ) (S : Finset ι) : Plane :=
  ∏ j ∈ S, q (t j)

/-- A complex point has rational Cartesian coordinates. -/
def HasRatCoords (w : Plane) : Prop :=
  ∃ u v : ℚ, w.re = (u : ℝ) ∧ w.im = (v : ℝ)

theorem hasRatCoords_one : HasRatCoords (1 : Plane) := by
  exact ⟨1, 0, by simp, by simp⟩

theorem HasRatCoords.mul {w₁ w₂ : Plane}
    (h₁ : HasRatCoords w₁) (h₂ : HasRatCoords w₂) :
    HasRatCoords (w₁ * w₂) := by
  rcases h₁ with ⟨u₁, v₁, hu₁, hv₁⟩
  rcases h₂ with ⟨u₂, v₂, hu₂, hv₂⟩
  refine ⟨u₁ * u₂ - v₁ * v₂, u₁ * v₂ + v₁ * u₂, ?_, ?_⟩
  · simp [hu₁, hv₁, hu₂, hv₂]
  · simp [hu₁, hv₁, hu₂, hv₂]

theorem HasRatCoords.inv {w : Plane} (h : HasRatCoords w) :
    HasRatCoords w⁻¹ := by
  rcases h with ⟨u, v, hu, hv⟩
  refine ⟨u / (u ^ 2 + v ^ 2), -v / (u ^ 2 + v ^ 2), ?_, ?_⟩
  · simp [Complex.inv_re, Complex.normSq_apply, hu, hv, pow_two]
  · simp [Complex.inv_im, Complex.normSq_apply, hu, hv, pow_two]

theorem x_hasRatCoords (t : ℚ) : HasRatCoords (x t) := by
  refine ⟨1, a t, ?_, ?_⟩
  · simp [x]
  · simp [x]

theorem q_hasRatCoords (t : ℚ) : HasRatCoords (q t) := by
  exact (x_hasRatCoords t).inv

theorem z_hasRatCoords {ι : Type*} [DecidableEq ι]
    (t : ι → ℚ) (S : Finset ι) : HasRatCoords (z t S) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa [z] using hasRatCoords_one
  | @insert j S hj ih =>
      simpa [z, Finset.prod_insert, hj] using (q_hasRatCoords (t j)).mul ih

/-- A point has a strictly positive rational Euclidean norm. -/
def HasPositiveRatNorm (w : Plane) : Prop :=
  ∃ d : ℚ, 0 < d ∧ ‖w‖ = (d : ℝ)

theorem HasPositiveRatNorm.mul {w₁ w₂ : Plane}
    (h₁ : HasPositiveRatNorm w₁) (h₂ : HasPositiveRatNorm w₂) :
    HasPositiveRatNorm (w₁ * w₂) := by
  rcases h₁ with ⟨d₁, hd₁, hn₁⟩
  rcases h₂ with ⟨d₂, hd₂, hn₂⟩
  refine ⟨d₁ * d₂, mul_pos hd₁ hd₂, ?_⟩
  rw [Complex.norm_mul, hn₁, hn₂]
  norm_cast

theorem x_ne_zero (t : ℚ) : x t ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp [x] at this

/-- The norm of `x(t)` is rational for the rational-circle parameters. -/
theorem norm_x_rat (t : ℚ) (ht : t ≠ 1) (htm : t ≠ -1) :
    ∃ d : ℚ, 0 < d ∧ ‖x t‖ = (d : ℝ) := by
  have hden : 1 - t ^ 2 ≠ 0 := by
    intro h
    have hs : t ^ 2 = 1 := (sub_eq_zero.mp h).symm
    have : t = 1 ∨ t = -1 := (sq_eq_one_iff).mp hs
    exact this.elim ht htm
  let d : ℚ := |(1 + t ^ 2) / (1 - t ^ 2)|
  have hnum : 0 < (1 + t ^ 2 : ℚ) := by positivity
  have hd : 0 < d := abs_pos.mpr (div_ne_zero (ne_of_gt hnum) hden)
  refine ⟨d, hd, ?_⟩
  rw [Complex.norm_def]
  have hsq : Complex.normSq (x t) = ((d : ℚ) : ℝ) ^ 2 := by
    rw [show Complex.normSq (x t) = 1 + ((a t : ℚ) : ℝ) ^ 2 by
      simp [x, Complex.normSq_apply, pow_two]]
    rw [show (((d : ℚ) : ℝ)) ^ 2 = (((((1 + t ^ 2) / (1 - t ^ 2)) ^ 2 : ℚ) : ℝ)) by
      simp [d, sq_abs]]
    norm_cast
    simp only [a]
    field_simp
    ring
  rw [hsq, Real.sqrt_sq_eq_abs]
  exact abs_of_pos (Rat.cast_pos.mpr hd)

theorem q_hasPositiveRatNorm (t : ℚ) (ht : t ≠ 1) (htm : t ≠ -1) :
    HasPositiveRatNorm (q t) := by
  rcases norm_x_rat t ht htm with ⟨d, hd, hx⟩
  refine ⟨d⁻¹, inv_pos.mpr hd, ?_⟩
  simp only [q, norm_inv, hx]
  norm_cast

/-- The reciprocal-difference identity behind the Johnson-edge formula. -/
theorem q_sub_q (s t : ℚ) :
    q s - q t = Complex.I * ((a t - a s : ℚ) : ℂ) * q s * q t := by
  have hs := x_ne_zero s
  have ht := x_ne_zero t
  rw [q, q]
  field_simp
  simp only [x]
  push_cast
  ring

theorem q_sub_hasPositiveRatNorm (s t : ℚ)
    (hs₁ : s ≠ 1) (hsm₁ : s ≠ -1)
    (ht₁ : t ≠ 1) (htm₁ : t ≠ -1)
    (ha : a s ≠ a t) :
    HasPositiveRatNorm (q s - q t) := by
  have hdiff : a t - a s ≠ 0 := sub_ne_zero.mpr (Ne.symm ha)
  rcases q_hasPositiveRatNorm s hs₁ hsm₁ with ⟨ds, hds, hqs⟩
  rcases q_hasPositiveRatNorm t ht₁ htm₁ with ⟨dt, hdt, hqt⟩
  let e : ℚ := |a t - a s| * ds * dt
  have he : 0 < e := by
    exact mul_pos (mul_pos (abs_pos.mpr hdiff) hds) hdt
  refine ⟨e, he, ?_⟩
  rw [q_sub_q, Complex.norm_mul, Complex.norm_mul, Complex.norm_mul,
    Complex.norm_I, one_mul,
    Complex.norm_ratCast, hqs, hqt]
  norm_cast

theorem z_insert {ι : Type*} [DecidableEq ι] (t : ι → ℚ)
    (R : Finset ι) (j : ι) (hj : j ∉ R) :
    z t (insert j R) = q (t j) * z t R := by
  simp [z, Finset.prod_insert, hj]

/-- Exact complex factorization for two sets with a common core. -/
theorem johnsonDifferenceFactorization {ι : Type*} [DecidableEq ι]
    (t : ι → ℚ) (R : Finset ι) (i j : ι)
    (hi : i ∉ R) (hj : j ∉ R) :
    z t (insert i R) - z t (insert j R) =
      z t R * (q (t i) - q (t j)) := by
  rw [z_insert t R i hi, z_insert t R j hj]
  ring

/-- Exact Euclidean-distance factorization for a Johnson edge. -/
theorem johnsonDistanceFactorization {ι : Type*} [DecidableEq ι]
    (t : ι → ℚ) (R : Finset ι) (i j : ι)
    (hi : i ∉ R) (hj : j ∉ R) :
    ‖z t (insert i R) - z t (insert j R)‖ =
      (∏ h ∈ R, ‖q (t h)‖) * ‖q (t i) - q (t j)‖ := by
  rw [johnsonDifferenceFactorization t R i j hi hj, Complex.norm_mul]
  simp [z]

theorem z_hasPositiveRatNorm {ι : Type*} [DecidableEq ι]
    (t : ι → ℚ) (R : Finset ι)
    (hgood : ∀ h ∈ R, t h ≠ 1 ∧ t h ≠ -1) :
    HasPositiveRatNorm (z t R) := by
  classical
  induction R using Finset.induction_on with
  | empty =>
      exact ⟨1, by norm_num, by simp [z]⟩
  | @insert h R hh ih =>
      have hpar := hgood h (by simp)
      have hrest : ∀ k ∈ R, t k ≠ 1 ∧ t k ≠ -1 := by
        intro k hk
        exact hgood k (by simp [hk])
      rw [z_insert t R h hh]
      exact (q_hasPositiveRatNorm (t h) hpar.1 hpar.2).mul (ih hrest)

/--
Johnson-adjacent sets have a strictly positive rational Euclidean distance.

The assumptions explicitly say that the new indices are outside the core, all
parameters occurring in the two sets avoid the poles `±1`, and the two new
parameters give distinct values of `a`.  The latter is exactly what prevents the
two represented points from coinciding.
-/
theorem johnsonEdge_hasPositiveRationalDistance
    {ι : Type*} [DecidableEq ι]
    (t : ι → ℚ) (R : Finset ι) (i j : ι)
    (hi : i ∉ R) (hj : j ∉ R)
    (hcore : ∀ h ∈ R, t h ≠ 1 ∧ t h ≠ -1)
    (hiGood : t i ≠ 1 ∧ t i ≠ -1)
    (hjGood : t j ≠ 1 ∧ t j ≠ -1)
    (ha : a (t i) ≠ a (t j)) :
    ∃ d : ℚ, 0 < d ∧
      ‖z t (insert i R) - z t (insert j R)‖ = (d : ℝ) := by
  rw [johnsonDifferenceFactorization t R i j hi hj]
  exact (z_hasPositiveRatNorm t R hcore).mul
    (q_sub_hasPositiveRatNorm (t i) (t j)
      hiGood.1 hiGood.2 hjGood.1 hjGood.2 ha)

/-- The Johnson-edge conclusion in the project's Cartesian point language. -/
theorem johnsonEdge_toPoint_hasPositiveRationalDistance
    {ι : Type*} [DecidableEq ι]
    (t : ι → ℚ) (R : Finset ι) (i j : ι)
    (hi : i ∉ R) (hj : j ∉ R)
    (hcore : ∀ h ∈ R, t h ≠ 1 ∧ t h ≠ -1)
    (hiGood : t i ≠ 1 ∧ t i ≠ -1)
    (hjGood : t j ≠ 1 ∧ t j ≠ -1)
    (ha : a (t i) ≠ a (t j)) :
    ∃ d : ℚ, 0 < d ∧
      Erdos130.euclideanDist (toPoint (z t (insert i R)))
        (toPoint (z t (insert j R))) = (d : ℝ) := by
  rcases johnsonEdge_hasPositiveRationalDistance t R i j hi hj hcore
    hiGood hjGood ha with ⟨d, hd, hdist⟩
  exact ⟨d, hd, (euclideanDist_toPoint _ _).trans hdist⟩

end

end Erdos130.ProductModel
