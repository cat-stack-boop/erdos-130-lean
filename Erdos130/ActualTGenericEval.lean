import Erdos130.ActualTNonedge
import Erdos130.NonedgeNonsquare

/-!
# Generic-field evaluation of the original-parameter distance polynomial

The polynomial numerator in `ActualTNonedge` has rational coefficients, but
to detect its factor multiplicities we evaluate it in function fields whose
constant field contains a square root of `-1`.  This file proves the required
identity over an arbitrary characteristic-zero field; no numerical or real
specialization is involved.
-/

namespace Erdos130.ActualTGenericEval

open scoped BigOperators
open MvPolynomial
open Erdos130.ActualTNonedge
open Erdos130.NonedgeNonsquare

noncomputable section

variable {I K : Type*} [Field K] [CharZero K]

/-- Evaluate the formal Gaussian pair by sending its generator to `ii`. -/
def gaussianEval (ii : K) (hii : ii ^ 2 = -1) (t : I → K) :
    GaussianTPoly I →+* K where
  toFun w :=
    MvPolynomial.eval₂ (algebraMap ℚ K) t w.re +
      ii * MvPolynomial.eval₂ (algebraMap ℚ K) t w.im
  map_zero' := by
    change MvPolynomial.eval₂ (algebraMap ℚ K) t 0 +
      ii * MvPolynomial.eval₂ (algebraMap ℚ K) t 0 = 0
    simp
  map_one' := by
    change MvPolynomial.eval₂ (algebraMap ℚ K) t 1 +
      ii * MvPolynomial.eval₂ (algebraMap ℚ K) t 0 = 1
    simp
  map_add' u v := by
    simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
      MvPolynomial.eval₂_add]
    ring
  map_mul' u v := by
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
      MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul,
      MvPolynomial.eval₂_neg, MvPolynomial.eval₂_one,
      MvPolynomial.eval₂_zero]
    symm
    calc
      (MvPolynomial.eval₂ (algebraMap ℚ K) t u.re +
          ii * MvPolynomial.eval₂ (algebraMap ℚ K) t u.im) *
        (MvPolynomial.eval₂ (algebraMap ℚ K) t v.re +
          ii * MvPolynomial.eval₂ (algebraMap ℚ K) t v.im) =
          MvPolynomial.eval₂ (algebraMap ℚ K) t u.re *
              MvPolynomial.eval₂ (algebraMap ℚ K) t v.re +
            ii * MvPolynomial.eval₂ (algebraMap ℚ K) t u.re *
              MvPolynomial.eval₂ (algebraMap ℚ K) t v.im +
            ii * MvPolynomial.eval₂ (algebraMap ℚ K) t u.im *
              MvPolynomial.eval₂ (algebraMap ℚ K) t v.re +
            (ii * ii) *
              (MvPolynomial.eval₂ (algebraMap ℚ K) t u.im *
                MvPolynomial.eval₂ (algebraMap ℚ K) t v.im) := by ring
      _ = _ := by
        rw [show ii * ii = -1 by simpa [pow_two] using hii]
        ring

@[simp]
theorem gaussianEval_mk (ii : K) (hii : ii ^ 2 = -1) (t : I → K)
    (u v : TPoly I) :
    gaussianEval ii hii t (⟨u, v⟩ : GaussianTPoly I) =
      MvPolynomial.eval₂ (algebraMap ℚ K) t u +
        ii * MvPolynomial.eval₂ (algebraMap ℚ K) t v := rfl

@[simp]
theorem gaussianEval_algebraMap (ii : K) (hii : ii ^ 2 = -1)
    (t : I → K) (u : TPoly I) :
    gaussianEval ii hii t (algebraMap (TPoly I) (GaussianTPoly I) u) =
      MvPolynomial.eval₂ (algebraMap ℚ K) t u := by
  change MvPolynomial.eval₂ (algebraMap ℚ K) t u +
      ii * MvPolynomial.eval₂ (algebraMap ℚ K) t 0 = _
  simp

theorem eval₂_qDenominator (t : I → K) (j : I) :
    MvPolynomial.eval₂ (algebraMap ℚ K) t (qDenominator j) =
      (1 + (t j) ^ 2) ^ 2 := by
  simp [qDenominator]

theorem eval₂_zDenominator [DecidableEq I] (t : I → K) (S : Finset I) :
    MvPolynomial.eval₂ (algebraMap ℚ K) t (zDenominator S) =
      ∏ j ∈ S, (1 + (t j) ^ 2) ^ 2 := by
  classical
  simp [zDenominator, qDenominator]

theorem gaussianEval_qNumerator (ii : K) (hii : ii ^ 2 = -1)
    (t : I → K) (j : I) :
    gaussianEval ii hii t (qNumerator j) =
      (1 - (t j) ^ 2) ^ 2 +
        ii * (-2 * t j * (1 - (t j) ^ 2)) := by
  simp [qNumerator]

/-- The formal Gaussian norm evaluates as multiplication by the value with
`ii` replaced by `-ii`. -/
theorem eval₂_norm_eq_mul_conjugate (ii : K) (hii : ii ^ 2 = -1)
    (t : I → K) (w : GaussianTPoly I) :
    MvPolynomial.eval₂ (algebraMap ℚ K) t (QuadraticAlgebra.norm w) =
      gaussianEval ii hii t w * gaussianEval (-ii) (by simpa using hii) t w := by
  rw [QuadraticAlgebra.norm_def]
  simp only [MvPolynomial.eval₂_add, MvPolynomial.eval₂_sub,
    MvPolynomial.eval₂_mul, MvPolynomial.eval₂_neg,
    MvPolynomial.eval₂_zero, MvPolynomial.eval₂_one,
    map_neg, map_one, zero_mul]
  change _ =
    (MvPolynomial.eval₂ (algebraMap ℚ K) t w.re +
      ii * MvPolynomial.eval₂ (algebraMap ℚ K) t w.im) *
    (MvPolynomial.eval₂ (algebraMap ℚ K) t w.re +
      (-ii) * MvPolynomial.eval₂ (algebraMap ℚ K) t w.im)
  symm
  calc
    (MvPolynomial.eval₂ (algebraMap ℚ K) t w.re +
        ii * MvPolynomial.eval₂ (algebraMap ℚ K) t w.im) *
      (MvPolynomial.eval₂ (algebraMap ℚ K) t w.re +
        (-ii) * MvPolynomial.eval₂ (algebraMap ℚ K) t w.im) =
        MvPolynomial.eval₂ (algebraMap ℚ K) t w.re *
            MvPolynomial.eval₂ (algebraMap ℚ K) t w.re -
          ii ^ 2 * MvPolynomial.eval₂ (algebraMap ℚ K) t w.im *
            MvPolynomial.eval₂ (algebraMap ℚ K) t w.im := by ring
    _ = _ := by rw [hii]; ring

theorem symbolicQ_eq_gaussian_quotient
    (ii : K) (hii : ii ^ 2 = -1) (u : K)
    (hu : 1 - u ^ 2 ≠ 0) (hplus : 1 + u ^ 2 ≠ 0) :
    symbolicQ ii u =
      ((1 - u ^ 2) ^ 2 + ii * (-2 * u * (1 - u ^ 2))) /
        (1 + u ^ 2) ^ 2 := by
  simp only [symbolicQ, symbolicA]
  have hden : 1 + ii * (2 * u / (1 - u ^ 2)) ≠ 0 := by
    intro hzero
    have hlinear : 1 - u ^ 2 + ii * (2 * u) = 0 := by
      have hmul := congrArg (fun z => z * (1 - u ^ 2)) hzero
      field_simp [hu] at hmul
      simpa [mul_assoc] using hmul
    have hprod :
        (1 - u ^ 2 + ii * (2 * u)) *
          (1 - u ^ 2 - ii * (2 * u)) = 0 := by rw [hlinear]; simp
    apply (pow_ne_zero 2 hplus)
    calc
      (1 + u ^ 2) ^ 2 =
          (1 - u ^ 2) ^ 2 - ii ^ 2 * (2 * u) ^ 2 := by rw [hii]; ring
      _ = (1 - u ^ 2 + ii * (2 * u)) *
            (1 - u ^ 2 - ii * (2 * u)) := by ring
      _ = 0 := hprod
  rw [inv_eq_one_div]
  apply (div_eq_iff hden).2
  field_simp [hu, hplus]
  calc
    (1 + u ^ 2) ^ 2 =
        (1 - u ^ 2) ^ 2 - ii ^ 2 * (2 * u) ^ 2 := by rw [hii]; ring
    _ = (1 - u ^ 2 + -(u * ii * 2)) *
        (1 - u ^ 2 + u * ii * 2) := by ring

theorem eval₂_zDenominator_ne_zero [DecidableEq I]
    (t : I → K) (S : Finset I)
    (hplus : ∀ j ∈ S, 1 + (t j) ^ 2 ≠ 0) :
    MvPolynomial.eval₂ (algebraMap ℚ K) t (zDenominator S) ≠ 0 := by
  rw [eval₂_zDenominator]
  exact Finset.prod_ne_zero_iff.mpr fun j hj ↦
    pow_ne_zero _ (hplus j hj)

/-- Generic-field quotient identity for one finite product point. -/
theorem symbolicZ_eq_gaussian_quotient [DecidableEq I]
    (ii : K) (hii : ii ^ 2 = -1) (t : I → K) (S : Finset I)
    (hminus : ∀ j ∈ S, 1 - (t j) ^ 2 ≠ 0)
    (hplus : ∀ j ∈ S, 1 + (t j) ^ 2 ≠ 0) :
    symbolicZ ii t S =
      gaussianEval ii hii t (zNumerator S) /
        MvPolynomial.eval₂ (algebraMap ℚ K) t (zDenominator S) := by
  classical
  simp only [symbolicZ, zNumerator, zDenominator, map_prod,
    MvPolynomial.eval₂_prod]
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro j hj
  rw [gaussianEval_qNumerator, eval₂_qDenominator]
  exact symbolicQ_eq_gaussian_quotient ii hii (t j)
    (hminus j hj) (hplus j hj)

/-- The original-parameter polynomial quotient is exactly the symbolic
squared-distance function in every characteristic-zero field containing a
chosen square root of `-1`. -/
theorem eval₂_squaredDistance_quotient_eq_symbolic
    [DecidableEq I] (ii : K) (hii : ii ^ 2 = -1)
    (t : I → K) (S T : Finset I)
    (hminusS : ∀ j ∈ S, 1 - (t j) ^ 2 ≠ 0)
    (hminusT : ∀ j ∈ T, 1 - (t j) ^ 2 ≠ 0)
    (hplusS : ∀ j ∈ S, 1 + (t j) ^ 2 ≠ 0)
    (hplusT : ∀ j ∈ T, 1 + (t j) ^ 2 ≠ 0) :
    MvPolynomial.eval₂ (algebraMap ℚ K) t
          (squaredDistanceNumerator S T) /
        MvPolynomial.eval₂ (algebraMap ℚ K) t
          (squaredDistanceDenominator S T) =
      symbolicSquaredDistance ii t S T := by
  classical
  let dS := MvPolynomial.eval₂ (algebraMap ℚ K) t (zDenominator S)
  let dT := MvPolynomial.eval₂ (algebraMap ℚ K) t (zDenominator T)
  have hdS : dS ≠ 0 := eval₂_zDenominator_ne_zero t S hplusS
  have hdT : dT ≠ 0 := eval₂_zDenominator_ne_zero t T hplusT
  have hnegii : (-ii) ^ 2 = -1 := by simpa using hii
  have hzS := symbolicZ_eq_gaussian_quotient ii hii t S hminusS hplusS
  have hzT := symbolicZ_eq_gaussian_quotient ii hii t T hminusT hplusT
  have hzbS := symbolicZ_eq_gaussian_quotient (-ii)
    hnegii t S hminusS hplusS
  have hzbT := symbolicZ_eq_gaussian_quotient (-ii)
    hnegii t T hminusT hplusT
  have hdiff (jj : K) (hjj : jj ^ 2 = -1) :
      gaussianEval jj hjj t (differenceNumerator S T) =
        gaussianEval jj hjj t (zNumerator S) * dT -
          gaussianEval jj hjj t (zNumerator T) * dS := by
    simp only [differenceNumerator, map_sub, map_mul,
      gaussianEval_algebraMap]
    change _ = _
    rfl
  rw [squaredDistanceNumerator, squaredDistanceDenominator,
    eval₂_norm_eq_mul_conjugate ii hii t]
  simp only [MvPolynomial.eval₂_pow, MvPolynomial.eval₂_mul]
  rw [hdiff ii hii, hdiff (-ii) hnegii]
  rw [symbolicSquaredDistance]
  rw [hzS, hzT, hzbS, hzbT]
  dsimp [dS, dT] at hdS hdT ⊢
  field_simp [hdS, hdT]

end

end Erdos130.ActualTGenericEval
