import Erdos130.NonedgeNonsquare
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# The nonedge squared distance in the original rational parameters

The Cayley-variable calculation in `NonedgeNonsquare` is useful for detecting
an odd prime factor, but rational values of a Cayley variable do not in general
come from rational values of the original parameter.  This file therefore
records the distance directly as a quotient of polynomials in the original
parameters `t_j`.

The quadratic algebra below is only a bookkeeping device for a real and an
imaginary polynomial.  Its generator squares to `-1`, so its norm is exactly
`re^2 + im^2`.
-/

namespace Erdos130.ActualTNonedge

open scoped BigOperators ComplexConjugate
open MvPolynomial

noncomputable section

open Erdos130.NonedgeNonsquare

abbrev TPoly (I : Type*) := MvPolynomial I ℚ

/-- Gaussian polynomials in the original parameters. -/
abbrev GaussianTPoly (I : Type*) :=
  QuadraticAlgebra (TPoly I) (-1) 0

/-- Numerator of
`q(t) = ((1-t²)² - 2t(1-t²)i)/(1+t²)²`. -/
def qNumerator {I : Type*} (j : I) : GaussianTPoly I :=
  ⟨(1 - X j ^ 2) ^ 2, -2 * X j * (1 - X j ^ 2)⟩

/-- Denominator of the same expression. -/
def qDenominator {I : Type*} (j : I) : TPoly I :=
  (1 + X j ^ 2) ^ 2

/-- Numerator of the product point belonging to `S`. -/
def zNumerator {I : Type*} [DecidableEq I] (S : Finset I) :
    GaussianTPoly I :=
  ∏ j ∈ S, qNumerator j

/-- Denominator of the product point belonging to `S`. -/
def zDenominator {I : Type*} [DecidableEq I] (S : Finset I) : TPoly I :=
  ∏ j ∈ S, qDenominator j

/-- Cross-multiplied Gaussian numerator of `z_S-z_T`. -/
def differenceNumerator {I : Type*} [DecidableEq I]
    (S T : Finset I) : GaussianTPoly I :=
  zNumerator S * algebraMap (TPoly I) (GaussianTPoly I) (zDenominator T) -
    zNumerator T * algebraMap (TPoly I) (GaussianTPoly I) (zDenominator S)

/-- Polynomial numerator of the actual squared distance. -/
def squaredDistanceNumerator {I : Type*} [DecidableEq I]
    (S T : Finset I) : TPoly I :=
  QuadraticAlgebra.norm (differenceNumerator S T)

/-- Polynomial denominator of the actual squared distance. -/
def squaredDistanceDenominator {I : Type*} [DecidableEq I]
    (S T : Finset I) : TPoly I :=
  (zDenominator S * zDenominator T) ^ 2

/-- Evaluation of a Gaussian polynomial at rational original parameters,
followed by the embedding `i ↦ Complex.I`. -/
def complexEval {I : Type*} (t : I → ℚ) : GaussianTPoly I →+* ℂ where
  toFun w :=
    (MvPolynomial.eval t w.re : ℚ) +
      Complex.I * (MvPolynomial.eval t w.im : ℚ)
  map_zero' := by
    change (((0 : ℚ) : ℂ) + Complex.I * ((0 : ℚ) : ℂ)) = 0
    simp
  map_one' := by
    simp only [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
      map_one, map_zero]
    simp
  map_add' u v := by
    simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
      MvPolynomial.eval_add]
    push_cast
    ring
  map_mul' u v := by
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
      map_add, map_mul, map_neg, map_one, map_zero]
    push_cast
    simp only [neg_mul, zero_mul, add_zero]
    symm
    calc
      (((MvPolynomial.eval t u.re : ℚ) : ℂ) +
          Complex.I * ((MvPolynomial.eval t u.im : ℚ) : ℂ)) *
        (((MvPolynomial.eval t v.re : ℚ) : ℂ) +
          Complex.I * ((MvPolynomial.eval t v.im : ℚ) : ℂ)) =
          ((MvPolynomial.eval t u.re : ℚ) : ℂ) *
              ((MvPolynomial.eval t v.re : ℚ) : ℂ) +
            Complex.I * ((MvPolynomial.eval t u.re : ℚ) : ℂ) *
              ((MvPolynomial.eval t v.im : ℚ) : ℂ) +
            Complex.I * ((MvPolynomial.eval t u.im : ℚ) : ℂ) *
              ((MvPolynomial.eval t v.re : ℚ) : ℂ) +
            (Complex.I * Complex.I) *
              (((MvPolynomial.eval t u.im : ℚ) : ℂ) *
                ((MvPolynomial.eval t v.im : ℚ) : ℂ)) := by ring
      _ = _ := by rw [Complex.I_mul_I]; ring

@[simp]
theorem complexEval_mk {I : Type*} (t : I → ℚ) (u v : TPoly I) :
    complexEval t (⟨u, v⟩ : GaussianTPoly I) =
      (MvPolynomial.eval t u : ℚ) +
        Complex.I * (MvPolynomial.eval t v : ℚ) := rfl

@[simp]
theorem complexEval_algebraMap {I : Type*} (t : I → ℚ) (u : TPoly I) :
    complexEval t (algebraMap (TPoly I) (GaussianTPoly I) u) =
      (MvPolynomial.eval t u : ℚ) := by
  change (((MvPolynomial.eval t u : ℚ) : ℂ) +
    Complex.I * ((MvPolynomial.eval t 0 : ℚ) : ℂ)) =
      ((MvPolynomial.eval t u : ℚ) : ℂ)
  simp

theorem eval_qDenominator {I : Type*} (t : I → ℚ) (j : I) :
    MvPolynomial.eval t (qDenominator j) = (1 + (t j) ^ 2) ^ 2 := by
  simp [qDenominator]

theorem eval_qDenominator_pos {I : Type*} (t : I → ℚ) (j : I) :
    0 < MvPolynomial.eval t (qDenominator j) := by
  rw [eval_qDenominator]
  positivity

theorem eval_zDenominator_pos {I : Type*} [DecidableEq I]
    (t : I → ℚ) (S : Finset I) :
    0 < MvPolynomial.eval t (zDenominator S) := by
  classical
  rw [zDenominator, MvPolynomial.eval_prod]
  exact Finset.prod_pos fun j hj ↦ eval_qDenominator_pos t j

/-- The elementary rational identity for a single reciprocal factor. -/
theorem productModel_q_eq_explicit (u : ℚ)
    (hu : 1 - u ^ 2 ≠ 0) :
    Erdos130.ProductModel.q u =
      ((((1 - u ^ 2) ^ 2 : ℚ) : ℂ) +
          Complex.I * ((-2 * u * (1 - u ^ 2) : ℚ) : ℂ)) /
        (((1 + u ^ 2) ^ 2 : ℚ) : ℂ) := by
  have hp : 1 + u ^ 2 ≠ 0 := by positivity
  have hx := Erdos130.ProductModel.x_ne_zero u
  simp only [Erdos130.ProductModel.x, Erdos130.ProductModel.a] at hx
  push_cast at hx
  simp only [Erdos130.ProductModel.q, Erdos130.ProductModel.x,
    Erdos130.ProductModel.a]
  push_cast
  have huC : (1 : ℂ) - (u : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hu
  have hpC : (1 : ℂ) + (u : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hp
  have hx' :
      (1 : ℂ) + Complex.I * 2 * (u : ℂ) /
          (1 - (u : ℂ) ^ 2) ≠ 0 := by
    convert hx using 1 <;> ring
  rw [inv_eq_one_div]
  have hdenForm :
      (1 : ℂ) + Complex.I *
          (2 * (u : ℂ) / (1 - (u : ℂ) ^ 2)) =
        1 + Complex.I * 2 * (u : ℂ) / (1 - (u : ℂ) ^ 2) := by
    ring
  rw [hdenForm]
  rw [div_eq_iff hx']
  field_simp [huC, hpC]
  calc
    (1 + (u : ℂ) ^ 2) ^ 2 =
        (1 - (u : ℂ) ^ 2) ^ 2 + (2 * (u : ℂ)) ^ 2 := by ring
    _ = (1 - (u : ℂ) ^ 2) ^ 2 -
        (2 * (u : ℂ)) ^ 2 * (Complex.I * Complex.I) := by
          rw [Complex.I_mul_I]
          ring
    _ = (1 - (u : ℂ) ^ 2 + -((u : ℂ) * Complex.I * 2)) *
        (1 - (u : ℂ) ^ 2 + (u : ℂ) * Complex.I * 2) := by ring

theorem complexEval_qNumerator {I : Type*} (t : I → ℚ) (j : I) :
    complexEval t (qNumerator j) =
      (((1 - (t j) ^ 2) ^ 2 : ℚ) : ℂ) +
        Complex.I * ((-2 * t j * (1 - (t j) ^ 2) : ℚ) : ℂ) := by
  simp [qNumerator]

/-- Exact quotient formula for one factor, now phrased as polynomial
evaluation. -/
theorem productModel_q_eq_polynomialQuotient {I : Type*}
    (t : I → ℚ) (j : I) (hj : 1 - (t j) ^ 2 ≠ 0) :
    Erdos130.ProductModel.q (t j) =
      complexEval t (qNumerator j) /
        (MvPolynomial.eval t (qDenominator j) : ℂ) := by
  rw [productModel_q_eq_explicit (t j) hj,
    complexEval_qNumerator, eval_qDenominator]

/-- Exact quotient formula for the product point. -/
theorem productModel_z_eq_polynomialQuotient
    {I : Type*} [DecidableEq I] (t : I → ℚ) (S : Finset I)
    (hgood : ∀ j ∈ S, 1 - (t j) ^ 2 ≠ 0) :
    Erdos130.ProductModel.z t S =
      complexEval t (zNumerator S) /
        (MvPolynomial.eval t (zDenominator S) : ℂ) := by
  classical
  simp only [Erdos130.ProductModel.z, zNumerator, zDenominator,
    map_prod, MvPolynomial.eval_prod]
  push_cast
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro j hj
  exact productModel_q_eq_polynomialQuotient t j (hgood j hj)

/-- Evaluation commutes with the quadratic norm; on the complex side this is
the usual Euclidean norm-square. -/
theorem normSq_complexEval {I : Type*} (t : I → ℚ)
    (w : GaussianTPoly I) :
    Complex.normSq (complexEval t w) =
      (MvPolynomial.eval t (QuadraticAlgebra.norm w) : ℚ) := by
  change Complex.normSq
      (((MvPolynomial.eval t w.re : ℚ) : ℂ) +
        Complex.I * ((MvPolynomial.eval t w.im : ℚ) : ℂ)) =
    ((MvPolynomial.eval t
      (w.re * w.re + 0 * w.re * w.im - (-1) * w.im * w.im) : ℚ) : ℝ)
  simp [Complex.normSq_apply]

/-- The actual Euclidean squared distance is exactly the specialization of
the displayed rational function in the original `t` variables. -/
theorem productModel_normSq_eq_polynomialQuotient
    {I : Type*} [DecidableEq I] (t : I → ℚ) (S T : Finset I)
    (hgoodS : ∀ j ∈ S, 1 - (t j) ^ 2 ≠ 0)
    (hgoodT : ∀ j ∈ T, 1 - (t j) ^ 2 ≠ 0) :
    Complex.normSq
        (Erdos130.ProductModel.z t S - Erdos130.ProductModel.z t T) =
      ((MvPolynomial.eval t (squaredDistanceNumerator S T) /
          MvPolynomial.eval t (squaredDistanceDenominator S T) : ℚ) : ℝ) := by
  have hSpos := eval_zDenominator_pos t S
  have hTpos := eval_zDenominator_pos t T
  have hS0 : MvPolynomial.eval t (zDenominator S) ≠ 0 := ne_of_gt hSpos
  have hT0 : MvPolynomial.eval t (zDenominator T) ≠ 0 := ne_of_gt hTpos
  rw [productModel_z_eq_polynomialQuotient t S hgoodS,
    productModel_z_eq_polynomialQuotient t T hgoodT]
  have hdiff :
      complexEval t (zNumerator S) /
          (MvPolynomial.eval t (zDenominator S) : ℚ) -
        complexEval t (zNumerator T) /
          (MvPolynomial.eval t (zDenominator T) : ℚ) =
      complexEval t (differenceNumerator S T) /
        ((MvPolynomial.eval t (zDenominator S) : ℚ) *
          (MvPolynomial.eval t (zDenominator T) : ℚ)) := by
    simp only [differenceNumerator, map_sub, map_mul,
      complexEval_algebraMap]
    field_simp [hS0, hT0]
  rw [hdiff, Complex.normSq_div, normSq_complexEval]
  have hdenNorm :
      Complex.normSq
          (((MvPolynomial.eval t (zDenominator S) : ℚ) : ℂ) *
            ((MvPolynomial.eval t (zDenominator T) : ℚ) : ℂ)) =
        (((MvPolynomial.eval t (zDenominator S) *
          MvPolynomial.eval t (zDenominator T)) ^ 2 : ℚ) : ℝ) := by
    simp [Complex.normSq_apply, pow_two]
  rw [hdenNorm]
  simp only [squaredDistanceNumerator, squaredDistanceDenominator,
    MvPolynomial.eval_pow, MvPolynomial.eval_mul]
  norm_cast

/- The generic-field evaluation layer is developed in
`ActualTGenericEval.lean`; keeping the draft below commented avoids duplicate
declarations while preserving the derivation during the proof audit.

section GenericFieldEvaluation

variable {F : Type*} [Field F] [CharZero F]

/-- Evaluate the original-parameter polynomial ring in an arbitrary
characteristic-zero field. -/
def tEvalHom {I : Type*} (t : I → F) : TPoly I →+* F :=
  MvPolynomial.eval₂Hom (algebraMap ℚ F) t

/-- Evaluate a Gaussian polynomial by sending its formal generator to a
chosen square root `ii` of `-1`. -/
def gaussianEval {I : Type*} (ii : F) (hii : ii ^ 2 = -1)
    (t : I → F) : GaussianTPoly I →+* F where
  toFun w := tEvalHom t w.re + ii * tEvalHom t w.im
  map_zero' := by simp [tEvalHom]
  map_one' := by
    simp only [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
    simp [tEvalHom]
  map_add' u v := by
    simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, map_add]
    ring
  map_mul' u v := by
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, map_add,
      map_mul, map_neg, map_one, map_zero, neg_mul, zero_mul, add_zero]
    rw [show ii * ii = -1 by simpa [pow_two] using hii]
    ring

@[simp]
theorem gaussianEval_mk {I : Type*} (ii : F) (hii : ii ^ 2 = -1)
    (t : I → F) (u v : TPoly I) :
    gaussianEval ii hii t (⟨u, v⟩ : GaussianTPoly I) =
      tEvalHom t u + ii * tEvalHom t v := rfl

@[simp]
theorem gaussianEval_algebraMap {I : Type*}
    (ii : F) (hii : ii ^ 2 = -1) (t : I → F) (u : TPoly I) :
    gaussianEval ii hii t
        (algebraMap (TPoly I) (GaussianTPoly I) u) = tEvalHom t u := by
  change tEvalHom t u + ii * tEvalHom t 0 = tEvalHom t u
  simp

@[simp]
theorem tEvalHom_X {I : Type*} (t : I → F) (j : I) :
    tEvalHom t (MvPolynomial.X j) = t j := by
  simp [tEvalHom]

theorem tEvalHom_qDenominator {I : Type*} (t : I → F) (j : I) :
    tEvalHom t (qDenominator j) = (1 + (t j) ^ 2) ^ 2 := by
  simp [tEvalHom, qDenominator]

theorem symbolicQ_eq_explicit (ii u : F) (hii : ii ^ 2 = -1)
    (hminus : 1 - u ^ 2 ≠ 0) (hplus : 1 + u ^ 2 ≠ 0) :
    symbolicQ ii u =
      ((1 - u ^ 2) ^ 2 + ii * (-2 * u * (1 - u ^ 2))) /
        (1 + u ^ 2) ^ 2 := by
  have hden : 1 + ii * (2 * u / (1 - u ^ 2)) ≠ 0 := by
    intro h
    have hmul := congrArg
      (fun z : F ↦ z * (1 - ii * (2 * u / (1 - u ^ 2)))) h
    simp only [zero_mul] at hmul
    have hnorm :
        (1 + ii * (2 * u / (1 - u ^ 2))) *
            (1 - ii * (2 * u / (1 - u ^ 2))) =
          (1 + u ^ 2) ^ 2 / (1 - u ^ 2) ^ 2 := by
      field_simp [hminus]
      rw [show ii * ii = -1 by simpa [pow_two] using hii]
      ring
    rw [hnorm] at hmul
    exact (div_ne_zero (pow_ne_zero _ hplus) (pow_ne_zero _ hminus)) hmul
  dsimp [symbolicQ, symbolicA]
  rw [inv_eq_one_div, div_eq_iff hden]
  field_simp [hminus, hplus]
  calc
    (1 + u ^ 2) ^ 2 = (1 - u ^ 2) ^ 2 + (2 * u) ^ 2 := by ring
    _ = (1 - u ^ 2) ^ 2 - (2 * u) ^ 2 * (ii * ii) := by
      rw [show ii * ii = -1 by simpa [pow_two] using hii]
      ring
    _ = ((1 - u ^ 2) ^ 2 + ii * (-2 * u * (1 - u ^ 2))) *
        (1 - u ^ 2 + ii * (2 * u)) := by ring

theorem gaussianEval_qNumerator {I : Type*}
    (ii : F) (hii : ii ^ 2 = -1) (t : I → F) (j : I) :
    gaussianEval ii hii t (qNumerator j) =
      (1 - (t j) ^ 2) ^ 2 +
        ii * (-2 * t j * (1 - (t j) ^ 2)) := by
  simp [qNumerator, tEvalHom]

theorem symbolicQ_eq_polynomialQuotient {I : Type*}
    (ii : F) (hii : ii ^ 2 = -1) (t : I → F) (j : I)
    (hminus : 1 - (t j) ^ 2 ≠ 0) (hplus : 1 + (t j) ^ 2 ≠ 0) :
    symbolicQ ii (t j) =
      gaussianEval ii hii t (qNumerator j) /
        tEvalHom t (qDenominator j) := by
  rw [symbolicQ_eq_explicit ii (t j) hii hminus hplus,
    gaussianEval_qNumerator, tEvalHom_qDenominator]

theorem symbolicZ_eq_polynomialQuotient
    {I : Type*} [DecidableEq I]
    (ii : F) (hii : ii ^ 2 = -1) (t : I → F) (S : Finset I)
    (hgood : ∀ j ∈ S, 1 - (t j) ^ 2 ≠ 0 ∧ 1 + (t j) ^ 2 ≠ 0) :
    symbolicZ ii t S =
      gaussianEval ii hii t (zNumerator S) /
        tEvalHom t (zDenominator S) := by
  classical
  simp only [symbolicZ, zNumerator, zDenominator, map_prod,
    Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro j hj
  exact symbolicQ_eq_polynomialQuotient ii hii t j
    (hgood j hj).1 (hgood j hj).2

theorem tEval_norm_eq_gaussian_mul_conj {I : Type*}
    (ii : F) (hii : ii ^ 2 = -1) (t : I → F)
    (w : GaussianTPoly I) :
    tEvalHom t (QuadraticAlgebra.norm w) =
      gaussianEval ii hii t w * gaussianEval (-ii)
        (by simpa using hii) t w := by
  simp only [QuadraticAlgebra.norm_def, gaussianEval, map_add, map_mul,
    map_sub, map_neg, map_zero, map_one]
  rw [show ii * ii = -1 by simpa [pow_two] using hii]
  ring

/-- Exact function-field version of the original-parameter quotient. -/
theorem symbolicSquaredDistance_eq_polynomialQuotient
    {I : Type*} [DecidableEq I]
    (ii : F) (hii : ii ^ 2 = -1) (t : I → F) (S T : Finset I)
    (hgood : ∀ j ∈ S ∪ T,
      1 - (t j) ^ 2 ≠ 0 ∧ 1 + (t j) ^ 2 ≠ 0) :
    symbolicSquaredDistance ii t S T =
      tEvalHom t (squaredDistanceNumerator S T) /
        tEvalHom t (squaredDistanceDenominator S T) := by
  have hS : ∀ j ∈ S, 1 - (t j) ^ 2 ≠ 0 ∧ 1 + (t j) ^ 2 ≠ 0 :=
    fun j hj ↦ hgood j (Finset.mem_union_left T hj)
  have hT : ∀ j ∈ T, 1 - (t j) ^ 2 ≠ 0 ∧ 1 + (t j) ^ 2 ≠ 0 :=
    fun j hj ↦ hgood j (Finset.mem_union_right S hj)
  have hdenS : tEvalHom t (zDenominator S) ≠ 0 := by
    rw [zDenominator, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun j hj ↦ by
      rw [tEvalHom_qDenominator]
      exact pow_ne_zero _ (hS j hj).2
  have hdenT : tEvalHom t (zDenominator T) ≠ 0 := by
    rw [zDenominator, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun j hj ↦ by
      rw [tEvalHom_qDenominator]
      exact pow_ne_zero _ (hT j hj).2
  rw [symbolicSquaredDistance,
    symbolicZ_eq_polynomialQuotient ii hii t S hS,
    symbolicZ_eq_polynomialQuotient ii hii t T hT,
    symbolicZ_eq_polynomialQuotient (-ii) (by simpa using hii) t S hS,
    symbolicZ_eq_polynomialQuotient (-ii) (by simpa using hii) t T hT]
  have hfirst :
      gaussianEval ii hii t (zNumerator S) / tEvalHom t (zDenominator S) -
          gaussianEval ii hii t (zNumerator T) / tEvalHom t (zDenominator T) =
        gaussianEval ii hii t (differenceNumerator S T) /
          (tEvalHom t (zDenominator S) * tEvalHom t (zDenominator T)) := by
    simp only [differenceNumerator, map_sub, map_mul,
      gaussianEval_algebraMap]
    field_simp [hdenS, hdenT]
  have hsecond :
      gaussianEval (-ii) (by simpa using hii) t (zNumerator S) /
            tEvalHom t (zDenominator S) -
          gaussianEval (-ii) (by simpa using hii) t (zNumerator T) /
            tEvalHom t (zDenominator T) =
        gaussianEval (-ii) (by simpa using hii) t
            (differenceNumerator S T) /
          (tEvalHom t (zDenominator S) * tEvalHom t (zDenominator T)) := by
    simp only [differenceNumerator, map_sub, map_mul,
      gaussianEval_algebraMap]
    field_simp [hdenS, hdenT]
  rw [hfirst, hsecond]
  simp only [squaredDistanceNumerator, squaredDistanceDenominator, map_pow,
    map_mul, tEval_norm_eq_gaussian_mul_conj]
  field_simp [hdenS, hdenT]
  ring

end GenericFieldEvaluation
-/

end

end Erdos130.ActualTNonedge
