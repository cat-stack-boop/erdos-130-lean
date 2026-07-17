import Erdos130.ActualTGenericEval
import Erdos130.CayleyAutomorphism
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Data.Real.Sqrt

/-!
# The original-parameter nonedge numerator has an odd factor

This file transfers the two-variable function-field obstruction back to the
single multivariate polynomial which is actually specialized over `ℚ`.
-/

namespace Erdos130.GlobalNumerator

open scoped BigOperators Polynomial RatFunc ComplexConjugate
open MvPolynomial

noncomputable section

open Erdos130.ActualTNonedge
open Erdos130.ActualTGenericEval
open Erdos130.NonedgeNonsquare
open Erdos130.CayleyAutomorphism

abbrev TestField := RatFunc (RatFunc ℂ)

/-- Keep two original parameters transcendental and give one further left
remnant the rational value `2`.  Every other parameter is set to zero. -/
def testAssignment {I : Type*} [DecidableEq I] (x y e : I) : I → TestField :=
  fun j ↦ if j = x then RatFunc.X
    else if j = y then RatFunc.C (RatFunc.X : RatFunc ℂ)
    else if j = e then RatFunc.C (RatFunc.C (2 : ℂ))
    else 0

@[simp]
theorem symbolicQ_zero {K : Type*} [Field K] (ii : K) :
    symbolicQ ii 0 = 1 := by
  simp [symbolicQ, symbolicA]

theorem one_sub_ratFunc_X_sq_ne_zero {K : Type*} [Field K] :
    (1 : RatFunc K) - RatFunc.X ^ 2 ≠ 0 := by
  have hp : (1 - Polynomial.X ^ 2 : K[X]) ≠ 0 := by
    intro h
    have hc := congrArg (fun p : K[X] ↦ p.coeff 2) h
    simp [Polynomial.coeff_one, Polynomial.coeff_X_pow] at hc
  simpa only [map_sub, map_one, map_pow, RatFunc.algebraMap_X] using
    RatFunc.algebraMap_ne_zero hp

theorem testAssignment_good {I : Type*} [DecidableEq I] (x y e : I) :
    ∀ j, (1 - testAssignment x y e j ^ 2 ≠ 0) ∧
      (1 + testAssignment x y e j ^ 2 ≠ 0) := by
  intro j
  by_cases hjx : j = x
  · subst j
    simp only [testAssignment, if_pos]
    exact ⟨one_sub_ratFunc_X_sq_ne_zero,
      Erdos130.CayleyAutomorphism.one_add_X_sq_ne_zero⟩
  by_cases hjy : j = y
  · subst j
    simp only [testAssignment, hjx, if_false, if_pos]
    constructor
    · simpa only [map_sub, map_one, map_pow, map_zero] using
        RatFunc.C_injective.ne
          (@one_sub_ratFunc_X_sq_ne_zero ℂ _)
    · simpa only [map_add, map_one, map_pow, map_zero] using
        RatFunc.C_injective.ne
          (@Erdos130.CayleyAutomorphism.one_add_X_sq_ne_zero ℂ _ _)
  by_cases hje : j = e
  · subst j
    simp only [testAssignment, hjx, hjy, if_false, if_pos]
    constructor
    · simpa only [map_sub, map_one, map_pow, map_ofNat, map_zero] using
        RatFunc.C_injective.ne (RatFunc.C_injective.ne
          (by norm_num : (1 : ℂ) - 2 ^ 2 ≠ 0))
    · simpa only [map_add, map_one, map_pow, map_ofNat, map_zero] using
        RatFunc.C_injective.ne (RatFunc.C_injective.ne
          (by norm_num : (1 : ℂ) + 2 ^ 2 ≠ 0))
  · simp [testAssignment, hjx, hjy, hje]

theorem symbolicQ_tower_C (ii t : ℂ) :
    symbolicQ (RatFunc.C (RatFunc.C ii) : TestField)
        (RatFunc.C (RatFunc.C t)) =
      RatFunc.C (RatFunc.C (symbolicQ ii t)) := by
  calc
    symbolicQ (RatFunc.C (RatFunc.C ii) : TestField)
        (RatFunc.C (RatFunc.C t)) =
        RatFunc.C
          (symbolicQ (RatFunc.C ii : RatFunc ℂ) (RatFunc.C t)) := by
            symm
            exact map_symbolicQ (algebraMap (RatFunc ℂ) TestField) _ _
    _ = RatFunc.C (RatFunc.C (symbolicQ ii t)) := by
      congr 1
      symm
      exact map_symbolicQ (algebraMap ℂ (RatFunc ℂ)) _ _

theorem symbolicQ_I_two :
    symbolicQ Complex.I (2 : ℂ) = (9 + 12 * Complex.I) / 25 := by
  simp only [symbolicQ, symbolicA]
  apply inv_eq_of_mul_eq_one_right
  norm_num
  ring_nf
  rw [Complex.I_sq]
  norm_num

theorem symbolicQ_negI_two :
    symbolicQ (-Complex.I) (2 : ℂ) = (9 - 12 * Complex.I) / 25 := by
  simp only [symbolicQ, symbolicA]
  apply inv_eq_of_mul_eq_one_right
  norm_num
  ring_nf
  rw [Complex.I_sq]
  norm_num

def leftScale : ℂ := (9 + 12 * Complex.I) / 25
def rightScale : ℂ := (9 - 12 * Complex.I) / 25
def leftRatio : ℂ := 1 - (4 / 3 : ℂ) * Complex.I
def rightRatio : ℂ := 1 + (4 / 3 : ℂ) * Complex.I

theorem leftScale_mul_leftRatio : leftScale * leftRatio = 1 := by
  dsimp [leftScale, leftRatio]
  field_simp
  ring_nf
  rw [Complex.I_sq]
  norm_num

theorem rightScale_mul_rightRatio : rightScale * rightRatio = 1 := by
  dsimp [rightScale, rightRatio]
  field_simp
  ring_nf
  rw [Complex.I_sq]
  norm_num

theorem leftRatio_ne_zero : leftRatio ≠ 0 := by
  intro h
  have hr := congrArg Complex.re h
  norm_num [leftRatio] at hr

theorem leftRatio_ne_one : leftRatio ≠ 1 := by
  intro h
  have hi := congrArg Complex.im h
  norm_num [leftRatio] at hi

theorem scales_mul_isSquare : IsSquare (leftScale * rightScale) := by
  refine ⟨(3 / 5 : ℂ), ?_⟩
  dsimp [leftScale, rightScale]
  field_simp
  ring_nf
  rw [Complex.I_sq]
  norm_num

theorem scales_mul_ne_zero : leftScale * rightScale ≠ 0 := by
  have hl : leftScale ≠ 0 := by
    intro h
    have hbad := leftScale_mul_leftRatio
    rw [h, zero_mul] at hbad
    exact zero_ne_one hbad
  have hr : rightScale ≠ 0 := by
    intro h
    have := rightScale_mul_rightRatio
    rw [h, zero_mul] at this
    exact zero_ne_one this
  exact mul_ne_zero hl hr

theorem ratCast_complex_isSquare (c : ℚ) : IsSquare (c : ℂ) := by
  by_cases hc : 0 ≤ c
  · have hcR : 0 ≤ (c : ℝ) := by exact_mod_cast hc
    refine ⟨((Real.sqrt (c : ℝ) : ℝ) : ℂ), ?_⟩
    apply Complex.ext
    · simp only [Complex.ratCast_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero]
      exact (Real.mul_self_sqrt hcR).symm
    · simp
  · have hcR : 0 ≤ -(c : ℝ) := by
      have : (c : ℝ) < 0 := by exact_mod_cast (lt_of_not_ge hc)
      linarith
    refine ⟨Complex.I * ((Real.sqrt (-(c : ℝ)) : ℝ) : ℂ), ?_⟩
    apply Complex.ext
    · simp only [Complex.ratCast_re, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im,
        zero_mul, one_mul, sub_zero, zero_add, zero_sub]
      rw [Real.mul_self_sqrt hcR]
      norm_num
    · simp

theorem symbolicZ_test_left {I : Type*} [DecidableEq I]
    (ii : TestField) (S : Finset I) (x y e : I)
    (hxS : x ∈ S) (hyS : y ∉ S) (heS : e ∈ S) (hex : e ≠ x) :
    symbolicZ ii (testAssignment x y e) S =
      symbolicQ ii RatFunc.X *
        symbolicQ ii (RatFunc.C (RatFunc.C (2 : ℂ))) := by
  have hxy : x ≠ y := by
    intro h
    exact hyS (h ▸ hxS)
  have hey : e ≠ y := by
    intro h
    exact hyS (h ▸ heS)
  have heErase : e ∈ S.erase x := Finset.mem_erase.mpr ⟨hex, heS⟩
  rw [symbolicZ, ← Finset.mul_prod_erase S
    (fun j ↦ symbolicQ ii (testAssignment x y e j)) hxS]
  rw [← Finset.mul_prod_erase (S.erase x)
    (fun j ↦ symbolicQ ii (testAssignment x y e j)) heErase]
  simp only [testAssignment, if_pos, hxy, hex, hey]
  have hrest :
      ∏ j ∈ (S.erase x).erase e,
          symbolicQ ii
            (if j = x then RatFunc.X
              else if j = y then RatFunc.C (RatFunc.X : RatFunc ℂ)
              else if j = e then RatFunc.C (RatFunc.C (2 : ℂ)) else 0) = 1 := by
    apply Finset.prod_eq_one
    intro j hj
    have hjx : j ≠ x := by
      exact fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 h
    have hje : j ≠ e := (Finset.mem_erase.mp hj).1
    have hjy : j ≠ y := by
      intro h
      exact hyS (h ▸ (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).2)
    simp [hjx, hjy, hje, symbolicQ_zero]
  rw [hrest]
  simp

theorem symbolicZ_test_right {I : Type*} [DecidableEq I]
    (ii : TestField) (T : Finset I) (x y e : I)
    (hxT : x ∉ T) (hyT : y ∈ T) (heT : e ∉ T) :
    symbolicZ ii (testAssignment x y e) T =
      symbolicQ ii (RatFunc.C (RatFunc.X : RatFunc ℂ)) := by
  have hxy : x ≠ y := by
    intro h
    exact hxT (h ▸ hyT)
  have hey : e ≠ y := by
    intro h
    exact heT (h ▸ hyT)
  rw [symbolicZ, ← Finset.mul_prod_erase T
    (fun j ↦ symbolicQ ii (testAssignment x y e j)) hyT]
  have hrest :
      ∏ j ∈ T.erase y, symbolicQ ii (testAssignment x y e j) = 1 := by
    apply Finset.prod_eq_one
    intro j hj
    have hjT : j ∈ T := (Finset.mem_erase.mp hj).2
    have hjy : j ≠ y := (Finset.mem_erase.mp hj).1
    have hjx : j ≠ x := fun h ↦ hxT (h ▸ hjT)
    have hje : j ≠ e := fun h ↦ heT (h ▸ hjT)
    simp [testAssignment, hjx, hjy, hje, symbolicQ_zero]
  rw [hrest]
  simp [testAssignment, Ne.symm hxy]

/-- Under the test assignment, the full set-product distance is a nonzero
square scalar times the audited two-variable normalized obstruction. -/
theorem symbolicSquaredDistance_test_factorization
    {I : Type*} [DecidableEq I] {S T : Finset I} {x y e : I}
    (hxS : x ∈ S) (hxT : x ∉ T)
    (hyT : y ∈ T) (hyS : y ∉ S)
    (heS : e ∈ S) (heT : e ∉ T) (hex : e ≠ x) :
    symbolicSquaredDistance
        (RatFunc.C (RatFunc.C Complex.I) : TestField)
        (testAssignment x y e) S T =
      RatFunc.C (RatFunc.C (leftScale * rightScale)) *
        normalizedOriginalDelta Complex.I leftRatio rightRatio := by
  let ii : TestField := RatFunc.C (RatFunc.C Complex.I)
  have hleftQ :
      symbolicQ ii (RatFunc.C (RatFunc.C (2 : ℂ))) =
        RatFunc.C (RatFunc.C leftScale) := by
    dsimp [ii]
    rw [symbolicQ_tower_C, symbolicQ_I_two]
    rfl
  have hrightQ :
      symbolicQ (-ii) (RatFunc.C (RatFunc.C (2 : ℂ))) =
        RatFunc.C (RatFunc.C rightScale) := by
    have hneg : -ii = RatFunc.C (RatFunc.C (-Complex.I)) := by
      dsimp [ii]
      simp
    rw [hneg, symbolicQ_tower_C, symbolicQ_negI_two]
    rfl
  have hscaleL :
      (RatFunc.C (RatFunc.C leftScale) : TestField) *
          RatFunc.C (RatFunc.C leftRatio) = 1 := by
    simpa only [map_mul, map_one] using
      congrArg (fun z : ℂ ↦ (RatFunc.C (RatFunc.C z) : TestField))
        leftScale_mul_leftRatio
  have hscaleR :
      (RatFunc.C (RatFunc.C rightScale) : TestField) *
          RatFunc.C (RatFunc.C rightRatio) = 1 := by
    simpa only [map_mul, map_one] using
      congrArg (fun z : ℂ ↦ (RatFunc.C (RatFunc.C z) : TestField))
        rightScale_mul_rightRatio
  have hfirst :
      symbolicQ ii RatFunc.X *
            (RatFunc.C (RatFunc.C leftScale) : TestField) -
          symbolicQ ii (RatFunc.C (RatFunc.X : RatFunc ℂ)) =
        RatFunc.C (RatFunc.C leftScale) *
          (symbolicQ ii RatFunc.X -
            RatFunc.C
              (RatFunc.C leftRatio *
                symbolicQ (RatFunc.C Complex.I) RatFunc.X)) := by
    have hinner :
        symbolicQ ii (RatFunc.C (RatFunc.X : RatFunc ℂ)) =
          RatFunc.C (symbolicQ (RatFunc.C Complex.I) RatFunc.X) := by
      dsimp [ii]
      symm
      exact map_symbolicQ (algebraMap (RatFunc ℂ) TestField) _ _
    rw [hinner, map_mul]
    calc
      _ = RatFunc.C (RatFunc.C leftScale) * symbolicQ ii RatFunc.X -
          (RatFunc.C (RatFunc.C leftScale) *
            RatFunc.C (RatFunc.C leftRatio)) *
              RatFunc.C (symbolicQ (RatFunc.C Complex.I) RatFunc.X) := by
            rw [hscaleL]
            ring
      _ = _ := by ring
  have hsecond :
      symbolicQ (-ii) RatFunc.X *
            (RatFunc.C (RatFunc.C rightScale) : TestField) -
          symbolicQ (-ii) (RatFunc.C (RatFunc.X : RatFunc ℂ)) =
        RatFunc.C (RatFunc.C rightScale) *
          (symbolicQ (RatFunc.C (RatFunc.C (-Complex.I))) RatFunc.X -
            RatFunc.C
              (RatFunc.C rightRatio *
                symbolicQ (RatFunc.C (-Complex.I)) RatFunc.X)) := by
    have hnegOuter : -ii =
        RatFunc.C (RatFunc.C (-Complex.I)) := by
      dsimp [ii]
      simp
    have hnegInner : -(RatFunc.C Complex.I : RatFunc ℂ) =
        RatFunc.C (-Complex.I) := by simp
    rw [hnegOuter]
    have hinner :
        symbolicQ (RatFunc.C (RatFunc.C (-Complex.I)))
            (RatFunc.C (RatFunc.X : RatFunc ℂ)) =
          RatFunc.C (symbolicQ (RatFunc.C (-Complex.I)) RatFunc.X) := by
      symm
      exact map_symbolicQ (algebraMap (RatFunc ℂ) TestField) _ _
    rw [hinner, map_mul]
    calc
      _ = RatFunc.C (RatFunc.C rightScale) *
            symbolicQ (RatFunc.C (RatFunc.C (-Complex.I))) RatFunc.X -
          (RatFunc.C (RatFunc.C rightScale) *
            RatFunc.C (RatFunc.C rightRatio)) *
              RatFunc.C (symbolicQ (RatFunc.C (-Complex.I)) RatFunc.X) := by
            rw [hscaleR]
            ring
      _ = _ := by ring
  dsimp [symbolicSquaredDistance]
  rw [symbolicZ_test_left ii S x y e hxS hyS heS hex,
    symbolicZ_test_right ii T x y e hxT hyT heT,
    symbolicZ_test_left (-ii) S x y e hxS hyS heS hex,
    symbolicZ_test_right (-ii) T x y e hxT hyT heT,
    hleftQ, hrightQ, hfirst, hsecond]
  dsimp [normalizedOriginalDelta, ii]
  simp only [map_mul]
  ring

theorem symbolicSquaredDistance_test_not_isSquare
    {I : Type*} [DecidableEq I] {S T : Finset I} {x y e : I}
    (hxS : x ∈ S) (hxT : x ∉ T)
    (hyT : y ∈ T) (hyS : y ∉ S)
    (heS : e ∈ S) (heT : e ∉ T) (hex : e ≠ x) :
    ¬ IsSquare
      (symbolicSquaredDistance
        (RatFunc.C (RatFunc.C Complex.I) : TestField)
        (testAssignment x y e) S T) := by
  rw [symbolicSquaredDistance_test_factorization hxS hxT hyT hyS
    heS heT hex]
  apply @NonedgeNonsquare.not_isSquare_mul_of_isSquare TestField _
    (normalizedOriginalDelta Complex.I leftRatio rightRatio)
    (RatFunc.C (RatFunc.C (leftScale * rightScale)))
  · exact normalizedOriginalDelta_not_isSquare Complex.I leftRatio rightRatio
      Complex.I_sq leftRatio_ne_zero leftRatio_ne_one
  · exact scales_mul_isSquare.map (algebraMap ℂ TestField)
  · simpa using RatFunc.C_injective.ne
      (RatFunc.C_injective.ne scales_mul_ne_zero)

/-- Every equal-cardinality genuine nonedge has an original-parameter
distance numerator which is not associated to a polynomial square.  The
stronger `Associated` formulation also excludes a nonsquare rational unit as
the only obstruction, exactly as required by odd-factor extraction. -/
theorem squaredDistanceNumerator_not_associated_square
    {I : Type*} [DecidableEq I] {S T : Finset I}
    (hcard : S.card = T.card) (hne : S ≠ T)
    (hnadj : (S \ T).card ≠ 1) :
    ∀ H : MvPolynomial I ℚ,
      ¬ Associated (squaredDistanceNumerator S T) (H ^ 2) := by
  intro H hassoc
  have hlarge : 2 ≤ (S \ T).card :=
    two_le_card_sdiff_of_equal_card_nonedge hcard hne hnadj
  have hlarge' : 2 ≤ (T \ S).card := by
    rw [← Finset.card_sdiff_comm hcard]
    exact hlarge
  obtain ⟨x, hx⟩ :=
    Finset.card_pos.mp (lt_of_lt_of_le (by omega) hlarge)
  obtain ⟨y, hy⟩ :=
    Finset.card_pos.mp (lt_of_lt_of_le (by omega) hlarge')
  obtain ⟨e, he⟩ := leftRemnant_nonempty hx hlarge
  have hxS : x ∈ S := (Finset.mem_sdiff.mp hx).1
  have hxT : x ∉ T := (Finset.mem_sdiff.mp hx).2
  have hyT : y ∈ T := (Finset.mem_sdiff.mp hy).1
  have hyS : y ∉ S := (Finset.mem_sdiff.mp hy).2
  have heDiff : e ∈ S \ T := (Finset.mem_erase.mp he).2
  have heS : e ∈ S := (Finset.mem_sdiff.mp heDiff).1
  have heT : e ∉ T := (Finset.mem_sdiff.mp heDiff).2
  have hex : e ≠ x := (Finset.mem_erase.mp he).1
  let ii : TestField := RatFunc.C (RatFunc.C Complex.I)
  let t : I → TestField := testAssignment x y e
  have hii : ii ^ 2 = -1 := by
    dsimp [ii]
    simpa only [map_pow, map_neg, map_one] using
      congrArg (fun z : ℂ ↦ (RatFunc.C (RatFunc.C z) : TestField))
        Complex.I_sq
  have htgood : ∀ j, (1 - t j ^ 2 ≠ 0) ∧ (1 + t j ^ 2 ≠ 0) := by
    simpa [t] using testAssignment_good x y e
  have hsymbolic : ¬ IsSquare (symbolicSquaredDistance ii t S T) := by
    simpa [ii, t] using
      symbolicSquaredDistance_test_not_isSquare hxS hxT hyT hyS
        heS heT hex
  have hquotient :
      MvPolynomial.eval₂ (Rat.castHom TestField) t
            (squaredDistanceNumerator S T) /
          MvPolynomial.eval₂ (Rat.castHom TestField) t
            (squaredDistanceDenominator S T) =
        symbolicSquaredDistance ii t S T :=
    eval₂_squaredDistance_quotient_eq_symbolic ii hii t S T
      (fun j _ ↦ (htgood j).1) (fun j _ ↦ (htgood j).1)
      (fun j _ ↦ (htgood j).2) (fun j _ ↦ (htgood j).2)
  obtain ⟨u, hu⟩ := hassoc.symm
  obtain ⟨c, _hcunit, huc⟩ :=
    MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  have hform : squaredDistanceNumerator S T =
      MvPolynomial.C c * H ^ 2 := by
    rw [huc] at hu
    simpa [mul_comm] using hu.symm
  have hcSquareComplex : IsSquare (algebraMap ℚ ℂ c) :=
    ratCast_complex_isSquare c
  have hcSquareTest :
      IsSquare ((c : ℚ) : TestField) := by
    have hmapped := hcSquareComplex.map (algebraMap ℂ TestField)
    simpa using hmapped
  have hnumSquare :
      IsSquare (MvPolynomial.eval₂ (Rat.castHom TestField) t
        (squaredDistanceNumerator S T)) := by
    rw [hform, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C,
      MvPolynomial.eval₂_pow]
    have hH : IsSquare
        (MvPolynomial.eval₂ (Rat.castHom TestField) t H ^ 2) :=
      ⟨MvPolynomial.eval₂ (Rat.castHom TestField) t H, by simp [pow_two]⟩
    exact hcSquareTest.mul hH
  have hdenSquare :
      IsSquare (MvPolynomial.eval₂ (Rat.castHom TestField) t
        (squaredDistanceDenominator S T)) := by
    refine ⟨MvPolynomial.eval₂ (Rat.castHom TestField) t
      (zDenominator S * zDenominator T), ?_⟩
    simp [squaredDistanceDenominator, pow_two]
  apply hsymbolic
  rw [← hquotient]
  rcases hnumSquare with ⟨a, ha⟩
  rcases hdenSquare with ⟨b, hb⟩
  refine ⟨a / b, ?_⟩
  rw [ha, hb]
  exact (div_mul_div_comm a b a b).symm

theorem squaredDistanceNumerator_ne_zero
    {I : Type*} [DecidableEq I] {S T : Finset I}
    (hcard : S.card = T.card) (hne : S ≠ T)
    (hnadj : (S \ T).card ≠ 1) :
    squaredDistanceNumerator S T ≠ 0 := by
  intro hzero
  have hbad := squaredDistanceNumerator_not_associated_square
    hcard hne hnadj (0 : MvPolynomial I ℚ)
  apply hbad
  rw [hzero]
  simp

/-- Johnson-graph form used by the finite simultaneous-specialization layer. -/
theorem johnsonNonedge_numerator_not_associated_square
    {r : ℕ} {S T : Erdos130.Johnson.Vertex r}
    (hne : S ≠ T) (hnadj : ¬ Erdos130.Johnson.Adjacent S T) :
    ∀ H : MvPolynomial (Fin (2 * r)) ℚ,
      ¬ Associated (squaredDistanceNumerator S.1 T.1) (H ^ 2) := by
  have hcard : S.1.card = T.1.card := S.2.trans T.2.symm
  apply squaredDistanceNumerator_not_associated_square hcard
    (fun h ↦ hne (Subtype.ext h))
  intro hleft
  apply hnadj
  refine ⟨hleft, ?_⟩
  rw [← Finset.card_sdiff_comm hcard]
  exact hleft

theorem johnsonNonedge_numerator_ne_zero
    {r : ℕ} {S T : Erdos130.Johnson.Vertex r}
    (hne : S ≠ T) (hnadj : ¬ Erdos130.Johnson.Adjacent S T) :
    squaredDistanceNumerator S.1 T.1 ≠ 0 := by
  have hcard : S.1.card = T.1.card := S.2.trans T.2.symm
  apply squaredDistanceNumerator_ne_zero hcard
    (fun h ↦ hne (Subtype.ext h))
  intro hleft
  apply hnadj
  refine ⟨hleft, ?_⟩
  rw [← Finset.card_sdiff_comm hcard]
  exact hleft

end

end Erdos130.GlobalNumerator
