import Erdos130.GoodParameterBox
import Erdos130.SpecializationDense
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Polynomial numerators for the finite geometric open conditions

This file gives a denominator-cleared polynomial model of the product points.
It is the bridge between the geometric nonidentity theorems and rational
Zariski-open avoidance.
-/

namespace Erdos130.OpenConditionPolynomials

open scoped BigOperators
open MvPolynomial

noncomputable section

/-- A pair with complex multiplication, over an arbitrary commutative ring. -/
@[ext]
structure CPair (R : Type*) where
  re : R
  im : R

namespace CPair

variable {R S : Type*}

instance [Zero R] : Zero (CPair R) := ⟨⟨Zero.zero, Zero.zero⟩⟩
instance [Zero R] [One R] : One (CPair R) := ⟨⟨One.one, Zero.zero⟩⟩
instance [Add R] : Add (CPair R) := ⟨fun z w => ⟨z.re + w.re, z.im + w.im⟩⟩
instance [Neg R] : Neg (CPair R) := ⟨fun z => ⟨-z.re, -z.im⟩⟩
instance [Sub R] : Sub (CPair R) :=
  ⟨fun z w => ⟨Sub.sub z.re w.re, Sub.sub z.im w.im⟩⟩
instance [Mul R] [Sub R] [Add R] : Mul (CPair R) :=
  ⟨fun z w => ⟨z.re * w.re - z.im * w.im,
    z.re * w.im + z.im * w.re⟩⟩

@[simp] theorem zero_re [Zero R] : (0 : CPair R).re = 0 := rfl
@[simp] theorem zero_im [Zero R] : (0 : CPair R).im = 0 := rfl
@[simp] theorem one_re [Zero R] [One R] : (1 : CPair R).re = 1 := rfl
@[simp] theorem one_im [Zero R] [One R] : (1 : CPair R).im = 0 := rfl
@[simp] theorem add_re [Add R] (z w : CPair R) : (z + w).re = z.re + w.re := rfl
@[simp] theorem add_im [Add R] (z w : CPair R) : (z + w).im = z.im + w.im := rfl
@[simp] theorem mul_re [Mul R] [Sub R] [Add R] (z w : CPair R) :
    (z * w).re = z.re * w.re - z.im * w.im := rfl
@[simp] theorem mul_im [Mul R] [Sub R] [Add R] (z w : CPair R) :
    (z * w).im = z.re * w.im + z.im * w.re := rfl

instance [CommRing R] : CommMonoid (CPair R) where
  mul := fun z w => z * w
  mul_assoc := by intros; ext <;> simp <;> ring
  one := 1
  one_mul := by intro; ext <;> simp
  mul_one := by intro; ext <;> simp
  mul_comm := by intros; ext <;> simp <;> ring
  npow := npowRec
  npow_zero := by intro; rfl
  npow_succ := by intros; rfl

/-- Apply a ring homomorphism to both coordinates. -/
def map [CommRing R] [CommRing S] (f : R →+* S) : CPair R →* CPair S where
  toFun z := ⟨f z.re, f z.im⟩
  map_one' := by ext <;> simp
  map_mul' z w := by ext <;> simp

@[simp] theorem map_re [CommRing R] [CommRing S]
    (f : R →+* S) (z : CPair R) : (map f z).re = f z.re := rfl

@[simp] theorem map_im [CommRing R] [CommRing S]
    (f : R →+* S) (z : CPair R) : (map f z).im = f z.im := rfl

/-- Interpret a real pair as an actual complex number. -/
def toComplex : CPair ℝ →* ℂ where
  toFun z := ⟨z.re, z.im⟩
  map_one' := by apply Complex.ext <;> simp
  map_mul' z w := by apply Complex.ext <;> simp <;> ring

@[simp] theorem toComplex_re (z : CPair ℝ) : (toComplex z).re = z.re := rfl
@[simp] theorem toComplex_im (z : CPair ℝ) : (toComplex z).im = z.im := rfl

end CPair

variable {I K : Type*} [DecidableEq I]

abbrev Poly (I : Type*) := MvPolynomial I ℚ
abbrev CPoly (I : Type*) := CPair (Poly I)

def aField {K : Type*} [Field K] (t : K) : K :=
  2 * t / (1 - t ^ 2)

theorem aField_rat_cast (t : ℚ) :
    aField (t : ℝ) = (ProductModel.a t : ℝ) := by
  norm_num [aField, ProductModel.a]

/-- The real rational map `2t/(1-t²)` is surjective; the chosen inverse lies
away from both poles. -/
theorem aField_surjective_real (u : ℝ) :
    ∃ t : ℝ, aField t = u ∧ 1 - t ^ 2 ≠ 0 := by
  let s : ℝ := Real.sqrt (1 + u ^ 2)
  have hsquare : s ^ 2 = 1 + u ^ 2 := by
    dsimp [s]
    exact Real.sq_sqrt (by positivity)
  have hspos : 0 < s := by
    dsimp [s]
    exact Real.sqrt_pos.2 (by positivity)
  have hsp : 1 + s ≠ 0 := by positivity
  let t : ℝ := u / (1 + s)
  have hden : 1 - t ^ 2 = 2 / (1 + s) := by
    dsimp [t]
    field_simp [hsp]
    nlinarith
  have hden0 : 1 - t ^ 2 ≠ 0 := by
    rw [hden]
    positivity
  refine ⟨t, ?_, hden0⟩
  rw [aField, hden]
  dsimp [t]
  field_simp [hsp]

theorem exists_aField_preimage {J : Type*} (u : J → ℝ) :
    ∃ t : J → ℝ, (∀ i, aField (t i) = u i) ∧
      ∀ i, 1 - (t i) ^ 2 ≠ 0 := by
  classical
  choose t ht hden using fun i => aField_surjective_real (u i)
  exact ⟨t, ht, hden⟩

/-- The cleared numerator `(1-t²)+2ti` of `1+i a(t)`. -/
def factorNumerator (i : I) : CPoly I :=
  ⟨1 - X i ^ 2, 2 * X i⟩

def factorDenominator (i : I) : Poly I := 1 - X i ^ 2

def pointNumerator (S : Finset I) : CPoly I :=
  ∏ i ∈ S, factorNumerator i

def pointDenominator (S : Finset I) : Poly I :=
  ∏ i ∈ S, factorDenominator i

def evalHom [CommRing K] [Algebra ℚ K] (t : I → K) : Poly I →+* K :=
  MvPolynomial.eval₂Hom (algebraMap ℚ K) t

def evalPair [CommRing K] [Algebra ℚ K] (t : I → K) (z : CPoly I) : CPair K :=
  CPair.map (evalHom t) z

theorem evalHom_rat_cast (t : I → ℚ) (P : Poly I) :
    evalHom (fun i => (t i : ℝ)) P = ((MvPolynomial.eval t P : ℚ) : ℝ) := by
  rw [MvPolynomial.eval_eq]
  change MvPolynomial.eval₂Hom (algebraMap ℚ ℝ)
      (fun i => (t i : ℝ)) P =
    algebraMap ℚ ℝ (MvPolynomial.eval₂Hom (RingHom.id ℚ) t P)
  symm
  exact MvPolynomial.map_eval₂Hom (RingHom.id ℚ) t (algebraMap ℚ ℝ) P

@[simp] theorem evalHom_X [CommRing K] [Algebra ℚ K] (t : I → K) (i : I) :
    evalHom t (X i) = t i := by simp [evalHom]

@[simp] theorem evalPair_factorNumerator [CommRing K] [Algebra ℚ K]
    (t : I → K) (i : I) :
    evalPair t (factorNumerator i) = ⟨1 - (t i) ^ 2, 2 * t i⟩ := by
  ext <;> simp [evalPair, factorNumerator, evalHom]

@[simp] theorem evalHom_factorDenominator [CommRing K] [Algebra ℚ K]
    (t : I → K) (i : I) :
    evalHom t (factorDenominator i) = 1 - (t i) ^ 2 := by
  simp [factorDenominator, evalHom]

theorem evalPair_pointNumerator [CommRing K] [Algebra ℚ K]
    (t : I → K) (S : Finset I) :
    evalPair t (pointNumerator S) =
      ∏ i ∈ S, (⟨1 - (t i) ^ 2, 2 * t i⟩ : CPair K) := by
  rw [evalPair, pointNumerator, map_prod]
  apply Finset.prod_congr rfl
  intro i hi
  exact evalPair_factorNumerator t i

theorem evalHom_pointDenominator [CommRing K] [Algebra ℚ K]
    (t : I → K) (S : Finset I) :
    evalHom t (pointDenominator S) = ∏ i ∈ S, (1 - (t i) ^ 2) := by
  rw [pointDenominator, map_prod]
  apply Finset.prod_congr rfl
  intro i hi
  exact evalHom_factorDenominator t i

/-- The uncleared pair product corresponding to `∏(1+i u_j)`. -/
def pairMonomial {J : Type*} [DecidableEq J] (u : J → ℝ)
    (S : Finset J) : CPair ℝ :=
  ∏ j ∈ S, (⟨1, u j⟩ : CPair ℝ)

theorem pairMonomial_toComplex {J : Type*} [DecidableEq J]
    (u : J → ℝ) (S : Finset J) :
    CPair.toComplex (pairMonomial u S) =
      ForcedDegeneracies.monomial u S := by
  rw [pairMonomial, ForcedDegeneracies.monomial, map_prod]
  apply Finset.prod_congr rfl
  intro j hj
  apply Complex.ext <;> simp [CPair.toComplex]

theorem pairMonomial_eq_monomialPoint {J : Type*} [DecidableEq J]
    (u : J → ℝ) (S : Finset J) :
    (pairMonomial u S).re =
        (ForcedDegeneracies.monomialPoint u S).1 ∧
      (pairMonomial u S).im =
        (ForcedDegeneracies.monomialPoint u S).2 := by
  have h := pairMonomial_toComplex u S
  exact ⟨congrArg Complex.re h, congrArg Complex.im h⟩

theorem evalPair_factor_eq_den_mul_pair (t : I → ℝ) (i : I)
    (hden : 1 - (t i) ^ 2 ≠ 0) :
    (⟨1 - (t i) ^ 2, 2 * t i⟩ : CPair ℝ) =
      ⟨1 - (t i) ^ 2, 0⟩ *
        ⟨1, aField (t i)⟩ := by
  apply CPair.ext <;> simp [aField]
  field_simp [hden]

theorem prod_den_pairs (t : I → ℝ) (S : Finset I) :
    (∏ i ∈ S, (⟨1 - (t i) ^ 2, 0⟩ : CPair ℝ)) =
      ⟨∏ i ∈ S, (1 - (t i) ^ 2), 0⟩ := by
  classical
  induction S using Finset.induction_on with
  | empty => apply CPair.ext <;> simp
  | @insert i S hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi, ih]
      apply CPair.ext <;> simp

/-- Exact denominator-clearing identity for one symbolic product point. -/
theorem evalPair_pointNumerator_eq_den_mul_pairMonomial
    (t : I → ℝ) (S : Finset I)
    (hpoles : ∀ i ∈ S, 1 - (t i) ^ 2 ≠ 0) :
    evalPair t (pointNumerator S) =
      ⟨evalHom t (pointDenominator S), 0⟩ *
        pairMonomial (fun i => aField (t i)) S := by
  rw [evalPair_pointNumerator, evalHom_pointDenominator]
  calc
    (∏ i ∈ S, (⟨1 - (t i) ^ 2, 2 * t i⟩ : CPair ℝ)) =
        ∏ i ∈ S, ((⟨1 - (t i) ^ 2, 0⟩ : CPair ℝ) *
          ⟨1, aField (t i)⟩) := by
            apply Finset.prod_congr rfl
            intro i hi
            exact evalPair_factor_eq_den_mul_pair t i (hpoles i hi)
    _ = (∏ i ∈ S, (⟨1 - (t i) ^ 2, 0⟩ : CPair ℝ)) *
          ∏ i ∈ S, (⟨1, aField (t i)⟩ : CPair ℝ) := by
            rw [Finset.prod_mul_distrib]
    _ = _ := by rw [prod_den_pairs]; rfl

/-- Coordinate form of the same identity, ready to be substituted into line
and circle determinants. -/
theorem eval_pointNumerator_coordinates
    (t : I → ℝ) (S : Finset I)
    (hpoles : ∀ i ∈ S, 1 - (t i) ^ 2 ≠ 0) :
    (evalPair t (pointNumerator S)).re =
        evalHom t (pointDenominator S) *
          (ForcedDegeneracies.monomialPoint
            (fun i => aField (t i)) S).1 ∧
      (evalPair t (pointNumerator S)).im =
        evalHom t (pointDenominator S) *
          (ForcedDegeneracies.monomialPoint
            (fun i => aField (t i)) S).2 := by
  rw [evalPair_pointNumerator_eq_den_mul_pairMonomial t S hpoles]
  rcases pairMonomial_eq_monomialPoint
    (fun i => aField (t i)) S with ⟨hre, him⟩
  constructor <;> simp [hre, him]

def xNumerator (S : Finset I) : Poly I := (pointNumerator S).re
def yNumerator (S : Finset I) : Poly I := (pointNumerator S).im

@[simp] theorem evalHom_xNumerator [CommRing K] [Algebra ℚ K]
    (t : I → K) (S : Finset I) :
    evalHom t (xNumerator S) = (evalPair t (pointNumerator S)).re := rfl

@[simp] theorem evalHom_yNumerator [CommRing K] [Algebra ℚ K]
    (t : I → K) (S : Finset I) :
    evalHom t (yNumerator S) = (evalPair t (pointNumerator S)).im := rfl

/-- Denominator-cleared numerator of the collinearity determinant. -/
def collinearNumerator (S T U : Finset I) : Poly I :=
  (xNumerator T * pointDenominator S -
      xNumerator S * pointDenominator T) *
    (yNumerator U * pointDenominator S -
      yNumerator S * pointDenominator U) -
  (yNumerator T * pointDenominator S -
      yNumerator S * pointDenominator T) *
    (xNumerator U * pointDenominator S -
      xNumerator S * pointDenominator U)

theorem eval_collinearNumerator
    (t : I → ℝ) (S T U : Finset I)
    (hpoles : ∀ i ∈ S ∪ T ∪ U, 1 - (t i) ^ 2 ≠ 0) :
    evalHom t (collinearNumerator S T U) =
      evalHom t (pointDenominator S) ^ 2 *
        evalHom t (pointDenominator T) *
        evalHom t (pointDenominator U) *
        CollinearDet
          (ForcedDegeneracies.monomialPoint (fun i => aField (t i)) S)
          (ForcedDegeneracies.monomialPoint (fun i => aField (t i)) T)
          (ForcedDegeneracies.monomialPoint (fun i => aField (t i)) U) := by
  have hS := eval_pointNumerator_coordinates t S (fun i hi =>
    hpoles i (by simp [hi]))
  have hT := eval_pointNumerator_coordinates t T (fun i hi =>
    hpoles i (by simp [hi]))
  have hU := eval_pointNumerator_coordinates t U (fun i hi =>
    hpoles i (by simp [hi]))
  simp only [collinearNumerator, map_sub, map_mul,
    evalHom_xNumerator, evalHom_yNumerator]
  rw [hS.1, hS.2, hT.1, hT.2, hU.1, hU.2]
  simp only [CollinearDet, xCoord, yCoord]
  ring

/-- A single polynomial whose nonvanishing certifies that two product points
do not collide. -/
def collisionNumerator (S T : Finset I) : Poly I :=
  (xNumerator S * pointDenominator T -
      xNumerator T * pointDenominator S) ^ 2 +
    (yNumerator S * pointDenominator T -
      yNumerator T * pointDenominator S) ^ 2

theorem eval_collisionNumerator
    (t : I → ℝ) (S T : Finset I)
    (hpoles : ∀ i ∈ S ∪ T, 1 - (t i) ^ 2 ≠ 0) :
    evalHom t (collisionNumerator S T) =
      (evalHom t (pointDenominator S) *
        evalHom t (pointDenominator T)) ^ 2 *
        sqDist
          (ForcedDegeneracies.monomialPoint (fun i => aField (t i)) S)
          (ForcedDegeneracies.monomialPoint (fun i => aField (t i)) T) := by
  have hS := eval_pointNumerator_coordinates t S (fun i hi =>
    hpoles i (by simp [hi]))
  have hT := eval_pointNumerator_coordinates t T (fun i hi =>
    hpoles i (by simp [hi]))
  simp only [collisionNumerator, map_add, map_sub, map_mul, map_pow,
    evalHom_xNumerator, evalHom_yNumerator]
  rw [hS.1, hS.2, hT.1, hT.2]
  simp only [sqDist]
  ring

/-- Denominator-cleared numerator of the translated four-point circle
determinant.  The six displayed terms are the expansion of
`ax*(by*c2-b2*cy)-ay*(bx*c2-b2*cx)+a2*(bx*cy-by*cx)` with the common
denominator `dP^4*dQ^2*dR^2*dS^2`. -/
def concyclicNumerator (P Q R S : Finset I) : Poly I :=
  let dP := pointDenominator P
  let dQ := pointDenominator Q
  let dR := pointDenominator R
  let dS := pointDenominator S
  let ax := xNumerator Q * dP - xNumerator P * dQ
  let ay := yNumerator Q * dP - yNumerator P * dQ
  let bx := xNumerator R * dP - xNumerator P * dR
  let by' := yNumerator R * dP - yNumerator P * dR
  let cx := xNumerator S * dP - xNumerator P * dS
  let cy := yNumerator S * dP - yNumerator P * dS
  let a2 := ax ^ 2 + ay ^ 2
  let b2 := bx ^ 2 + by' ^ 2
  let c2 := cx ^ 2 + cy ^ 2
  dQ * dR * ax * by' * c2 -
    dQ * dS * ax * b2 * cy -
    dQ * dR * ay * bx * c2 +
    dQ * dS * ay * b2 * cx +
    dR * dS * a2 * bx * cy -
    dR * dS * a2 * by' * cx

theorem eval_concyclicNumerator
    (t : I → ℝ) (P Q R S : Finset I)
    (hpoles : ∀ i ∈ P ∪ Q ∪ R ∪ S, 1 - (t i) ^ 2 ≠ 0) :
    evalHom t (concyclicNumerator P Q R S) =
      evalHom t (pointDenominator P) ^ 4 *
        evalHom t (pointDenominator Q) ^ 2 *
        evalHom t (pointDenominator R) ^ 2 *
        evalHom t (pointDenominator S) ^ 2 *
        ConcyclicDet
          (ForcedDegeneracies.monomialPoint (fun i => aField (t i)) P)
          (ForcedDegeneracies.monomialPoint (fun i => aField (t i)) Q)
          (ForcedDegeneracies.monomialPoint (fun i => aField (t i)) R)
          (ForcedDegeneracies.monomialPoint (fun i => aField (t i)) S) := by
  have hP := eval_pointNumerator_coordinates t P (fun i hi =>
    hpoles i (by simp [hi]))
  have hQ := eval_pointNumerator_coordinates t Q (fun i hi =>
    hpoles i (by simp [hi]))
  have hR := eval_pointNumerator_coordinates t R (fun i hi =>
    hpoles i (by simp [hi]))
  have hS := eval_pointNumerator_coordinates t S (fun i hi =>
    hpoles i (by simp [hi]))
  simp only [concyclicNumerator, map_add, map_sub, map_mul, map_pow,
    evalHom_xNumerator, evalHom_yNumerator]
  rw [hP.1, hP.2, hQ.1, hQ.2, hR.1, hR.2, hS.1, hS.2]
  simp only [ConcyclicDet, xCoord, yCoord]
  ring

theorem eval_pointDenominator_ne_zero
    (t : I → ℝ) (S : Finset I) (hpoles : ∀ i ∈ S, 1 - (t i) ^ 2 ≠ 0) :
    evalHom t (pointDenominator S) ≠ 0 := by
  rw [evalHom_pointDenominator]
  exact Finset.prod_ne_zero_iff.mpr hpoles

theorem sqDist_ne_zero_of_ne {p q : Point} (hpq : p ≠ q) : sqDist p q ≠ 0 := by
  intro hzero
  have hx : p.1 = q.1 := by
    have hxnonneg : 0 ≤ (p.1 - q.1) ^ 2 := sq_nonneg _
    have hynonneg : 0 ≤ (p.2 - q.2) ^ 2 := sq_nonneg _
    have : (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 = 0 := by
      simpa [sqDist] using hzero
    have : (p.1 - q.1) ^ 2 = 0 := by nlinarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp this)
  have hy : p.2 = q.2 := by
    have hxnonneg : 0 ≤ (p.1 - q.1) ^ 2 := sq_nonneg _
    have hynonneg : 0 ≤ (p.2 - q.2) ^ 2 := sq_nonneg _
    have : (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 = 0 := by
      simpa [sqDist] using hzero
    have : (p.2 - q.2) ^ 2 = 0 := by nlinarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp this)
  exact hpq (Prod.ext hx hy)

/-- A collision numerator is genuinely nonzero whenever the two formal
monomials are not identically equal. -/
theorem collisionNumerator_ne_zero_of_exists (S T : Finset I)
    (h : ∃ u : I → ℝ,
      ForcedDegeneracies.monomialPoint u S ≠
        ForcedDegeneracies.monomialPoint u T) :
    collisionNumerator S T ≠ 0 := by
  obtain ⟨u, hne⟩ := h
  obtain ⟨t, ht, hpoles⟩ := exists_aField_preimage u
  intro hzero
  have heval : evalHom t (collisionNumerator S T) = 0 := by rw [hzero]; simp
  rw [eval_collisionNumerator t S T (fun i _hi => hpoles i)] at heval
  have hfun : (fun i => aField (t i)) = u := funext ht
  rw [hfun] at heval
  have hdenS := eval_pointDenominator_ne_zero t S (fun i _hi => hpoles i)
  have hdenT := eval_pointDenominator_ne_zero t T (fun i _hi => hpoles i)
  exact (mul_ne_zero (pow_ne_zero _ (mul_ne_zero hdenS hdenT))
    (sqDist_ne_zero_of_ne hne)) heval

theorem collinearNumerator_ne_zero_of_exists (S T U : Finset I)
    (h : ∃ u : I → ℝ,
      CollinearDet (ForcedDegeneracies.monomialPoint u S)
        (ForcedDegeneracies.monomialPoint u T)
        (ForcedDegeneracies.monomialPoint u U) ≠ 0) :
    collinearNumerator S T U ≠ 0 := by
  obtain ⟨u, hne⟩ := h
  obtain ⟨t, ht, hpoles⟩ := exists_aField_preimage u
  intro hzero
  have heval : evalHom t (collinearNumerator S T U) = 0 := by rw [hzero]; simp
  rw [eval_collinearNumerator t S T U (fun i _hi => hpoles i)] at heval
  have hfun : (fun i => aField (t i)) = u := funext ht
  rw [hfun] at heval
  have hdenS := eval_pointDenominator_ne_zero t S (fun i _hi => hpoles i)
  have hdenT := eval_pointDenominator_ne_zero t T (fun i _hi => hpoles i)
  have hdenU := eval_pointDenominator_ne_zero t U (fun i _hi => hpoles i)
  exact (mul_ne_zero
    (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hdenS) hdenT) hdenU) hne) heval

theorem concyclicNumerator_ne_zero_of_exists (P Q R S : Finset I)
    (h : ∃ u : I → ℝ,
      ConcyclicDet (ForcedDegeneracies.monomialPoint u P)
        (ForcedDegeneracies.monomialPoint u Q)
        (ForcedDegeneracies.monomialPoint u R)
        (ForcedDegeneracies.monomialPoint u S) ≠ 0) :
    concyclicNumerator P Q R S ≠ 0 := by
  obtain ⟨u, hne⟩ := h
  obtain ⟨t, ht, hpoles⟩ := exists_aField_preimage u
  intro hzero
  have heval : evalHom t (concyclicNumerator P Q R S) = 0 := by rw [hzero]; simp
  rw [eval_concyclicNumerator t P Q R S (fun i _hi => hpoles i)] at heval
  have hfun : (fun i => aField (t i)) = u := funext ht
  rw [hfun] at heval
  have hdenP := eval_pointDenominator_ne_zero t P (fun i _hi => hpoles i)
  have hdenQ := eval_pointDenominator_ne_zero t Q (fun i _hi => hpoles i)
  have hdenR := eval_pointDenominator_ne_zero t R (fun i _hi => hpoles i)
  have hdenS := eval_pointDenominator_ne_zero t S (fun i _hi => hpoles i)
  exact (mul_ne_zero
    (mul_ne_zero
      (mul_ne_zero
        (mul_ne_zero (pow_ne_zero _ hdenP) (pow_ne_zero _ hdenQ))
        (pow_ne_zero _ hdenR))
      (pow_ne_zero _ hdenS)) hne) heval

section JohnsonConditions

open Erdos130.FiniteRealization

theorem collisionNumerator_complements_ne {r : ℕ}
    {S T : Johnson.Vertex r} (hST : S ≠ T) :
    collisionNumerator (complementVertex S).1 (complementVertex T).1 ≠ 0 := by
  apply collisionNumerator_ne_zero_of_exists
  simpa [formalPoint] using exists_formalPoint_ne hST

theorem collinearNumerator_complements_ne {r : ℕ}
    {F : Johnson.Family r} (hF : Johnson.TriangleFree F)
    {S T U : Johnson.Vertex r} (hS : S ∈ F) (hT : T ∈ F) (hU : U ∈ F)
    (hST : S ≠ T) (hSU : S ≠ U) (hTU : T ≠ U) :
    collinearNumerator (complementVertex S).1 (complementVertex T).1
      (complementVertex U).1 ≠ 0 := by
  apply collinearNumerator_ne_zero_of_exists
  simpa [formalPoint] using
    exists_formal_collinearDet_ne hF hS hT hU hST hSU hTU

theorem concyclicNumerator_complements_ne {r : ℕ}
    {F : Johnson.Family r} (hF : Johnson.TriangleFree F)
    {S T U V : Johnson.Vertex r}
    (hS : S ∈ F) (hT : T ∈ F) (hU : U ∈ F) (hV : V ∈ F)
    (hST : S ≠ T) (hSU : S ≠ U) (hSV : S ≠ V)
    (hTU : T ≠ U) (hTV : T ≠ V) (hUV : U ≠ V) :
    concyclicNumerator (complementVertex S).1 (complementVertex T).1
      (complementVertex U).1 (complementVertex V).1 ≠ 0 := by
  apply concyclicNumerator_ne_zero_of_exists
  simpa [formalPoint] using exists_formal_concyclicDet_ne hF
    hS hT hU hV hST hSU hSV hTU hTV hUV

end JohnsonConditions

end

end Erdos130.OpenConditionPolynomials
