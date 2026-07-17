import Erdos130.SpecializationMultivariate
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Slicing multivariate integer factors to one variable

This file isolates one coordinate of a multivariate polynomial and specializes
the remaining coordinates at integers while preserving every coefficient and
resultant needed by the simple-root prime construction.
-/

namespace Erdos130.Specialization

open scoped Polynomial
open MvPolynomial Polynomial

noncomputable section

set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

/-- The variables other than `j`. -/
abbrev Away {σ : Type*} (j : σ) := {k : σ // k ≠ j}

/-- Regard a multivariate polynomial as a univariate polynomial in `X j`,
with all other variables left in the coefficient ring. -/
def sliceAt {σ R : Type*} [CommSemiring R] [DecidableEq σ] (j : σ)
    (P : MvPolynomial σ R) : Polynomial (MvPolynomial (Away j) R) :=
  MvPolynomial.optionEquivLeft R (Away j)
    (MvPolynomial.rename (Equiv.optionSubtypeNe j).symm P)

@[simp]
theorem sliceAt_map {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    [DecidableEq σ]
    (f : R →+* S) (j : σ) (P : MvPolynomial σ R) :
    sliceAt j (MvPolynomial.map f P) =
      Polynomial.map (MvPolynomial.map f) (sliceAt j P) := by
  classical
  ext n m
  simp only [sliceAt, Polynomial.coeff_map,
    MvPolynomial.optionEquivLeft_coeff_coeff]
  rw [← MvPolynomial.map_rename]
  simp only [MvPolynomial.coeff_map]
  exact congrArg f
    (MvPolynomial.optionEquivLeft_coeff_coeff
      (R := R) (σ := Away j)
      (MvPolynomial.rename (Equiv.optionSubtypeNe j).symm P) n m).symm

theorem sliceAt_natDegree {σ R : Type*} [CommSemiring R]
    [DecidableEq σ] (j : σ) (P : MvPolynomial σ R) :
    (sliceAt j P).natDegree = P.degreeOf j := by
  simpa only [sliceAt] using (MvPolynomial.degreeOf_eq_natDegree j P).symm

theorem sliceAt_irreducible {σ R : Type*} [CommSemiring R]
    [DecidableEq σ] (j : σ) {P : MvPolynomial σ R}
    (hP : Irreducible P) : Irreducible (sliceAt j P) := by
  let e := (MvPolynomial.renameEquiv R (Equiv.optionSubtypeNe j).symm).trans
    (MvPolynomial.optionEquivLeft R (Away j))
  have he : e P = sliceAt j P := by
    rfl
  rw [← he]
  exact hP.map e.toMulEquiv

theorem sliceAt_dvd_iff {σ R : Type*} [CommSemiring R]
    [DecidableEq σ] (j : σ) (P Q : MvPolynomial σ R) :
    sliceAt j P ∣ sliceAt j Q ↔ P ∣ Q := by
  let e := (MvPolynomial.renameEquiv R (Equiv.optionSubtypeNe j).symm).trans
    (MvPolynomial.optionEquivLeft R (Away j))
  have heP : e P = sliceAt j P := rfl
  have heQ : e Q = sliceAt j Q := rfl
  constructor
  · rintro ⟨A, hA⟩
    refine ⟨e.symm A, ?_⟩
    apply e.injective
    rw [map_mul, e.apply_symm_apply, heP, heQ]
    exact hA
  · rintro ⟨A, hA⟩
    refine ⟨e A, ?_⟩
    rw [← heP, ← heQ, ← map_mul, hA]

/-- Pull nonvanishing of a resultant back along an injective coefficient
map. -/
theorem resultant_ne_zero_of_map_of_injective
    {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Injective f) {P Q : R[X]}
    (h : (P.map f).resultant (Q.map f) ≠ 0) :
    P.resultant Q ≠ 0 := by
  intro hz
  apply h
  change (P.map f).resultant (Q.map f)
    (P.map f).natDegree (Q.map f).natDegree = 0
  rw [Polynomial.natDegree_map_eq_of_injective hf,
    Polynomial.natDegree_map_eq_of_injective hf,
    Polynomial.resultant_map_map, hz, map_zero]

theorem resultant_map_eq_of_leadingCoeff_ne_zero
    {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) {P Q : R[X]}
    (hP : f P.leadingCoeff ≠ 0) (hQ : f Q.leadingCoeff ≠ 0) :
    (P.map f).resultant (Q.map f) = f (P.resultant Q) := by
  change (P.map f).resultant (Q.map f)
    (P.map f).natDegree (Q.map f).natDegree = f (P.resultant Q)
  rw [Polynomial.natDegree_map_of_leadingCoeff_ne_zero f hP,
    Polynomial.natDegree_map_of_leadingCoeff_ne_zero f hQ,
    Polynomial.resultant_map_map]

/-- Assignment on the original variables obtained by fixing every coordinate
other than `j` at `z` and leaving `j` equal to `x`. -/
def linePoint {σ R : Type*} [DecidableEq σ] (j : σ)
    (z : Away j → R) (x : R) : σ → R :=
  (fun o ↦ Option.elim o x z) ∘ (Equiv.optionSubtypeNe j).symm

theorem eval_linePoint {σ R : Type*} [CommSemiring R]
    [DecidableEq σ] (j : σ) (z : Away j → R) (x : R)
    (P : MvPolynomial σ R) :
    MvPolynomial.eval (linePoint j z x) P =
      Polynomial.eval x
        (Polynomial.map (MvPolynomial.eval z) (sliceAt j P)) := by
  unfold sliceAt
  rw [← MvPolynomial.optionEquivLeft_elim_eval]
  rw [MvPolynomial.eval_rename]
  rfl

/-- A positive-degree irreducible polynomial over a characteristic-zero UFD
has nonzero derivative resultant. -/
theorem resultant_derivative_ne_zero_of_irreducible
    {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] [CharZero R]
    {P : R[X]} (hP : Irreducible P) (hdeg : 0 < P.natDegree) :
    P.resultant P.derivative ≠ 0 := by
  letI : NormalizedGCDMonoid R := Classical.arbitrary (NormalizedGCDMonoid R)
  let K := FractionRing R
  let φ : R →+* K := algebraMap R K
  have hφ : Function.Injective φ := IsFractionRing.injective R K
  have hprim : P.IsPrimitive := hP.isPrimitive hdeg.ne'
  have hPF : Irreducible (P.map φ) :=
    (hprim.irreducible_iff_irreducible_map_fraction_map).mp hP
  have hdegF : 0 < (P.map φ).natDegree := by
    rw [Polynomial.natDegree_map_eq_of_injective hφ]
    exact hdeg
  have hderF : (P.map φ).derivative ≠ 0 := by
    intro hz
    have hzdeg := Polynomial.natDegree_eq_zero_of_derivative_eq_zero hz
    exact hdegF.ne' hzdeg
  have hnotdvd : ¬ (P.map φ) ∣ (P.map φ).derivative := by
    intro hdvd
    have hle := Polynomial.natDegree_le_of_dvd hdvd hderF
    exact (not_le_of_gt (Polynomial.natDegree_derivative_lt hdegF.ne')) hle
  have hcop : IsCoprime (P.map φ) (P.map φ).derivative :=
    hPF.coprime_iff_not_dvd.mpr hnotdvd
  have hresF : (P.map φ).resultant (P.map φ).derivative ≠ 0 :=
    Polynomial.resultant_ne_zero _ _ hcop
  intro hres
  apply hresF
  change (P.map φ).resultant (P.map φ).derivative
    (P.map φ).natDegree (P.map φ).derivative.natDegree = 0
  rw [Polynomial.derivative_map,
    Polynomial.natDegree_map_eq_of_injective hφ,
    Polynomial.natDegree_map_eq_of_injective hφ,
    Polynomial.resultant_map_map, hres, map_zero]

/-- If a positive-degree irreducible polynomial does not divide an obstacle,
their resultant is nonzero. -/
theorem resultant_ne_zero_of_irreducible_not_dvd
    {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R]
    {P B : R[X]} (hP : Irreducible P) (hdeg : 0 < P.natDegree)
    (hnot : ¬ P ∣ B) : P.resultant B ≠ 0 := by
  letI : NormalizedGCDMonoid R := Classical.arbitrary (NormalizedGCDMonoid R)
  have hB0 : B ≠ 0 := by
    intro h
    apply hnot
    rw [h]
    exact dvd_zero P
  let K := FractionRing R
  let φ : R →+* K := algebraMap R K
  have hφ : Function.Injective φ := IsFractionRing.injective R K
  have hprim : P.IsPrimitive := hP.isPrimitive hdeg.ne'
  have hPF : Irreducible (P.map φ) :=
    (hprim.irreducible_iff_irreducible_map_fraction_map).mp hP
  have hnotPrim : ¬ P ∣ B.primPart := by
    intro hd
    exact hnot ((hprim.dvd_primPart_iff_dvd hB0).mp hd)
  have hnotPrimF : ¬ P.map φ ∣ B.primPart.map φ := by
    intro hd
    exact hnotPrim
      ((hprim.dvd_iff_fraction_map_dvd_fraction_map K B.isPrimitive_primPart).mpr hd)
  have hnotF : ¬ P.map φ ∣ B.map φ := by
    intro hd
    rw [B.eq_C_content_mul_primPart, Polynomial.map_mul,
      Polynomial.map_C] at hd
    have hc0 : B.content ≠ 0 := fun hc ↦
      hB0 (Polynomial.content_eq_zero_iff.mp hc)
    have hfc0 : φ B.content ≠ 0 := by simpa using hφ.ne hc0
    rcases hPF.prime.dvd_mul.mp hd with hc | hp
    · apply hPF.not_isUnit
      exact isUnit_of_dvd_unit hc (Polynomial.isUnit_C.mpr
        (isUnit_iff_ne_zero.mpr hfc0))
    · exact hnotPrimF hp
  have hcop : IsCoprime (P.map φ) (B.map φ) :=
    hPF.coprime_iff_not_dvd.mpr hnotF
  have hresF : (P.map φ).resultant (B.map φ) ≠ 0 :=
    Polynomial.resultant_ne_zero _ _ hcop
  intro hres
  apply hresF
  change (P.map φ).resultant (B.map φ)
    (P.map φ).natDegree (B.map φ).natDegree = 0
  rw [Polynomial.natDegree_map_eq_of_injective hφ,
    Polynomial.natDegree_map_eq_of_injective hφ,
    Polynomial.resultant_map_map, hres, map_zero]

/-- An irreducible multivariate polynomial over a field depends on at least
one variable. -/
theorem exists_degreeOf_pos_of_irreducible
    {σ K : Type*} [Fintype σ] [Field K]
    {P : MvPolynomial σ K} (hP : Irreducible P) :
    ∃ j : σ, 0 < P.degreeOf j := by
  classical
  have htot : 0 < P.totalDegree := by
    apply Nat.pos_of_ne_zero
    intro hz
    have hC : P = MvPolynomial.C (P.coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hz
    apply hP.not_isUnit
    have hc : P.coeff 0 ≠ 0 := by
      intro hc
      apply hP.ne_zero
      rw [hC, hc, map_zero]
    rw [hC]
    exact hc.isUnit.map MvPolynomial.C
  have hcard : 0 < P.degrees.card :=
    lt_of_lt_of_le htot (MvPolynomial.totalDegree_le_degrees_card P)
  have hne : P.degrees ≠ 0 := by
    intro h
    simpa [h] using hcard
  obtain ⟨j, hj⟩ := Multiset.exists_mem_of_ne_zero hne
  refine ⟨j, ?_⟩
  rw [MvPolynomial.degreeOf_def]
  exact Multiset.count_pos.mpr hj

/-- An integral univariate slice retaining the generic degree, separability,
and obstacle-coprimality data. -/
theorem exists_good_integer_slice
    {σ : Type*} [Fintype σ] [DecidableEq σ]
    (G B : MvPolynomial σ ℤ)
    (hG : Irreducible (G.map (Int.castRingHom ℚ)))
    (hnot : ¬ G.map (Int.castRingHom ℚ) ∣
      B.map (Int.castRingHom ℚ)) :
    ∃ j : σ, ∃ z : Away j → ℤ, ∃ g b : ℤ[X],
      g = Polynomial.map (MvPolynomial.eval z) (sliceAt j G) ∧
      b = Polynomial.map (MvPolynomial.eval z) (sliceAt j B) ∧
      0 < g.natDegree ∧
      g.derivative.leadingCoeff ≠ 0 ∧
      g.resultant g.derivative ≠ 0 ∧
      b.leadingCoeff ≠ 0 ∧
      g.resultant b ≠ 0 ∧
      (∀ x : ℤ, MvPolynomial.eval (linePoint j z x) G = g.eval x) ∧
      (∀ x : ℤ, MvPolynomial.eval (linePoint j z x) B = b.eval x) := by
  classical
  let c : ℤ →+* ℚ := Int.castRingHom ℚ
  let GQ : MvPolynomial σ ℚ := G.map c
  let BQ : MvPolynomial σ ℚ := B.map c
  obtain ⟨j, hj⟩ := exists_degreeOf_pos_of_irreducible hG
  let φ : MvPolynomial (Away j) ℤ →+* MvPolynomial (Away j) ℚ :=
    MvPolynomial.map c
  have hφ : Function.Injective φ :=
    MvPolynomial.map_injective c Int.cast_injective
  let gZ : (MvPolynomial (Away j) ℤ)[X] := sliceAt j G
  let bZ : (MvPolynomial (Away j) ℤ)[X] := sliceAt j B
  let gQ : (MvPolynomial (Away j) ℚ)[X] := sliceAt j GQ
  let bQ : (MvPolynomial (Away j) ℚ)[X] := sliceAt j BQ
  have hmapG : gQ = gZ.map φ := by
    dsimp [gQ, gZ, GQ, φ, c]
    exact sliceAt_map (Int.castRingHom ℚ) j G
  have hmapB : bQ = bZ.map φ := by
    dsimp [bQ, bZ, BQ, φ, c]
    exact sliceAt_map (Int.castRingHom ℚ) j B
  have hdegQ : 0 < gQ.natDegree := by
    rw [show gQ = sliceAt j GQ by rfl, sliceAt_natDegree]
    exact hj
  have hirrQ : Irreducible gQ := by
    dsimp [gQ, GQ, c]
    exact sliceAt_irreducible j hG
  have hnotQ : ¬ gQ ∣ bQ := by
    intro hd
    apply hnot
    exact (sliceAt_dvd_iff j GQ BQ).mp hd
  have hdegZ : 0 < gZ.natDegree := by
    rw [← Polynomial.natDegree_map_eq_of_injective hφ, ← hmapG]
    exact hdegQ
  have hgZ0 : gZ ≠ 0 := by
    intro hz
    have := hdegZ
    simp [hz] at this
  have hdQ0 : gQ.derivative ≠ 0 := by
    intro hz
    exact hdegQ.ne'
      (Polynomial.natDegree_eq_zero_of_derivative_eq_zero hz)
  have hdZ0 : gZ.derivative ≠ 0 := by
    intro hz
    apply hdQ0
    simp [hmapG, Polynomial.derivative_map, hz]
  have hbQ0 : bQ ≠ 0 := by
    intro hz
    apply hnotQ
    rw [hz]
    exact dvd_zero gQ
  have hbZ0 : bZ ≠ 0 := by
    intro hz
    apply hbQ0
    simp [hmapB, hz]
  have hleadG : gZ.leadingCoeff ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr hgZ0
  have hleadD : gZ.derivative.leadingCoeff ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr hdZ0
  have hleadB : bZ.leadingCoeff ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr hbZ0
  have hresDQ : gQ.resultant gQ.derivative ≠ 0 :=
    resultant_derivative_ne_zero_of_irreducible hirrQ hdegQ
  have hresBQ : gQ.resultant bQ ≠ 0 :=
    resultant_ne_zero_of_irreducible_not_dvd hirrQ hdegQ hnotQ
  have hresD : gZ.resultant gZ.derivative ≠ 0 := by
    apply resultant_ne_zero_of_map_of_injective φ hφ
    rw [← Polynomial.derivative_map, ← hmapG]
    exact hresDQ
  have hresB : gZ.resultant bZ ≠ 0 := by
    apply resultant_ne_zero_of_map_of_injective φ hφ
    rw [← hmapG, ← hmapB]
    exact hresBQ
  let O : MvPolynomial (Away j) ℤ :=
    gZ.leadingCoeff * gZ.derivative.leadingCoeff *
    (gZ.resultant gZ.derivative) * bZ.leadingCoeff *
    (gZ.resultant bZ)
  have hO : O ≠ 0 := by
    dsimp [O]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      hleadG hleadD) hresD) hleadB) hresB
  obtain ⟨z, _hzmem, hzO⟩ := exists_eval_ne_zero_in_infinite_box
    O hO (fun _ ↦ Set.univ) (fun _ ↦ Set.infinite_univ)
  have hzG : MvPolynomial.eval z gZ.leadingCoeff ≠ 0 := by
    intro hz
    apply hzO
    simp [O, hz]
  have hzD : MvPolynomial.eval z gZ.derivative.leadingCoeff ≠ 0 := by
    intro hz
    apply hzO
    simp [O, hz]
  have hzRD : MvPolynomial.eval z (gZ.resultant gZ.derivative) ≠ 0 := by
    intro hz
    apply hzO
    simp [O, hz]
  have hzB : MvPolynomial.eval z bZ.leadingCoeff ≠ 0 := by
    intro hz
    apply hzO
    simp [O, hz]
  have hzRB : MvPolynomial.eval z (gZ.resultant bZ) ≠ 0 := by
    intro hz
    apply hzO
    simp [O, hz]
  let g : ℤ[X] := gZ.map (MvPolynomial.eval z)
  let b : ℤ[X] := bZ.map (MvPolynomial.eval z)
  have hgdeg : 0 < g.natDegree := by
    rw [show g = gZ.map (MvPolynomial.eval z) by rfl,
      Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ hzG]
    exact hdegZ
  have hgderlead : g.derivative.leadingCoeff ≠ 0 := by
    rw [show g = gZ.map (MvPolynomial.eval z) by rfl,
      Polynomial.derivative_map,
      Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ hzD]
    exact hzD
  have hblead : b.leadingCoeff ≠ 0 := by
    rw [show b = bZ.map (MvPolynomial.eval z) by rfl,
      Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ hzB]
    exact hzB
  have hgres : g.resultant g.derivative ≠ 0 := by
    rw [show g = gZ.map (MvPolynomial.eval z) by rfl,
      Polynomial.derivative_map,
      resultant_map_eq_of_leadingCoeff_ne_zero _ hzG hzD]
    exact hzRD
  have hgbres : g.resultant b ≠ 0 := by
    rw [show g = gZ.map (MvPolynomial.eval z) by rfl,
      show b = bZ.map (MvPolynomial.eval z) by rfl,
      resultant_map_eq_of_leadingCoeff_ne_zero _ hzG hzB]
    exact hzRB
  refine ⟨j, z, g, b, rfl, rfl, hgdeg, hgderlead, hgres,
    hblead, hgbres, ?_, ?_⟩
  · intro x
    simpa [g, gZ] using eval_linePoint j z x G
  · intro x
    simpa [b, bZ] using eval_linePoint j z x B

/-- Finite-family arithmetic wrapper.  Each irreducible multivariate factor
gets its own integer line and its own distinct prime.  At the resulting
integer point the factor has valuation exactly one and its obstacle is a
unit modulo that prime. -/
theorem exists_injective_private_primes_for_multivariate_factors
    {σ ι : Type*} [Fintype σ] [Fintype ι] [DecidableEq σ]
    [DecidableEq ι]
    (G B : ι → MvPolynomial σ ℤ)
    (hG : ∀ i, Irreducible ((G i).map (Int.castRingHom ℚ)))
    (hnot : ∀ i, ¬ (G i).map (Int.castRingHom ℚ) ∣
      (B i).map (Int.castRingHom ℚ)) :
    ∃ p : ι → ℕ, ∃ w : ι → σ → ℤ,
      Function.Injective p ∧
      (∀ i, (p i).Prime) ∧
      (∀ i, (p i : ℤ) ∣ MvPolynomial.eval (w i) (G i)) ∧
      (∀ i, ¬((p i : ℤ) ^ 2) ∣ MvPolynomial.eval (w i) (G i)) ∧
      (∀ i, ¬(p i : ℤ) ∣ MvPolynomial.eval (w i) (B i)) := by
  classical
  have hs : ∀ i, ∃ j : σ, ∃ z : Away j → ℤ, ∃ g b : ℤ[X],
      g = Polynomial.map (MvPolynomial.eval z) (sliceAt j (G i)) ∧
      b = Polynomial.map (MvPolynomial.eval z) (sliceAt j (B i)) ∧
      0 < g.natDegree ∧
      g.derivative.leadingCoeff ≠ 0 ∧
      g.resultant g.derivative ≠ 0 ∧
      b.leadingCoeff ≠ 0 ∧
      g.resultant b ≠ 0 ∧
      (∀ x : ℤ, MvPolynomial.eval (linePoint j z x) (G i) = g.eval x) ∧
      (∀ x : ℤ, MvPolynomial.eval (linePoint j z x) (B i) = b.eval x) := by
    intro i
    exact exists_good_integer_slice (G i) (B i) (hG i) (hnot i)
  choose j z g b hgeq hbeq hdeg hder hresD hblead hresB
    hlineG hlineB using hs
  obtain ⟨p, root, hpInj, hp, hroot, hsimple, hBroot⟩ :=
    exists_injective_good_primes_with_obstacle
      g b hdeg hder hresD hblead hresB
  have hlift : ∀ i, ∃ t : ℤ,
      (p i : ℤ) ∣ (g i).eval t ∧
      ¬((p i : ℤ) ^ 2) ∣ (g i).eval t ∧
      t ≡ root i [ZMOD (p i : ℤ)] := by
    intro i
    exact exists_lift_prime_dvd_not_sq_dvd_modEq (hp i)
      (g i) (root i) (hroot i) (hsimple i)
  choose t htdiv htnot htmod using hlift
  have hBunit : ∀ i, ¬(p i : ℤ) ∣ (b i).eval (t i) := by
    intro i hbad
    apply hBroot i
    have heval := polynomial_eval_modEq (b i) (htmod i)
    have ht0 : (b i).eval (t i) ≡ 0 [ZMOD (p i : ℤ)] :=
      Int.modEq_zero_iff_dvd.mpr hbad
    exact Int.modEq_zero_iff_dvd.mp (heval.symm.trans ht0)
  let w : ι → σ → ℤ := fun i ↦ linePoint (j i) (z i) (t i)
  refine ⟨p, w, hpInj, hp, ?_, ?_, ?_⟩
  · intro i
    change (p i : ℤ) ∣
      MvPolynomial.eval (linePoint (j i) (z i) (t i)) (G i)
    rw [hlineG i (t i)]
    exact htdiv i
  · intro i
    change ¬((p i : ℤ) ^ 2) ∣
      MvPolynomial.eval (linePoint (j i) (z i) (t i)) (G i)
    rw [hlineG i (t i)]
    exact htnot i
  · intro i
    change ¬(p i : ℤ) ∣
      MvPolynomial.eval (linePoint (j i) (z i) (t i)) (B i)
    rw [hlineB i (t i)]
    exact hBunit i

end

end Erdos130.Specialization
