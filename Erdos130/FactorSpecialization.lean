import Erdos130.SpecializationMultivariate
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Data.Finsupp.Multiset
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Odd prime factors of multivariate polynomials

This file turns a square-class obstruction in a multivariate polynomial
ring into the concrete odd irreducible factor required by the arithmetic
specialization machinery.
-/

namespace Erdos130.FactorSpecialization

noncomputable section

open UniqueFactorizationMonoid
open MvPolynomial
open Erdos130.Specialization

set_option maxHeartbeats 1000000
set_option maxRecDepth 2000

/-- A finite multiset all of whose multiplicities are even is twice another
multiset. -/
theorem multiset_eq_two_nsmul_of_count_even
    {α : Type*} [DecidableEq α] (s : Multiset α)
    (h : ∀ a, Even (s.count a)) :
    ∃ t : Multiset α, s = 2 • t := by
  let f : α →₀ ℕ := Finsupp.mapRange (fun n : ℕ ↦ n / 2) (by simp)
    (Multiset.toFinsupp s)
  let t : Multiset α := Finsupp.toMultiset f
  refine ⟨t, Multiset.ext.mpr (fun a ↦ ?_)⟩
  have ha := h a
  obtain ⟨k, hk⟩ := ha
  simp only [Multiset.count_nsmul, t,
    Finsupp.count_toMultiset, f, Finsupp.mapRange_apply,
    Multiset.toFinsupp_apply]
  omega

/-- If a nonzero element of a UFD is not associated to a square, one of its
normalized irreducible factors occurs with odd multiplicity.  This formulation
discards the unit square class, which is exactly what is needed when the
function-field argument supplies a stronger `not associated to a square`
statement. -/
theorem exists_odd_normalized_factor_of_not_associated_square
    {R : Type*} [CommMonoidWithZero R] [NormalizationMonoid R]
    [UniqueFactorizationMonoid R] [DecidableEq R]
    {P : R} (hP : P ≠ 0)
    (hns : ∀ H : R, ¬ Associated P (H ^ 2)) :
    ∃ g : R, g ∈ normalizedFactors P ∧
      Odd ((normalizedFactors P).count g) := by
  by_contra hex
  push Not at hex
  have heven : ∀ g : R, Even ((normalizedFactors P).count g) := by
    intro g
    by_cases hg : g ∈ normalizedFactors P
    · exact Nat.not_odd_iff_even.mp (hex g hg)
    · rw [Multiset.count_eq_zero.mpr hg]
      exact Even.zero
  obtain ⟨t, ht⟩ :=
    multiset_eq_two_nsmul_of_count_even (normalizedFactors P) heven
  have hfac := prod_normalizedFactors hP
  have hprod : (normalizedFactors P).prod = t.prod ^ 2 := by
    rw [ht, Multiset.prod_nsmul]
  rw [hprod] at hfac
  exact hns t.prod hfac.symm

/-- Exact cofactor form of the preceding odd-factor theorem.  The selected
normalized irreducible `g` occurs to exponent `2*k+1`, and the remaining
cofactor is not divisible by `g`. -/
theorem exists_irreducible_odd_factor_and_coprime_cofactor
    {R : Type*} [CommMonoidWithZero R] [NormalizationMonoid R]
    [UniqueFactorizationMonoid R] [DecidableEq R]
    {P : R} (hP : P ≠ 0)
    (hns : ∀ H : R, ¬ Associated P (H ^ 2)) :
    ∃ (g u : R) (k : ℕ),
      Irreducible g ∧ normalize g = g ∧
      P = u * g ^ (2 * k + 1) ∧ ¬ g ∣ u := by
  obtain ⟨g, hgmem, hgodd⟩ :=
    exists_odd_normalized_factor_of_not_associated_square hP hns
  have hgirr : Irreducible g := irreducible_of_normalized_factor g hgmem
  have hgnorm : normalize g = g := normalize_normalized_factor g hgmem
  obtain ⟨k, hk⟩ := hgodd
  have hcount : (normalizedFactors P).count g = 2 * k + 1 := by
    simpa [two_mul] using hk
  have hgpow0 : g ^ (2 * k + 1) ≠ 0 := pow_ne_zero _ hgirr.ne_zero
  have hpowdvd : g ^ (2 * k + 1) ∣ P := by
    apply (dvd_iff_normalizedFactors_le_normalizedFactors hgpow0 hP).mpr
    rw [normalizedFactors_pow, normalizedFactors_irreducible hgirr, hgnorm,
      Multiset.le_iff_count]
    intro a
    by_cases ha : a = g
    · subst a
      simpa [hcount]
    · simp [ha]
  obtain ⟨u, hu⟩ := hpowdvd
  have hPu : P = u * g ^ (2 * k + 1) := by
    rw [mul_comm]
    exact hu
  refine ⟨g, u, k, hgirr, hgnorm, hPu, ?_⟩
  intro hgdu
  have hu0 : u ≠ 0 := by
    intro huz
    rw [huz, zero_mul] at hPu
    exact hP hPu
  have hgmemu : g ∈ normalizedFactors u :=
    (mem_normalizedFactors_iff' hu0).mpr ⟨hgirr, hgnorm, hgdu⟩
  have hgcountu : 0 < (normalizedFactors u).count g :=
    Multiset.count_pos.mpr hgmemu
  have heq : normalizedFactors P =
      normalizedFactors (u * g ^ (2 * k + 1)) := congrArg normalizedFactors hPu
  rw [normalizedFactors_mul hu0 hgpow0, normalizedFactors_pow,
    normalizedFactors_irreducible hgirr, hgnorm] at heq
  have hc := congrArg (Multiset.count g) heq
  simp only [Multiset.count_add, Multiset.count_nsmul,
    Multiset.count_singleton_self] at hc
  omega

/-- Complete square-class dichotomy over a rational multivariate polynomial
ring.  A nonsquare polynomial either has a nonsquare rational unit as its
entire obstruction, or has an odd normalized irreducible factor with a
cofactor not divisible by it. -/
theorem mvPolynomial_nonsquare_dichotomy
    {σ : Type*} (P : MvPolynomial σ ℚ) (hP : P ≠ 0)
    (hns : ¬ IsSquare P) :
    (∃ (c : ℚ) (H : MvPolynomial σ ℚ),
        c ≠ 0 ∧ ¬ IsSquare c ∧ P = MvPolynomial.C c * H ^ 2) ∨
      ∃ (g u : MvPolynomial σ ℚ) (k : ℕ),
        Irreducible g ∧ P = u * g ^ (2 * k + 1) ∧ ¬ g ∣ u := by
  classical
  letI : NormalizationMonoid (MvPolynomial σ ℚ) :=
    UniqueFactorizationMonoid.normalizationMonoid
  by_cases hs : ∃ H : MvPolynomial σ ℚ, Associated P (H ^ 2)
  · left
    obtain ⟨H, hPH⟩ := hs
    obtain ⟨v, hv⟩ := hPH.symm
    obtain ⟨c, hcunit, hvc⟩ :=
      MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp v.isUnit
    have hform : P = MvPolynomial.C c * H ^ 2 := by
      rw [hvc] at hv
      simpa [mul_comm] using hv.symm
    refine ⟨c, H, ?_, ?_, hform⟩
    · exact hcunit.ne_zero
    · intro hcsq
      apply hns
      rw [hform]
      exact (hcsq.map (MvPolynomial.C : ℚ →+* MvPolynomial σ ℚ)).mul
        ⟨H, by simp [pow_two]⟩
  · right
    obtain ⟨g, u, k, hgirr, _hgnorm, hform, hndiv⟩ :=
      exists_irreducible_odd_factor_and_coprime_cofactor hP
        (by simpa only [not_exists] using hs)
    exact ⟨g, u, k, hgirr, hform, hndiv⟩

/-- The valuation-zero transport lemma with the logically essential nonzero
conclusion retained.  (`padicValRat 0` is defined to be zero, so the valuation
equation alone would not imply this.) -/
theorem padicValRat_mv_eval_eq_zero_and_ne_of_modEq
    {σ : Type*} (P : MvPolynomial σ ℤ) {p D : ℕ}
    (hp : p.Prime) (hDpos : 0 < D) {N w : σ → ℤ}
    (hN : ∀ i, N i ≡ w i [ZMOD (p : ℤ)])
    (hDone : (D : ℤ) ≡ 1 [ZMOD (p : ℤ)])
    (hnot : ¬(p : ℤ) ∣ MvPolynomial.eval w P) :
    padicValRat p
        (P.eval₂ (Int.castRingHom ℚ) (fun i => (N i : ℚ) / D)) = 0 ∧
      P.eval₂ (Int.castRingHom ℚ) (fun i => (N i : ℚ) / D) ≠ 0 := by
  let A : ℤ := Erdos130.Specialization.mvHomogenizedEval P N D
  have heval : A ≡ MvPolynomial.eval w P [ZMOD (p : ℤ)] :=
    Erdos130.Specialization.mvHomogenizedEval_modEq P hN hDone
  have hnotA : ¬(p : ℤ) ∣ A := by
    intro hbad
    exact hnot (heval.dvd_iff.mp hbad)
  have hAneZ : A ≠ 0 := by
    intro hAz
    apply hnotA
    rw [hAz]
    exact dvd_zero _
  have hAne : (A : ℚ) ≠ 0 := by exact_mod_cast hAneZ
  have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hDpos.ne'
  have hDpow : (D : ℚ) ^ P.totalDegree ≠ 0 := pow_ne_zero _ hDq
  have hvalue :
      P.eval₂ (Int.castRingHom ℚ) (fun i => (N i : ℚ) / D) =
        (A : ℚ) / (D : ℚ) ^ P.totalDegree :=
    Erdos130.Specialization.mv_eval_rat_eq_homogenizedEval_div P N hDpos
  constructor
  · exact Erdos130.Specialization.padicValRat_mv_eval_eq_zero_of_modEq
      P hp hDpos hN hDone hnot
  · rw [hvalue]
    exact div_ne_zero hAne hDpow

/-- Coordinatewise CRT specialization, retaining nonvanishing of every
obstacle in addition to its valuation-zero property. -/
theorem exists_rat_point_in_box_factor_one_obstacles_zero_ne
    {σ ι κ : Type*} [Fintype σ] [Fintype ι] [DecidableEq ι]
    (G : ι → MvPolynomial σ ℤ) (B : ι → κ → MvPolynomial σ ℤ)
    (p : ι → ℕ) (w : ι → σ → ℤ)
    (hinj : Function.Injective p) (hp : ∀ i, (p i).Prime)
    (hdiv : ∀ i, (p i : ℤ) ∣ MvPolynomial.eval (w i) (G i))
    (hnot : ∀ i, ¬((p i : ℤ) ^ 2) ∣ MvPolynomial.eval (w i) (G i))
    (hBunit : ∀ i c, ¬(p i : ℤ) ∣ MvPolynomial.eval (w i) (B i c))
    (a b : σ → ℝ) (hab : ∀ j, a j < b j) :
    ∃ x : σ → ℚ,
      (∀ j, a j < (x j : ℝ) ∧ (x j : ℝ) < b j) ∧
      (∀ i, padicValRat (p i)
        ((G i).eval₂ (Int.castRingHom ℚ) x) = 1) ∧
      (∀ i c, padicValRat (p i)
        ((B i c).eval₂ (Int.castRingHom ℚ) x) = 0) ∧
      ∀ i c, (B i c).eval₂ (Int.castRingHom ℚ) x ≠ 0 := by
  classical
  have hcoordCRT : ∀ j : σ, ∃ W : ℤ,
      ∀ i, (p i : ℤ) ^ 2 ∣ W - w i j := by
    intro j
    exact exists_int_congruent_mod_prime_sq p hp hinj (fun i => w i j)
  choose W hW using hcoordCRT
  let M : ℕ := ∏ i, p i ^ 2
  have hM : 0 < M := by
    dsimp [M]
    apply Finset.prod_pos
    intro i hi
    exact pow_pos (hp i).pos 2
  obtain ⟨D, hDpos, hDmod, N, hNmod, hbox⟩ :=
    exists_common_denominator_fraction_mem_box M hM W a b hab
  let x : σ → ℚ := fun j => (N j : ℚ) / D
  have hp2dvdM : ∀ i, (p i : ℤ) ^ 2 ∣ (M : ℤ) := by
    intro i
    have hnat : p i ^ 2 ∣ M := by
      dsimp [M]
      exact Finset.dvd_prod_of_mem (fun k => p k ^ 2) (Finset.mem_univ i)
    exact_mod_cast hnat
  have hN_to_w : ∀ i j, N j ≡ w i j [ZMOD ((p i : ℤ) ^ 2)] := by
    intro i j
    have hNW : N j ≡ W j [ZMOD ((p i : ℤ) ^ 2)] :=
      (hNmod j).of_dvd (hp2dvdM i)
    have hWw : W j ≡ w i j [ZMOD ((p i : ℤ) ^ 2)] := by
      rw [Int.modEq_iff_dvd]
      simpa only [neg_sub] using dvd_neg.mpr (hW j i)
    exact hNW.trans hWw
  have hD_to_one : ∀ i, (D : ℤ) ≡ 1 [ZMOD ((p i : ℤ) ^ 2)] := by
    intro i
    have hDMnat : D ≡ 1 [MOD M] := hDmod
    have hDM : (D : ℤ) ≡ 1 [ZMOD (M : ℤ)] :=
      (Int.natCast_modEq_iff).2 hDMnat
    exact hDM.of_dvd (hp2dvdM i)
  have hGval : ∀ i, padicValRat (p i)
      ((G i).eval₂ (Int.castRingHom ℚ) x) = 1 := by
    intro i
    change padicValRat (p i)
      ((G i).eval₂ (Int.castRingHom ℚ)
        (fun j => (N j : ℚ) / D)) = 1
    exact padicValRat_mv_eval_eq_one_of_modEq (G i) (hp i) hDpos
      (hN_to_w i) (hD_to_one i) (hdiv i) (hnot i)
  have hBboth : ∀ i c,
      padicValRat (p i) ((B i c).eval₂ (Int.castRingHom ℚ) x) = 0 ∧
      (B i c).eval₂ (Int.castRingHom ℚ) x ≠ 0 := by
    intro i c
    have hpPow : (p i : ℤ) ∣ (p i : ℤ) ^ 2 := dvd_pow_self _ (by omega)
    change padicValRat (p i)
        ((B i c).eval₂ (Int.castRingHom ℚ)
          (fun j => (N j : ℚ) / D)) = 0 ∧
      (B i c).eval₂ (Int.castRingHom ℚ)
          (fun j => (N j : ℚ) / D) ≠ 0
    exact padicValRat_mv_eval_eq_zero_and_ne_of_modEq (B i c) (hp i) hDpos
      (fun j => (hN_to_w i j).of_dvd hpPow)
      ((hD_to_one i).of_dvd hpPow) (hBunit i c)
  refine ⟨x, ?_, hGval, (fun i c => (hBboth i c).1),
    (fun i c => (hBboth i c).2)⟩
  intro j
  simpa [x] using hbox j

/-- An integral representative of a rational-coefficient multivariate
polynomial, up to a nonzero rational scalar.  This is the exact output of
clearing the finitely many coefficient denominators. -/
structure IntegralRepresentative {σ : Type*}
    (P : MvPolynomial σ ℚ) where
  poly : MvPolynomial σ ℤ
  scale : ℚ
  scale_ne : scale ≠ 0
  eq_scaled : P = MvPolynomial.C scale *
    poly.map (Int.castRingHom ℚ)

namespace IntegralRepresentative

theorem eval_eq {σ : Type*} {P : MvPolynomial σ ℚ}
    (R : IntegralRepresentative P) (x : σ → ℚ) :
    MvPolynomial.eval x P = R.scale *
      R.poly.eval₂ (Int.castRingHom ℚ) x := by
  calc
    MvPolynomial.eval x P = MvPolynomial.eval x
        (MvPolynomial.C R.scale * R.poly.map (Int.castRingHom ℚ)) :=
      congrArg (MvPolynomial.eval x) R.eq_scaled
    _ = _ := by simp

theorem eval_ne_zero {σ : Type*} {P : MvPolynomial σ ℚ}
    (R : IntegralRepresentative P) (x : σ → ℚ)
    (h : R.poly.eval₂ (Int.castRingHom ℚ) x ≠ 0) :
    MvPolynomial.eval x P ≠ 0 := by
  rw [R.eval_eq]
  exact mul_ne_zero R.scale_ne h

/-- A denominator-explicit integral representative, convenient for the
inductive proof that every rational polynomial has one. -/
structure WithDenominator {σ : Type*} (P : MvPolynomial σ ℚ) where
  den : ℕ
  den_pos : 0 < den
  poly : MvPolynomial σ ℤ
  eq_div : P = MvPolynomial.C ((den : ℚ)⁻¹) *
    poly.map (Int.castRingHom ℚ)

namespace WithDenominator

def toIntegralRepresentative {σ : Type*} {P : MvPolynomial σ ℚ}
    (R : WithDenominator P) : IntegralRepresentative P where
  poly := R.poly
  scale := (R.den : ℚ)⁻¹
  scale_ne := inv_ne_zero (by exact_mod_cast R.den_pos.ne')
  eq_scaled := R.eq_div

def const {σ : Type*} (q : ℚ) :
    WithDenominator (MvPolynomial.C q : MvPolynomial σ ℚ) where
  den := q.den
  den_pos := q.den_pos
  poly := MvPolynomial.C q.num
  eq_div := by
    rw [MvPolynomial.map_C, ← MvPolynomial.C_mul]
    apply congrArg MvPolynomial.C
    calc
      q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
      _ = (q.den : ℚ)⁻¹ * (q.num : ℚ) := by
        rw [div_eq_mul_inv]
        ring

def add {σ : Type*} {P Q : MvPolynomial σ ℚ}
    (RP : WithDenominator P) (RQ : WithDenominator Q) :
    WithDenominator (P + Q) where
  den := RP.den * RQ.den
  den_pos := mul_pos RP.den_pos RQ.den_pos
  poly := MvPolynomial.C (RQ.den : ℤ) * RP.poly +
    MvPolynomial.C (RP.den : ℤ) * RQ.poly
  eq_div := by
    calc
      P + Q =
          (MvPolynomial.C ((RP.den : ℚ)⁻¹) *
            RP.poly.map (Int.castRingHom ℚ)) +
          (MvPolynomial.C ((RQ.den : ℚ)⁻¹) *
            RQ.poly.map (Int.castRingHom ℚ)) :=
        congrArg₂ (· + ·) RP.eq_div RQ.eq_div
      _ = _ := by
        simp only [map_add, map_mul, MvPolynomial.map_C]
        push_cast
        have hP : (RP.den : ℚ) ≠ 0 := by exact_mod_cast RP.den_pos.ne'
        have hQ : (RQ.den : ℚ) ≠ 0 := by exact_mod_cast RQ.den_pos.ne'
        have hcoefP :
            MvPolynomial.C (((RP.den : ℚ) * (RQ.den : ℚ))⁻¹) *
                MvPolynomial.C ((Int.castRingHom ℚ) (RQ.den : ℤ)) =
              (MvPolynomial.C (RP.den : ℚ)⁻¹ : MvPolynomial σ ℚ) := by
          rw [← MvPolynomial.C_mul]
          apply congrArg MvPolynomial.C
          change ((RP.den : ℚ) * (RQ.den : ℚ))⁻¹ * (RQ.den : ℚ) = _
          field_simp
        have hcoefQ :
            MvPolynomial.C (((RP.den : ℚ) * (RQ.den : ℚ))⁻¹) *
                MvPolynomial.C ((Int.castRingHom ℚ) (RP.den : ℤ)) =
              (MvPolynomial.C (RQ.den : ℚ)⁻¹ : MvPolynomial σ ℚ) := by
          rw [← MvPolynomial.C_mul]
          apply congrArg MvPolynomial.C
          change ((RP.den : ℚ) * (RQ.den : ℚ))⁻¹ * (RP.den : ℚ) = _
          field_simp
        rw [mul_add, ← mul_assoc, hcoefP, ← mul_assoc, hcoefQ]

def mul_X {σ : Type*} {P : MvPolynomial σ ℚ}
    (RP : WithDenominator P) (i : σ) :
    WithDenominator (P * MvPolynomial.X i) where
  den := RP.den
  den_pos := RP.den_pos
  poly := RP.poly * MvPolynomial.X i
  eq_div := by
    calc
      P * MvPolynomial.X i =
          (MvPolynomial.C ((RP.den : ℚ)⁻¹) *
            RP.poly.map (Int.castRingHom ℚ)) * MvPolynomial.X i :=
        congrArg (fun Q => Q * MvPolynomial.X i) RP.eq_div
      _ = _ := by
        rw [map_mul, MvPolynomial.map_X]
        ring

end WithDenominator

/-- Every rational-coefficient multivariate polynomial admits an integral
representative after multiplication by one nonzero rational scalar. -/
theorem nonempty (P : MvPolynomial σ ℚ) :
    Nonempty (IntegralRepresentative P) := by
  let motive : MvPolynomial σ ℚ → Prop := fun Q =>
    Nonempty (WithDenominator Q)
  have h : motive P := MvPolynomial.induction_on P
    (fun q => ⟨WithDenominator.const q⟩)
    (fun _ _ hP hQ => ⟨WithDenominator.add hP.some hQ.some⟩)
    (fun _ i hP => ⟨WithDenominator.mul_X hP.some i⟩)
  exact ⟨h.some.toIntegralRepresentative⟩

end IntegralRepresentative

/-- Final arithmetic wrapper for a nonempty finite family of target
polynomials.  Each target is already factored as an odd rational factor times
a cofactor; integral representatives and private simple-root congruences are
then enough to choose one point in the prescribed box where all targets are
nonsquares and every additional open-condition polynomial stays nonzero. -/
theorem exists_rat_point_in_box_nonsquare_and_avoid
    {σ ι κ : Type*} [Fintype σ] [Fintype ι] [DecidableEq ι]
    [Nonempty ι]
    (P g u : ι → MvPolynomial σ ℚ) (k : ι → ℕ)
    (hfactor : ∀ i, P i = u i * g i ^ (2 * k i + 1))
    (A : κ → MvPolynomial σ ℚ)
    (Rg : ∀ i, IntegralRepresentative (g i))
    (Ru : ∀ i, IntegralRepresentative (u i))
    (RA : ∀ c, IntegralRepresentative (A c))
    (p : ι → ℕ) (w : ι → σ → ℤ)
    (hinj : Function.Injective p) (hp : ∀ i, (p i).Prime)
    (hdiv : ∀ i, (p i : ℤ) ∣ MvPolynomial.eval (w i) (Rg i).poly)
    (hnot : ∀ i,
      ¬((p i : ℤ) ^ 2) ∣ MvPolynomial.eval (w i) (Rg i).poly)
    (hobstacle : ∀ i (c : Option κ),
      ¬(p i : ℤ) ∣ MvPolynomial.eval (w i)
        (match c with | none => (Ru i).poly | some c => (RA c).poly))
    (hgscale : ∀ i, padicValRat (p i) (Rg i).scale = 0)
    (huscale : ∀ i, padicValRat (p i) (Ru i).scale = 0)
    (a b : σ → ℝ) (hab : ∀ j, a j < b j) :
    ∃ x : σ → ℚ,
      (∀ j, a j < (x j : ℝ) ∧ (x j : ℝ) < b j) ∧
      (∀ c, MvPolynomial.eval x (A c) ≠ 0) ∧
      ∀ i, ¬ IsSquare (MvPolynomial.eval x (P i)) := by
  classical
  let B : ι → Option κ → MvPolynomial σ ℤ := fun i c =>
    match c with
    | none => (Ru i).poly
    | some c => (RA c).poly
  obtain ⟨x, hbox, hGval, hBval, hBne⟩ :=
    exists_rat_point_in_box_factor_one_obstacles_zero_ne
      (fun i => (Rg i).poly) B p w hinj hp hdiv hnot
      (by simpa [B] using hobstacle) a b hab
  refine ⟨x, hbox, ?_, ?_⟩
  · intro c
    let i : ι := Classical.choice (inferInstance : Nonempty ι)
    exact (RA c).eval_ne_zero x (by simpa [B] using hBne i (some c))
  · intro i
    letI : Fact (p i).Prime := ⟨hp i⟩
    have hgZne : (Rg i).poly.eval₂ (Int.castRingHom ℚ) x ≠ 0 := by
      intro hz
      have hv := hGval i
      rw [hz, padicValRat.zero] at hv
      omega
    have huZne : (Ru i).poly.eval₂ (Int.castRingHom ℚ) x ≠ 0 := by
      simpa [B] using hBne i none
    have hgval : padicValRat (p i) (MvPolynomial.eval x (g i)) = 1 := by
      rw [(Rg i).eval_eq, padicValRat.mul (Rg i).scale_ne hgZne,
        hgscale i, hGval i]
      simp
    have huval : padicValRat (p i) (MvPolynomial.eval x (u i)) = 0 := by
      rw [(Ru i).eval_eq, padicValRat.mul (Ru i).scale_ne huZne,
        huscale i]
      simpa [B] using hBval i none
    have hgne : MvPolynomial.eval x (g i) ≠ 0 :=
      (Rg i).eval_ne_zero x hgZne
    have hune : MvPolynomial.eval x (u i) ≠ 0 :=
      (Ru i).eval_ne_zero x huZne
    have heval : MvPolynomial.eval x (P i) =
        MvPolynomial.eval x (u i) *
          MvPolynomial.eval x (g i) ^ (2 * k i + 1) := by
      simpa using congrArg (MvPolynomial.eval x) (hfactor i)
    exact not_isSquare_of_odd_factor hune hgne huval hgval heval

/-- If there are no target nonsquare conditions, arbitrary finitely many
nonzero rational polynomial conditions can still be avoided in the same box.
This is the empty-index branch of the simultaneous theorem. -/
theorem exists_rat_point_in_box_avoid_only
    {σ κ : Type*} [Fintype κ]
    (A : κ → MvPolynomial σ ℚ) (hA : ∀ c, A c ≠ 0)
    (a b : σ → ℚ) (hab : ∀ j, a j < b j) :
    ∃ x : σ → ℚ,
      (∀ j, a j < x j ∧ x j < b j) ∧
      ∀ c, MvPolynomial.eval x (A c) ≠ 0 :=
  exists_rational_box_avoiding A hA a b hab

end

end Erdos130.FactorSpecialization
