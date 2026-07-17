import Erdos130.FactorSpecialization
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-!
# Removing a selected prime factor from auxiliary conditions

At the private prime used for one nonsquare condition, an auxiliary open
polynomial may itself be divisible by the selected odd factor.  It is therefore
incorrect to demand that the auxiliary polynomial be a unit modulo that prime.
This file removes its full power of the selected factor.  The residual
cofactor can be kept a unit, while the selected factor is nonzero of valuation
one, so the original auxiliary polynomial remains nonzero.
-/

namespace Erdos130.ResidualFactors

noncomputable section

open MvPolynomial

/-- The exact result of removing the full power of `g` from a nonzero
polynomial `A`. -/
structure PowerFreeCofactor {σ : Type*}
    (g A : MvPolynomial σ ℚ) where
  exponent : ℕ
  cofactor : MvPolynomial σ ℚ
  eq_pow_mul : A = g ^ exponent * cofactor
  not_dvd : ¬ g ∣ cofactor

/-- In the multivariate UFD, a nonunit has finite multiplicity in every
nonzero polynomial, and hence has a power-free cofactor. -/
def powerFreeCofactor {σ : Type*} {g A : MvPolynomial σ ℚ}
    (hg : Irreducible g) (hA : A ≠ 0) : PowerFreeCofactor g A := by
  have hfin : FiniteMultiplicity g A :=
    FiniteMultiplicity.of_not_isUnit hg.not_isUnit hA
  let h := hfin.exists_eq_pow_mul_and_not_dvd
  let v := Classical.choose h
  have hv := (Classical.choose_spec h).1
  have hndiv := (Classical.choose_spec h).2
  exact
    { exponent := multiplicity g A
      cofactor := v
      eq_pow_mul := hv
      not_dvd := hndiv }

theorem powerFreeCofactor_cofactor_ne {σ : Type*}
    {g A : MvPolynomial σ ℚ} (hg : Irreducible g) (hA : A ≠ 0) :
    (powerFreeCofactor hg hA).cofactor ≠ 0 := by
  intro hz
  have heq := (powerFreeCofactor hg hA).eq_pow_mul
  rw [hz, mul_zero] at heq
  exact hA heq

/-- A nonzero rational number is represented by a nonzero integer whose prime
divisors include every prime occurring in its numerator or denominator. -/
def scaleGuard (q : ℚ) : ℤ := q.num * (q.den : ℤ)

theorem scaleGuard_ne_zero {q : ℚ} (hq : q ≠ 0) : scaleGuard q ≠ 0 := by
  exact mul_ne_zero (Rat.num_ne_zero.mpr hq) (by exact_mod_cast q.den_ne_zero)

theorem padicValRat_eq_zero_of_not_dvd_scaleGuard
    {p : ℕ} {q : ℚ} (hnot : ¬(p : ℤ) ∣ scaleGuard q) :
    padicValRat p q = 0 := by
  have hnum : ¬(p : ℤ) ∣ q.num := by
    intro h
    exact hnot (dvd_mul_of_dvd_left h _)
  have hdenZ : ¬(p : ℤ) ∣ (q.den : ℤ) := by
    intro h
    exact hnot (dvd_mul_of_dvd_right h _)
  have hden : ¬p ∣ q.den := by
    exact_mod_cast hdenZ
  rw [padicValRat_def, padicValInt.eq_zero_of_not_dvd hnum,
    padicValNat.eq_zero_of_not_dvd hden]
  simp

/-- Clearing denominators changes a rational polynomial only by a unit, so
the integral representative of an irreducible polynomial remains irreducible
after mapping back to `ℚ`. -/
theorem integralRepresentative_map_irreducible
    {σ : Type*} {g : MvPolynomial σ ℚ} (hg : Irreducible g)
    (R : FactorSpecialization.IntegralRepresentative g) :
    Irreducible (R.poly.map (Int.castRingHom ℚ)) := by
  have hu : IsUnit (MvPolynomial.C R.scale : MvPolynomial σ ℚ) := by
    rw [MvPolynomial.isUnit_iff_eq_C_of_isReduced]
    exact ⟨R.scale, isUnit_iff_ne_zero.mpr R.scale_ne, rfl⟩
  have hassoc : Associated g (R.poly.map (Int.castRingHom ℚ)) := by
    exact (Associated.of_eq R.eq_scaled).trans
      (associated_unit_mul_left _ _ hu)
  exact hassoc.irreducible_iff.mp hg

/-- Divisibility is unchanged when both polynomials are replaced by their
integral representatives and mapped back to `ℚ`. -/
theorem not_dvd_integralRepresentative_map
    {σ : Type*} {g v : MvPolynomial σ ℚ}
    (hg : ¬ g ∣ v)
    (Rg : FactorSpecialization.IntegralRepresentative g)
    (Rv : FactorSpecialization.IntegralRepresentative v) :
    ¬ Rg.poly.map (Int.castRingHom ℚ) ∣
      Rv.poly.map (Int.castRingHom ℚ) := by
  intro hdvd
  have hgu : IsUnit (MvPolynomial.C Rg.scale : MvPolynomial σ ℚ) := by
    rw [MvPolynomial.isUnit_iff_eq_C_of_isReduced]
    exact ⟨Rg.scale, isUnit_iff_ne_zero.mpr Rg.scale_ne, rfl⟩
  have hvu : IsUnit (MvPolynomial.C Rv.scale : MvPolynomial σ ℚ) := by
    rw [MvPolynomial.isUnit_iff_eq_C_of_isReduced]
    exact ⟨Rv.scale, isUnit_iff_ne_zero.mpr Rv.scale_ne, rfl⟩
  have hgassoc : Associated g (Rg.poly.map (Int.castRingHom ℚ)) := by
    exact (Associated.of_eq Rg.eq_scaled).trans
      (associated_unit_mul_left _ _ hgu)
  have hvassoc : Associated v (Rv.poly.map (Int.castRingHom ℚ)) := by
    exact (Associated.of_eq Rv.eq_scaled).trans
      (associated_unit_mul_left _ _ hvu)
  have hmid : g ∣ Rv.poly.map (Int.castRingHom ℚ) :=
    hgassoc.dvd_iff_dvd_left.mpr hdvd
  exact hg (hvassoc.dvd_iff_dvd_right.mpr hmid)

end

end Erdos130.ResidualFactors
