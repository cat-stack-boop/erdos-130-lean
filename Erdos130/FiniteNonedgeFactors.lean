import Erdos130.FiniteNonedgeConditions
import Erdos130.GlobalNumerator
import Erdos130.FactorSpecialization

/-!
# Odd factors for the finite list of Johnson nonedges

This file turns the function-field theorem for one pair of equal-cardinality
sets into explicit UFD factor data for every nonedge of one finite Johnson
family.
-/

namespace Erdos130.FiniteNonedgeFactors

open MvPolynomial
open Erdos130.FiniteNonedgeConditions

noncomputable section

variable {r : ℕ} (F : Johnson.Family r)

abbrev P (e : NonedgeIndex F) : MvPolynomial (Fin (2 * r)) ℚ :=
  numerator F e

/-- The selected normalized prime occurs to an odd exponent, and does not
divide the remaining cofactor. -/
structure FactorData (e : NonedgeIndex F) where
  g : MvPolynomial (Fin (2 * r)) ℚ
  u : MvPolynomial (Fin (2 * r)) ℚ
  k : ℕ
  g_irreducible : Irreducible g
  factorization : P F e = u * g ^ (2 * k + 1)
  not_dvd_cofactor : ¬g ∣ u

private theorem underlying_ne (e : NonedgeIndex F) :
    e.1.1.1.1 ≠ e.1.2.1.1 := by
  intro h
  exact e.2.1 (Subtype.ext (Subtype.ext h))

private theorem left_card_ne_one (e : NonedgeIndex F) :
    (e.1.1.1.1 \ e.1.2.1.1).card ≠ 1 := by
  intro hleft
  apply e.2.2
  refine ⟨hleft, ?_⟩
  rw [← Finset.card_sdiff_comm (e.1.1.1.2.trans e.1.2.1.2.symm)]
  exact hleft

theorem numerator_not_associated_square (e : NonedgeIndex F) :
    ∀ H : MvPolynomial (Fin (2 * r)) ℚ,
      ¬Associated (P F e) (H ^ 2) := by
  exact GlobalNumerator.squaredDistanceNumerator_not_associated_square
    (e.1.1.1.2.trans e.1.2.1.2.symm) (underlying_ne F e)
      (left_card_ne_one F e)

theorem numerator_ne_zero (e : NonedgeIndex F) : P F e ≠ 0 :=
  GlobalNumerator.squaredDistanceNumerator_ne_zero
    (e.1.1.1.2.trans e.1.2.1.2.symm) (underlying_ne F e)
      (left_card_ne_one F e)

theorem factorData_nonempty (e : NonedgeIndex F) :
    Nonempty (FactorData F e) := by
  classical
  letI : NormalizationMonoid (MvPolynomial (Fin (2 * r)) ℚ) :=
    UniqueFactorizationMonoid.normalizationMonoid
  obtain ⟨g, u, k, hg, _hgnorm, hfac, hndiv⟩ :=
    FactorSpecialization.exists_irreducible_odd_factor_and_coprime_cofactor
      (numerator_ne_zero F e) (numerator_not_associated_square F e)
  exact ⟨⟨g, u, k, hg, hfac, hndiv⟩⟩

noncomputable def factorData (e : NonedgeIndex F) : FactorData F e :=
  Classical.choice (factorData_nonempty F e)

end

end Erdos130.FiniteNonedgeFactors
