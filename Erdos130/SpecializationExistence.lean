import Erdos130.FiniteNonedgeFactors
import Erdos130.ObstacleSystem
import Erdos130.MultivariateSlice

/-!
# Existence of the finite specialization witness

This file packages the arithmetic specialization layer for one finite
triangle-free Johnson family.  The nonempty-nonedge branch is separated from
the construction of its private primes, so that the multivariate slicing and
Schur argument has a small, exact interface.
-/

namespace Erdos130.SpecializationExistence

open MvPolynomial
open Erdos130.FiniteNonedgeConditions
open Erdos130.FiniteNonedgeFactors
open Erdos130.FiniteOpenConditions

noncomputable section

set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

variable {r : ℕ} (F : Johnson.Family r)

private abbrev I := NonedgeIndex F
private abbrev K := OpenIndex F
private abbrev Coord := Fin (2 * r)

private def g (e : I F) : MvPolynomial (Coord (r := r)) ℚ :=
  (factorData F e).g

private def u (e : I F) : MvPolynomial (Coord (r := r)) ℚ :=
  (factorData F e).u

private def k (e : I F) : ℕ :=
  (factorData F e).k

private theorem g_irreducible (e : I F) : Irreducible (g F e) :=
  (factorData F e).g_irreducible

private theorem g_not_dvd_u (e : I F) : ¬ g F e ∣ u F e :=
  (factorData F e).not_dvd_cofactor

private theorem target_factorization (e : I F) :
    numerator F e = u F e * g F e ^ (2 * k F e + 1) :=
  (factorData F e).factorization

/-- The exact bridge from private simple-root congruences to a complete
specialization witness for a family having at least one nonedge. -/
theorem specializationWitness_of_private_primes
    (hF : Johnson.TriangleFree F) [Nonempty (I F)] [Fintype (K F)]
    (p : I F → ℕ) (w : I F → Coord (r := r) → ℤ)
    (hinj : Function.Injective p) (hp : ∀ e, (p e).Prime)
    (hdiv : ∀ e, (p e : ℤ) ∣
      MvPolynomial.eval (w e) (ObstacleSystem.selectedRep (g F) e).poly)
    (hnot : ∀ e, ¬((p e : ℤ) ^ 2) ∣
      MvPolynomial.eval (w e) (ObstacleSystem.selectedRep (g F) e).poly)
    (hobs : ∀ e, ¬(p e : ℤ) ∣ MvPolynomial.eval (w e)
      (ObstacleSystem.obstacle (g F) (u F) (openPolynomial F)
        (g_irreducible F) (openPolynomial_ne F hF) e)) :
    Nonempty (FiniteRealization.SpecializationWitness F) := by
  classical
  have hab : ∀ j : Coord (r := r),
      (GoodParameterBox.lower (2 * r) j : ℝ) <
        (GoodParameterBox.upper (2 * r) j : ℝ) := by
    intro j
    exact_mod_cast (by
      dsimp [GoodParameterBox.lower, GoodParameterBox.upper]
      have hden : (0 : ℚ) < 3 * (((2 * r : ℕ) : ℚ) + 1) := by positivity
      rw [div_lt_div_iff_of_pos_right hden]
      norm_num)
  obtain ⟨t, hboxR, hnum, hholds⟩ :=
    ObstacleSystem.exists_box_point_nonsquare_and_open_of_private_primes
      (fun e : I F ↦ numerator F e) (g F) (u F) (k F)
      (g_irreducible F) (g_not_dvd_u F) (target_factorization F)
      (openPolynomial F) (openPolynomial_ne F hF) p w hinj hp hdiv hnot hobs
      (fun j ↦ (GoodParameterBox.lower (2 * r) j : ℝ))
      (fun j ↦ (GoodParameterBox.upper (2 * r) j : ℝ)) hab
  have hboxQ : ∀ j : Coord (r := r),
      GoodParameterBox.lower (2 * r) j < t j ∧
        t j < GoodParameterBox.upper (2 * r) j := by
    intro j
    constructor
    · exact_mod_cast (hboxR j).1
    · exact_mod_cast (hboxR j).2
  exact ⟨specializationWitness_of_box_holds_nonsquare F t hboxQ hholds hnum⟩

/-- If the family has no nonedges, only the finite geometric open conditions
need to be avoided. -/
theorem specializationWitness_of_isEmpty
    (hF : Johnson.TriangleFree F) (hI : IsEmpty (I F)) :
    Nonempty (FiniteRealization.SpecializationWitness F) := by
  classical
  letI : IsEmpty (I F) := hI
  have hab : ∀ j : Coord (r := r),
      GoodParameterBox.lower (2 * r) j < GoodParameterBox.upper (2 * r) j := by
    intro j
    dsimp [GoodParameterBox.lower, GoodParameterBox.upper]
    have hden : (0 : ℚ) < 3 * (((2 * r : ℕ) : ℚ) + 1) := by positivity
    rw [div_lt_div_iff_of_pos_right hden]
    norm_num
  obtain ⟨t, hbox, hholds⟩ :=
    FactorSpecialization.exists_rat_point_in_box_avoid_only
      (openPolynomial F) (openPolynomial_ne F hF)
      (GoodParameterBox.lower (2 * r)) (GoodParameterBox.upper (2 * r)) hab
  have hnum : ∀ e : I F,
      ¬ IsSquare (MvPolynomial.eval t (numerator F e)) := by
    intro e
    exact isEmptyElim e
  exact ⟨specializationWitness_of_box_holds_nonsquare F t hbox hholds hnum⟩

/-- Every finite triangle-free Johnson family admits the exact simultaneous
specialization required by the deterministic realization layer. -/
theorem finite_specialization
    (r : ℕ) (F : Johnson.Family r) (hF : Johnson.TriangleFree F) :
    Nonempty (FiniteRealization.SpecializationWitness F) := by
  classical
  rcases isEmpty_or_nonempty (I F) with hI | hI
  · exact specializationWitness_of_isEmpty F hF hI
  · letI : Nonempty (I F) := hI
    letI : Fintype (K F) := Fintype.ofFinite (K F)
    let G : I F → MvPolynomial (Coord (r := r)) ℤ := fun e ↦
      (ObstacleSystem.selectedRep (g F) e).poly
    let B : I F → MvPolynomial (Coord (r := r)) ℤ := fun e ↦
      ObstacleSystem.obstacle (g F) (u F) (openPolynomial F)
        (g_irreducible F) (openPolynomial_ne F hF) e
    have hG : ∀ e : I F,
        Irreducible ((G e).map (Int.castRingHom ℚ)) := by
      intro e
      exact ObstacleSystem.selected_map_irreducible (g F)
        (g_irreducible F) e
    have hB : ∀ e : I F,
        ¬ (G e).map (Int.castRingHom ℚ) ∣
          (B e).map (Int.castRingHom ℚ) := by
      intro e
      exact ObstacleSystem.selected_map_not_dvd_obstacle_map
        (g F) (u F) (openPolynomial F) (g_irreducible F)
        (g_not_dvd_u F) (openPolynomial_ne F hF) e
    obtain ⟨p, w, hinj, hp, hdiv, hnot, hobs⟩ :=
      Specialization.exists_injective_private_primes_for_multivariate_factors
        G B hG hB
    apply specializationWitness_of_private_primes F hF p w
      hinj hp hdiv hnot
    simpa only [B] using hobs

end

end Erdos130.SpecializationExistence
