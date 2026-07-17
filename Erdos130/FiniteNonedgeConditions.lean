import Erdos130.ActualTNonedge
import Erdos130.FiniteOpenConditions

/-!
# Finite original-parameter nonedge conditions

For a finite Johnson family this file collects the genuine nonedges and
attaches to each of them the polynomial numerator of its squared distance in
the original rational `t` parameters.  The denominator is an explicit square,
so preserving nonsquareness of the numerator is exactly what remains for the
arithmetic specialization.
-/

namespace Erdos130.FiniteNonedgeConditions

open Erdos130.FiniteRealization
open Erdos130.ActualTNonedge

noncomputable section

variable {r : ℕ} (F : Johnson.Family r)

abbrev V := IndexedVertex F

def IsNonedgePair (z : V F × V F) : Prop :=
  z.1 ≠ z.2 ∧ ¬ Johnson.Adjacent z.1.1 z.2.1

abbrev NonedgeIndex := {z : V F × V F // IsNonedgePair F z}

def numerator (e : NonedgeIndex F) :
    MvPolynomial (Fin (2 * r)) ℚ :=
  squaredDistanceNumerator e.1.1.1.1 e.1.2.1.1

def denominator (e : NonedgeIndex F) :
    MvPolynomial (Fin (2 * r)) ℚ :=
  squaredDistanceDenominator e.1.1.1.1 e.1.2.1.1

private theorem good_on_vertex {t : Fin (2 * r) → ℚ}
    (ht : GoodParameters t) (S : Johnson.Vertex r) :
    ∀ j ∈ S.1, 1 - (t j) ^ 2 ≠ 0 := by
  intro j _hj hzero
  have hfac : (1 - t j) * (1 + t j) = 0 := by nlinarith
  rcases mul_eq_zero.mp hfac with h | h
  · apply (ht.avoids_poles j).1
    linarith
  · exact (ht.avoids_poles j).2 (by linarith)

/-- The squared distance of a nonedge is literally the evaluation of the
displayed rational function. -/
theorem sqDist_eq_polynomialQuotient
    (t : Fin (2 * r) → ℚ) (ht : GoodParameters t)
    (e : NonedgeIndex F) :
    sqDist (rationalPoint t e.1.1) (rationalPoint t e.1.2) =
      ((MvPolynomial.eval t (numerator F e) /
        MvPolynomial.eval t (denominator F e) : ℚ) : ℝ) := by
  rw [rationalPoint, rationalPoint, ProductModel.sqDist_toPoint]
  exact productModel_normSq_eq_polynomialQuotient t
    e.1.1.1.1 e.1.2.1.1
    (good_on_vertex ht e.1.1.1) (good_on_vertex ht e.1.2.1)

theorem eval_denominator_pos (t : Fin (2 * r) → ℚ)
    (e : NonedgeIndex F) :
    0 < MvPolynomial.eval t (denominator F e) := by
  have hS := eval_zDenominator_pos t e.1.1.1.1
  have hT := eval_zDenominator_pos t e.1.2.1.1
  change 0 < MvPolynomial.eval t
    ((zDenominator e.1.1.1.1 * zDenominator e.1.2.1.1) ^ 2)
  simp only [MvPolynomial.eval_pow, MvPolynomial.eval_mul]
  exact pow_pos (mul_pos hS hT) _

theorem eval_denominator_isSquare (t : Fin (2 * r) → ℚ)
    (e : NonedgeIndex F) :
    IsSquare (MvPolynomial.eval t (denominator F e)) := by
  refine ⟨MvPolynomial.eval t
      (zDenominator e.1.1.1.1 * zDenominator e.1.2.1.1), ?_⟩
  simp [denominator, squaredDistanceDenominator, pow_two]

private theorem not_isSquare_div_of_denominator_square
    {a b : ℚ} (ha : ¬ IsSquare a) (hb : IsSquare b) (hb0 : b ≠ 0) :
    ¬ IsSquare (a / b) := by
  intro hab
  apply ha
  have hmul : a = (a / b) * b := by field_simp
  rw [hmul]
  exact hab.mul hb

/-- A nonsquare value of the polynomial numerator supplies exactly the
square-class field required by `SpecializationWitness`. -/
theorem nonedge_sqDist_nonsquare_of_numerator
    (t : Fin (2 * r) → ℚ) (ht : GoodParameters t)
    (hnum : ∀ e : NonedgeIndex F,
      ¬ IsSquare (MvPolynomial.eval t (numerator F e)))
    (S T : IndexedVertex F) (hST : S ≠ T)
    (hnadj : ¬ Johnson.Adjacent S.1 T.1) :
    ∃ q : ℚ, sqDist (rationalPoint t S) (rationalPoint t T) = (q : ℝ) ∧
      ¬ IsSquare q := by
  let e : NonedgeIndex F := ⟨(S, T), ⟨hST, hnadj⟩⟩
  let q : ℚ := MvPolynomial.eval t (numerator F e) /
    MvPolynomial.eval t (denominator F e)
  refine ⟨q, ?_, ?_⟩
  · simpa [e, q] using sqDist_eq_polynomialQuotient F t ht e
  · exact not_isSquare_div_of_denominator_square (hnum e)
      (eval_denominator_isSquare F t e)
      (ne_of_gt (eval_denominator_pos F t e))

/-- The exact finite interface between simultaneous polynomial
specialization and the already verified deterministic realization layer. -/
noncomputable def specializationWitness_of_box_holds_nonsquare
    (t : Fin (2 * r) → ℚ)
    (hbox : ∀ i, GoodParameterBox.lower (2 * r) i < t i ∧
      t i < GoodParameterBox.upper (2 * r) i)
    (hholds : FiniteOpenConditions.Holds F t)
    (hnum : ∀ e : NonedgeIndex F,
      ¬ IsSquare (MvPolynomial.eval t (numerator F e))) :
    SpecializationWitness F := by
  let G := FiniteOpenConditions.geometricSpecialization_of_mem_box
    F t hbox hholds
  exact FiniteOpenConditions.GeometricSpecialization.toSpecializationWitness F G
    (nonedge_sqDist_nonsquare_of_numerator F t G.good hnum)

end

end Erdos130.FiniteNonedgeConditions
