import Erdos130.OpenConditionPolynomials
import Erdos130.SpecializationMultivariate

/-!
# Finite collection of geometric open conditions

For one finite triangle-free Johnson family, collisions, collinear triples,
and concyclic quadruples are collected into one finite type of explicit
nonzero multivariate polynomials in the original rational `t` parameters.
-/

namespace Erdos130.FiniteOpenConditions

open Erdos130.FiniteRealization
open Erdos130.OpenConditionPolynomials

noncomputable section

variable {r : ℕ} (F : Johnson.Family r)

abbrev V := IndexedVertex F

abbrev CollisionIndex :=
  {z : V F × V F // z.1 ≠ z.2}

def PairwiseDistinctTriple (z : V F × V F × V F) : Prop :=
  z.1 ≠ z.2.1 ∧ z.1 ≠ z.2.2 ∧ z.2.1 ≠ z.2.2

abbrev LineIndex :=
  {z : V F × V F × V F // PairwiseDistinctTriple F z}

def PairwiseDistinctQuad (z : V F × V F × V F × V F) : Prop :=
  z.1 ≠ z.2.1 ∧ z.1 ≠ z.2.2.1 ∧ z.1 ≠ z.2.2.2 ∧
    z.2.1 ≠ z.2.2.1 ∧ z.2.1 ≠ z.2.2.2 ∧ z.2.2.1 ≠ z.2.2.2

abbrev CircleIndex :=
  {z : V F × V F × V F × V F // PairwiseDistinctQuad F z}

abbrev OpenIndex :=
  CollisionIndex F ⊕ LineIndex F ⊕ CircleIndex F

def openPolynomial : OpenIndex F →
    MvPolynomial (Fin (2 * r)) ℚ
  | Sum.inl z =>
      collisionNumerator (complementVertex z.1.1.1).1
        (complementVertex z.1.2.1).1
  | Sum.inr (Sum.inl z) =>
      collinearNumerator (complementVertex z.1.1.1).1
        (complementVertex z.1.2.1.1).1
        (complementVertex z.1.2.2.1).1
  | Sum.inr (Sum.inr z) =>
      concyclicNumerator (complementVertex z.1.1.1).1
        (complementVertex z.1.2.1.1).1
        (complementVertex z.1.2.2.1.1).1
        (complementVertex z.1.2.2.2.1).1

theorem openPolynomial_ne (hF : Johnson.TriangleFree F) :
    ∀ z : OpenIndex F, openPolynomial F z ≠ 0 := by
  intro z
  rcases z with z | z
  · exact collisionNumerator_complements_ne
      (fun h => z.2 (Subtype.ext h))
  · rcases z with z | z
    · exact collinearNumerator_complements_ne hF
        z.1.1.2 z.1.2.1.2 z.1.2.2.2
        (fun h => z.2.1 (Subtype.ext h))
        (fun h => z.2.2.1 (Subtype.ext h))
        (fun h => z.2.2.2 (Subtype.ext h))
    · exact concyclicNumerator_complements_ne hF
        z.1.1.2 z.1.2.1.2 z.1.2.2.1.2 z.1.2.2.2.2
        (fun h => z.2.1 (Subtype.ext h))
        (fun h => z.2.2.1 (Subtype.ext h))
        (fun h => z.2.2.2.1 (Subtype.ext h))
        (fun h => z.2.2.2.2.1 (Subtype.ext h))
        (fun h => z.2.2.2.2.2.1 (Subtype.ext h))
        (fun h => z.2.2.2.2.2.2 (Subtype.ext h))

/-- All finite geometric numerator conditions hold at a rational parameter
vector. -/
def Holds (t : Fin (2 * r) → ℚ) : Prop :=
  ∀ z : OpenIndex F, MvPolynomial.eval t (openPolynomial F z) ≠ 0

/-- The geometric part of a specialization witness, separated from the
square-class conditions on Johnson nonedges. -/
structure GeometricSpecialization (t : Fin (2 * r) → ℚ) : Prop where
  good : GoodParameters t
  formal_point_injective : Function.Injective (fun S : IndexedVertex F =>
    formalPoint (realParameters t) S.1)
  formal_collinear_ne : ∀ (S T U : IndexedVertex F),
    S ≠ T → S ≠ U → T ≠ U →
    CollinearDet (formalPoint (realParameters t) S.1)
      (formalPoint (realParameters t) T.1)
      (formalPoint (realParameters t) U.1) ≠ 0
  formal_concyclic_ne : ∀ (S T U V : IndexedVertex F),
    S ≠ T → S ≠ U → S ≠ V → T ≠ U → T ≠ V → U ≠ V →
    ConcyclicDet (formalPoint (realParameters t) S.1)
      (formalPoint (realParameters t) T.1)
      (formalPoint (realParameters t) U.1)
      (formalPoint (realParameters t) V.1) ≠ 0

namespace GeometricSpecialization

/-- Once the independent square-class argument supplies its one remaining
field, the geometric certificate extends verbatim to the complete finite
specialization witness. -/
def toSpecializationWitness {t : Fin (2 * r) → ℚ}
    (G : GeometricSpecialization F t)
    (hnonedge : ∀ (S T : IndexedVertex F), S ≠ T →
      ¬ Johnson.Adjacent S.1 T.1 →
      ∃ q : ℚ, sqDist (rationalPoint t S) (rationalPoint t T) = (q : ℝ) ∧
        ¬ IsSquare q) :
    SpecializationWitness F where
  t := t
  good := G.good
  formal_point_injective := G.formal_point_injective
  formal_collinear_ne := G.formal_collinear_ne
  formal_concyclic_ne := G.formal_concyclic_ne
  nonedge_nonsquare := hnonedge

end GeometricSpecialization

private theorem real_pole_ne_of_good {t : Fin (2 * r) → ℚ}
    (ht : GoodParameters t) (i : Fin (2 * r)) :
    1 - (t i : ℝ) ^ 2 ≠ 0 := by
  have hpos : (t i : ℝ) ≠ 1 := by
    exact_mod_cast (ht.avoids_poles i).1
  have hneg : (t i : ℝ) ≠ -1 := by
    exact_mod_cast (ht.avoids_poles i).2
  intro hzero
  have hfac : ((t i : ℝ) - 1) * ((t i : ℝ) + 1) = 0 := by
    nlinarith
  rcases mul_eq_zero.mp hfac with h | h
  · exact hpos (sub_eq_zero.mp h)
  · apply hneg
    linarith

private theorem eval_ne_zero_of_holds {t : Fin (2 * r) → ℚ}
    (h : Holds F t) (z : OpenIndex F) :
    evalHom (fun i => (t i : ℝ)) (openPolynomial F z) ≠ 0 := by
  rw [evalHom_rat_cast]
  exact_mod_cast h z

/-- Membership in the prescribed disjoint rational box, together with the
finite list of nonzero numerator conditions, supplies all pole, collision,
collinearity, and concyclicity fields of `SpecializationWitness`. -/
theorem geometricSpecialization_of_mem_box
    (t : Fin (2 * r) → ℚ)
    (hbox : ∀ i, GoodParameterBox.lower (2 * r) i < t i ∧
      t i < GoodParameterBox.upper (2 * r) i)
    (hholds : Holds F t) : GeometricSpecialization F t := by
  let hgood : GoodParameters t :=
    GoodParameterBox.goodParameters_of_mem_box t hbox
  have hpoles : ∀ i : Fin (2 * r), 1 - (t i : ℝ) ^ 2 ≠ 0 :=
    real_pole_ne_of_good hgood
  have ha : (fun i => aField (t i : ℝ)) = realParameters t := by
    funext i
    exact aField_rat_cast (t i)
  refine
    { good := hgood
      formal_point_injective := ?_
      formal_collinear_ne := ?_
      formal_concyclic_ne := ?_ }
  · intro S T hpoint
    by_contra hST
    let z : CollisionIndex F := ⟨(S, T), hST⟩
    have heval := eval_ne_zero_of_holds F hholds (Sum.inl z)
    change evalHom (fun i => (t i : ℝ))
      (collisionNumerator (complementVertex S.1).1
        (complementVertex T.1).1) ≠ 0 at heval
    rw [eval_collisionNumerator (fun i => (t i : ℝ))
      (complementVertex S.1).1 (complementVertex T.1).1
      (fun i _hi => hpoles i), ha] at heval
    change ForcedDegeneracies.monomialPoint (realParameters t)
      (complementVertex S.1).1 =
        ForcedDegeneracies.monomialPoint (realParameters t)
          (complementVertex T.1).1 at hpoint
    rw [hpoint] at heval
    simp [sqDist] at heval
  · intro S T U hST hSU hTU
    let z : LineIndex F := ⟨(S, T, U), ⟨hST, hSU, hTU⟩⟩
    have heval := eval_ne_zero_of_holds F hholds (Sum.inr (Sum.inl z))
    change evalHom (fun i => (t i : ℝ))
      (collinearNumerator (complementVertex S.1).1
        (complementVertex T.1).1 (complementVertex U.1).1) ≠ 0 at heval
    rw [eval_collinearNumerator (fun i => (t i : ℝ))
      (complementVertex S.1).1 (complementVertex T.1).1
      (complementVertex U.1).1 (fun i _hi => hpoles i), ha] at heval
    intro hzero
    change CollinearDet
      (ForcedDegeneracies.monomialPoint (realParameters t)
        (complementVertex S.1).1)
      (ForcedDegeneracies.monomialPoint (realParameters t)
        (complementVertex T.1).1)
      (ForcedDegeneracies.monomialPoint (realParameters t)
        (complementVertex U.1).1) = 0 at hzero
    exact heval (by rw [hzero]; ring)
  · intro S T U V hST hSU hSV hTU hTV hUV
    let z : CircleIndex F :=
      ⟨(S, T, U, V), ⟨hST, hSU, hSV, hTU, hTV, hUV⟩⟩
    have heval := eval_ne_zero_of_holds F hholds (Sum.inr (Sum.inr z))
    change evalHom (fun i => (t i : ℝ))
      (concyclicNumerator (complementVertex S.1).1
        (complementVertex T.1).1 (complementVertex U.1).1
        (complementVertex V.1).1) ≠ 0 at heval
    rw [eval_concyclicNumerator (fun i => (t i : ℝ))
      (complementVertex S.1).1 (complementVertex T.1).1
      (complementVertex U.1).1 (complementVertex V.1).1
      (fun i _hi => hpoles i), ha] at heval
    intro hzero
    change ConcyclicDet
      (ForcedDegeneracies.monomialPoint (realParameters t)
        (complementVertex S.1).1)
      (ForcedDegeneracies.monomialPoint (realParameters t)
        (complementVertex T.1).1)
      (ForcedDegeneracies.monomialPoint (realParameters t)
        (complementVertex U.1).1)
      (ForcedDegeneracies.monomialPoint (realParameters t)
        (complementVertex V.1).1) = 0 at hzero
    exact heval (by rw [hzero]; ring)

end

end Erdos130.FiniteOpenConditions
