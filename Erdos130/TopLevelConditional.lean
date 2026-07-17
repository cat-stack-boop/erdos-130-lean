import Erdos130.ConstructionBridge

/-!
# Final theorem packaging

This module contains the last deterministic implication in the development.
Its sole hypothesis is the simultaneous finite-specialization theorem.  Once
that theorem is supplied, the two declarations below become the bodies of the
unconditional entry-point theorems without any further geometry, arithmetic,
or graph theory.
-/

namespace Erdos130

noncomputable section

/-- The one remaining finite input, named so the unconditional entry point can
be wired without duplicating its quantified type. -/
def FiniteSpecializationTheorem : Prop :=
  ∀ (r : ℕ) (F : Johnson.Family r), Johnson.TriangleFree F →
    Nonempty (FiniteRealization.SpecializationWitness F)

/-- The full eight-condition statement requested in the problem, including
the exact countable chromatic cardinal and clique number two. -/
def ErdosProblem130ExactStatement : Prop :=
  ∃ A : Set Point,
    FullGeneralPosition A ∧
    A.Countable ∧ A.Infinite ∧
    TriangleFreeOn A ∧
    HasEdgeOn A ∧
    ChromaticExactlyAleph0 A ∧
    AllComponentsFinite A ∧
    (∀ n : ℕ, ∃ p ∈ A,
      (ConnectedComponentWithin A p).Finite ∧
        ¬FiniteColorable (ConnectedComponentWithin A p) n) ∧
    CliqueNumberTwoOn A

/-- The headline form of Erdős Problem 130. -/
def ErdosProblem130Statement : Prop :=
  ∃ A : Set Point,
    FullGeneralPosition A ∧
    A.Countable ∧ A.Infinite ∧
    ChromaticExactlyAleph0 A ∧
    CliqueNumberTwoOn A

/-- The exact theorem conditional only on simultaneous specialization of each
finite triangle-free Johnson family. -/
theorem erdos_problem_130_exact_of_specialization
    (h : FiniteSpecializationTheorem) :
    ErdosProblem130ExactStatement := by
  let hfaith : CombinatorialBlocks.FaithfulFiniteRealization :=
    ConstructionBridge.faithfulFiniteRealization_of_specialization h
  let B : BlockConstruction := CombinatorialBlocks.blockConstruction hfaith
  have hstrong : BlockConstruction.StrongConclusions B := by
    dsimp [B, hfaith]
    exact ConstructionBridge.strongConclusions_of_specialization h
  refine ⟨B.points,
    hstrong.full_general_position,
    hstrong.countably_infinite.1,
    hstrong.countably_infinite.2,
    hstrong.triangle_free,
    hstrong.has_edge,
    ⟨hstrong.countably_colorable, hstrong.no_finite_coloring⟩,
    hstrong.components_finite,
    hstrong.component_chromatic_numbers_unbounded,
    hstrong.clique_number_two⟩

/-- The headline theorem follows by forgetting the finite-component data from
the exact result. -/
theorem erdos_problem_130_of_specialization
    (h : FiniteSpecializationTheorem) : ErdosProblem130Statement := by
  obtain ⟨A, hgp, hcount, hinf, _htri, _hedge, hchrom,
    _hcomponents, _hunbounded, hclique⟩ :=
      erdos_problem_130_exact_of_specialization h
  exact ⟨A, hgp, hcount, hinf, hchrom, hclique⟩

end

end Erdos130
