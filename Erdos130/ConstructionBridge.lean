import Erdos130.CombinatorialBlocks
import Erdos130.FiniteRealization

/-!
# From finite specialization witnesses to the infinite construction

This deterministic bridge contains no arithmetic.  Once every finite
triangle-free Johnson family has a simultaneous specialization witness, the
already verified scaling and assembly layers give the requested single
countable point set.
-/

namespace Erdos130.ConstructionBridge

open Erdos130.Johnson
open Erdos130.FiniteRealization

noncomputable section

/-- The exact finite witness theorem implies the finite faithful-realization
interface consumed by the combinatorial block construction. -/
theorem faithfulFiniteRealization_of_specialization
    (h : ∀ (r : ℕ) (F : Family r), TriangleFree F →
      Nonempty (SpecializationWitness F)) :
    CombinatorialBlocks.FaithfulFiniteRealization := by
  intro r F hF
  obtain ⟨W⟩ := h r F hF
  exact ⟨W.toRationalConfig⟩

/-- Conditional form of the final theorem, with the sole remaining input
made explicit. -/
theorem strongConclusions_of_specialization
    (h : ∀ (r : ℕ) (F : Family r), TriangleFree F →
      Nonempty (SpecializationWitness F)) :
    BlockConstruction.StrongConclusions
      (CombinatorialBlocks.blockConstruction
        (faithfulFiniteRealization_of_specialization h)) :=
  CombinatorialBlocks.strongConclusions_of_faithful
    (faithfulFiniteRealization_of_specialization h)

end

end Erdos130.ConstructionBridge
