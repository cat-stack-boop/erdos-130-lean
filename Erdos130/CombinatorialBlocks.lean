import Erdos130.SeedGraphs
import Erdos130.GeometricBlocksCore

/-!
# From Johnson seeds to finite geometric blocks

This file makes the combinatorial choices once and for all and packages the
precise interface needed by `Assembly.RawBlocks`.  The only remaining input is
the faithful finite-realization theorem, represented below as a proposition
rather than an axiom.
-/

namespace Erdos130.CombinatorialBlocks

open Erdos130.Johnson
open Erdos130.SeedGraphs

noncomputable section

/-- A selected connected triangle-free Johnson family whose chromatic number
is greater than `k`. -/
structure SeedData (k : ℕ) where
  rank : ℕ
  family : Family rank
  connected : Connected family
  triangleFree : TriangleFree family
  notColorable : ¬Johnson.FiniteColorable family k

theorem seedData_exists (k : ℕ) : Nonempty (SeedData k) := by
  obtain ⟨r, F, hconn, htri, hcolor⟩ := seedExists_all k
  exact ⟨⟨r, F, hconn, htri, hcolor⟩⟩

noncomputable def seed (k : ℕ) : SeedData k :=
  Classical.choice (seedData_exists k)

/-- The selected combinatorial seed sequence in the format consumed by the
geometric transport layer. -/
noncomputable def seedSequence : GeometricBlocksCore.SeedSequence where
  rank := fun k => (seed k).rank
  family := fun k => (seed k).family
  connected := fun k => (seed k).connected
  triangleFree := fun k => (seed k).triangleFree
  notColorable := fun k => (seed k).notColorable

/-- The exact finite-realization statement still required by the geometric
part of the proof.  A witness is a rational configuration on every
triangle-free induced Johnson family, with adjacency exactly Johnson
adjacency. -/
def FaithfulFiniteRealization : Prop :=
  ∀ (r : ℕ) (F : Family r), TriangleFree F →
    Nonempty (Scaling.RationalConfig
      {S : Vertex r // S ∈ F}
      (fun S T => Adjacent S.1 T.1))

theorem faithfulRealizations_of (h : FaithfulFiniteRealization) :
    seedSequence.FaithfulRealizations := by
  intro k
  exact h (seed k).rank (seed k).family (seed k).triangleFree

/-- The finite raw blocks obtained once the arithmetic finite-realization
theorem is supplied. -/
noncomputable def rawBlocks (h : FaithfulFiniteRealization) : Assembly.RawBlocks :=
  seedSequence.rawBlocks (faithfulRealizations_of h)

/-- The assembled point set and its finite block partition. -/
noncomputable def blockConstruction (h : FaithfulFiniteRealization) :
    BlockConstruction :=
  seedSequence.blockConstruction (faithfulRealizations_of h)

theorem strongConclusions_of_faithful (h : FaithfulFiniteRealization) :
    BlockConstruction.StrongConclusions (blockConstruction h) :=
  seedSequence.strong_conclusions (faithfulRealizations_of h)

end

end Erdos130.CombinatorialBlocks
