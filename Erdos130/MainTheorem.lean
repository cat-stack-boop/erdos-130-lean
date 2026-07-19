import Erdos130.SpecializationExistence
import Erdos130.TopLevelConditional

/-!
# Strong partial result for the chromatic part of Erdős Problem 130

The finite simultaneous-specialization theorem is now supplied by the
original-parameter square-class, slicing, prime-specialization, and open-set
avoidance layers.  The final declarations below therefore have no hypotheses.
-/

namespace Erdos130

noncomputable section

/-- Every finite triangle-free Johnson family has a faithful rational
specialization in full general position, with precisely its Johnson edges at
rational distance. -/
theorem finite_specialization : FiniteSpecializationTheorem :=
  SpecializationExistence.finite_specialization

/-- Strong partial result: one countably infinite planar set in full general
position, with a triangle-free integer-distance
graph of exact countably infinite chromatic number, finite components of
unbounded chromatic number, and clique number exactly two. The clique
conclusion concerns this exhibited set and does not determine the global
clique-number extremum in Erdős Problem 130. -/
theorem erdos_problem_130_strong_partial :
    ErdosProblem130StrongPartialStatement :=
  erdos_problem_130_strong_partial_of_specialization finite_specialization

/-- Affirmative answer to the explicit infinite-chromatic subquestion of
Erdős Problem 130, with clique number two for the constructed witness. -/
theorem erdos_problem_130_partial : ErdosProblem130PartialStatement :=
  erdos_problem_130_partial_of_specialization finite_specialization

/-- Historical name for `erdos_problem_130_strong_partial`, retained for
compatibility with the original release. -/
theorem erdos_problem_130_exact : ErdosProblem130ExactStatement :=
  erdos_problem_130_strong_partial

/-- Historical name for `erdos_problem_130_partial`, retained for
compatibility with the original release. -/
theorem erdos_problem_130 : ErdosProblem130Statement :=
  erdos_problem_130_partial

end

end Erdos130
