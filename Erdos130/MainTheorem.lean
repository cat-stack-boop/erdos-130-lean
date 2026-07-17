import Erdos130.SpecializationExistence
import Erdos130.TopLevelConditional

/-!
# Unconditional resolution of Erdős Problem 130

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

/-- Strong resolution: one countably infinite planar set in full general
position, with a triangle-free integer-distance graph of exact countably
infinite chromatic number, finite components of unbounded chromatic number,
and clique number exactly two. -/
theorem erdos_problem_130_exact : ErdosProblem130ExactStatement :=
  erdos_problem_130_exact_of_specialization finite_specialization

/-- Headline resolution of Erdős Problem 130. -/
theorem erdos_problem_130 : ErdosProblem130Statement :=
  erdos_problem_130_of_specialization finite_specialization

end

end Erdos130
