# Proof map

The Lean development follows the manuscript's main layers.

## 1. Statements and graph consequences

- `Erdos130/Definitions.lean` defines the geometric, graph-theoretic, and exact
  Erdős 130 statements.
- `Erdos130/Consequences.lean` derives countability, exact chromatic cardinal,
  finite components, triangle-freeness, and clique number two from a block
  construction.

## 2. Finite high-chromatic triangle-free seeds

- `Erdos130/Johnson.lean` develops the finite Johnson-graph framework.
- `Erdos130/SeedGraphs.lean` supplies triangle-free seeds with unbounded
  chromatic number.
- `Erdos130/CombinatorialBlocks.lean` packages the finite combinatorial
  components.

## 3. Faithful geometric realization

- `Erdos130/ProductModel.lean` defines the rational product parametrization.
- `Erdos130/ForcedDegeneracies.lean` handles collisions, collinearity, and
  generalized-circle degeneracies.
- `Erdos130/NonedgeNonsquare.lean`, `Erdos130/ActualTNonedge.lean`,
  `Erdos130/ActualTGenericEval.lean`, `Erdos130/CayleyAutomorphism.lean`, and
  `Erdos130/GlobalNumerator.lean` establish the nonedge square-class
  obstruction.
- `Erdos130/Scaling.lean` turns rational edge lengths into integer lengths
  without turning nonedges into edges.
- `Erdos130/FiniteRealization.lean` assembles the faithful finite realization.

## 4. Simultaneous specialization

- `Erdos130/Specialization.lean` and
  `Erdos130/SpecializationDense.lean` provide the one-variable arithmetic and
  density machinery.
- `Erdos130/SpecializationMultivariate.lean`,
  `Erdos130/FactorSpecialization.lean`, and
  `Erdos130/MultivariateSlice.lean` implement multivariate slicing and private
  prime specialization.
- `Erdos130/GoodParameterBox.lean`,
  `Erdos130/OpenConditionPolynomials.lean`,
  `Erdos130/FiniteOpenConditions.lean`,
  `Erdos130/FiniteNonedgeConditions.lean`,
  `Erdos130/FiniteNonedgeFactors.lean`,
  `Erdos130/ResidualFactors.lean`, and
  `Erdos130/ObstacleSystem.lean` package the finite open and square-class
  conditions.
- `Erdos130/SpecializationExistence.lean` proves the unconditional finite
  specialization theorem.

## 5. Countable assembly and final theorem

- `Erdos130/Placement.lean` and `Erdos130/PlacementBridge.lean` prove the
  generic translation step.
- `Erdos130/Assembly.lean`, `Erdos130/GeometricBlocksCore.lean`, and
  `Erdos130/ConstructionBridge.lean` assemble the finite blocks into one
  countable set.
- `Erdos130/TopLevelConditional.lean` derives the exact final statement from
  finite specialization.
- `Erdos130/MainTheorem.lean` removes the last hypothesis and exposes the
  three public declarations.
