import Mathlib.Data.Fin.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Set.Countable
import Mathlib.Logic.Relation

/-!
# Definitions for Erdős Problem 130

This file contains the exact geometric and graph-theoretic predicates used by
the consequence layer.  It deliberately does not assert that a construction
exists.
-/

namespace Erdos130

/-- Cartesian coordinates for the Euclidean plane.  We define the Euclidean
distance explicitly below and never use the product type's default metric. -/
abbrev Point := ℝ × ℝ

/-- The first Cartesian coordinate of a point. -/
abbrev xCoord (p : Point) : ℝ := p.1

/-- The second Cartesian coordinate of a point. -/
abbrev yCoord (p : Point) : ℝ := p.2

/-- Squared Euclidean distance in Cartesian coordinates. -/
def sqDist (p q : Point) : ℝ :=
  (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

/-- Genuine Euclidean distance, defined independently of the product metric. -/
noncomputable def euclideanDist (p q : Point) : ℝ := Real.sqrt (sqDist p q)

/-- Two different points are adjacent exactly when their Euclidean distance is
a positive integer. -/
def IntegerDistanceAdj (p q : Point) : Prop :=
  p ≠ q ∧ ∃ n : ℕ, 0 < n ∧ euclideanDist p q = (n : ℝ)

/-- The usual signed-area determinant for three planar points. -/
def CollinearDet (p q r : Point) : ℝ :=
  (xCoord q - xCoord p) * (yCoord r - yCoord p) -
    (yCoord q - yCoord p) * (xCoord r - xCoord p)

/-- Collinearity, expressed by an exact determinant identity. -/
def Collinear (p q r : Point) : Prop := CollinearDet p q r = 0

/-- The translated circle determinant for four planar points.

Its vanishing says that the four points lie on a generalized circle (a circle
or a line).  In the presence of `NoThreeCollinear`, this is exactly ordinary
concyclicity for four distinct points.
-/
def ConcyclicDet (p q r s : Point) : ℝ :=
  let ax := xCoord q - xCoord p
  let ay := yCoord q - yCoord p
  let bx := xCoord r - xCoord p
  let by' := yCoord r - yCoord p
  let cx := xCoord s - xCoord p
  let cy := yCoord s - yCoord p
  let a2 := ax ^ 2 + ay ^ 2
  let b2 := bx ^ 2 + by' ^ 2
  let c2 := cx ^ 2 + cy ^ 2
  ax * (by' * c2 - b2 * cy) - ay * (bx * c2 - b2 * cx) +
    a2 * (bx * cy - by' * cx)

/-- Concyclicity as the vanishing of the exact translated circle determinant. -/
def Concyclic (p q r s : Point) : Prop := ConcyclicDet p q r s = 0

/-- Three points are pairwise distinct. -/
def PairwiseDistinct3 (p q r : Point) : Prop :=
  p ≠ q ∧ p ≠ r ∧ q ≠ r

/-- Four points are pairwise distinct. -/
def PairwiseDistinct4 (p q r s : Point) : Prop :=
  p ≠ q ∧ p ≠ r ∧ p ≠ s ∧ q ≠ r ∧ q ≠ s ∧ r ≠ s

/-- No three distinct members of `A` are collinear. -/
def NoThreeCollinear (A : Set Point) : Prop :=
  ∀ ⦃p q r : Point⦄, p ∈ A → q ∈ A → r ∈ A →
    PairwiseDistinct3 p q r → ¬Collinear p q r

/-- No four distinct members of `A` are concyclic. -/
def NoFourConcyclic (A : Set Point) : Prop :=
  ∀ ⦃p q r s : Point⦄, p ∈ A → q ∈ A → r ∈ A → s ∈ A →
    PairwiseDistinct4 p q r s → ¬Concyclic p q r s

/-- Full general position in the plane. -/
def FullGeneralPosition (A : Set Point) : Prop :=
  NoThreeCollinear A ∧ NoFourConcyclic A

/-- A coloring of the vertices in `A` is proper for integer-distance edges. -/
def ProperColoringOn (A : Set Point) {Color : Type*} (c : A → Color) : Prop :=
  ∀ ⦃p q : A⦄, IntegerDistanceAdj p.1 q.1 → c p ≠ c q

/-- `A` admits a proper coloring with the finite palette `Fin n`. -/
def FiniteColorable (A : Set Point) (n : ℕ) : Prop :=
  ∃ c : A → Fin n, ProperColoringOn A c

/-- `A` admits a proper coloring by natural numbers. -/
def NatColorable (A : Set Point) : Prop :=
  ∃ c : A → ℕ, ProperColoringOn A c

/-- Exact countably infinite chromatic cardinal, expressed without choosing a
particular cardinal-valued definition of chromatic number. -/
def ChromaticExactlyAleph0 (A : Set Point) : Prop :=
  NatColorable A ∧ ∀ n : ℕ, ¬FiniteColorable A n

/-- There is no integer-distance triangle with all three vertices in `A`. -/
def TriangleFreeOn (A : Set Point) : Prop :=
  ∀ ⦃p q r : Point⦄, p ∈ A → q ∈ A → r ∈ A →
    ¬(IntegerDistanceAdj p q ∧ IntegerDistanceAdj q r ∧ IntegerDistanceAdj r p)

/-- `A` contains an integer-distance edge. -/
def HasEdgeOn (A : Set Point) : Prop :=
  ∃ p ∈ A, ∃ q ∈ A, IntegerDistanceAdj p q

/-- An exact logical formulation of clique number two: an edge exists, but no
three vertices form a clique. -/
def CliqueNumberTwoOn (A : Set Point) : Prop :=
  HasEdgeOn A ∧ TriangleFreeOn A

/-- The edge relation restricted to a vertex set. -/
def EdgeWithin (A : Set Point) (p q : Point) : Prop :=
  p ∈ A ∧ q ∈ A ∧ IntegerDistanceAdj p q

/-- Reachability by a finite integer-distance path staying inside `A`. -/
def ReachableWithin (A : Set Point) (p q : Point) : Prop :=
  Relation.ReflTransGen (EdgeWithin A) p q

/-- Graph-theoretic connectedness of the integer-distance graph induced on `A`. -/
def ConnectedOn (A : Set Point) : Prop :=
  ∀ ⦃p q : Point⦄, p ∈ A → q ∈ A → ReachableWithin A p q

/-- The connected component of `p` in the graph induced on `A`. -/
def ConnectedComponentWithin (A : Set Point) (p : Point) : Set Point :=
  {q | q ∈ A ∧ ReachableWithin A p q}

/-- Every connected component of the induced graph is finite. -/
def AllComponentsFinite (A : Set Point) : Prop :=
  ∀ ⦃p : Point⦄, p ∈ A → (ConnectedComponentWithin A p).Finite

/-- The dependent index type for a countable sequence of finite blocks. -/
abbrev BlockIndex (size : ℕ → ℕ) := Σ k : ℕ, Fin (size k)

/-- Data sufficient for the final consequence argument.

The fields say that the point set is a countable union of finite, connected,
triangle-free induced blocks; different blocks have no integer-distance edges;
the whole union is in full general position; and the finite coloring demands of
the blocks are unbounded.  No existence assertion is made here.
-/
structure BlockConstruction where
  size : ℕ → ℕ
  point : (k : ℕ) → Fin (size k) → Point
  point_injective :
    Function.Injective (fun z : BlockIndex size => point z.1 z.2)
  full_general_position :
    FullGeneralPosition (Set.range (fun z : BlockIndex size => point z.1 z.2))
  block_triangle_free :
    ∀ k : ℕ, TriangleFreeOn (Set.range (point k))
  block_connected :
    ∀ k : ℕ, ConnectedOn (Set.range (point k))
  no_cross_edges :
    ∀ ⦃k l : ℕ⦄, k ≠ l → ∀ (i : Fin (size k)) (j : Fin (size l)),
      ¬IntegerDistanceAdj (point k i) (point l j)
  unbounded_chromatic :
    ∀ n : ℕ, ∃ k : ℕ, ¬FiniteColorable (Set.range (point k)) n

namespace BlockConstruction

/-- The finite point set in block `k`. -/
def block (B : BlockConstruction) (k : ℕ) : Set Point :=
  Set.range (B.point k)

/-- The union of all blocks. -/
def points (B : BlockConstruction) : Set Point :=
  Set.range (fun z : BlockIndex B.size => B.point z.1 z.2)

end BlockConstruction

end Erdos130
