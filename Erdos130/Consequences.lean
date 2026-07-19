import Erdos130.Definitions
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Finite.Basic

/-!
# Consequences of a block construction

Everything in this file is conditional on an explicit `BlockConstruction`.
There are no axioms and no existence assumption for such a construction.
-/

namespace Erdos130

theorem sqDist_comm (p q : Point) : sqDist p q = sqDist q p := by
  unfold sqDist
  rw [← neg_sub q.1 p.1, ← neg_sub q.2 p.2, neg_sq, neg_sq]

theorem euclideanDist_comm (p q : Point) :
    euclideanDist p q = euclideanDist q p := by
  rw [euclideanDist, euclideanDist, sqDist_comm]

theorem integerDistanceAdj_symm {p q : Point}
    (h : IntegerDistanceAdj p q) : IntegerDistanceAdj q p := by
  refine ⟨h.1.symm, ?_⟩
  obtain ⟨n, hn, hdist⟩ := h.2
  exact ⟨n, hn, by simpa [euclideanDist_comm] using hdist⟩

theorem finiteColorable_mono {A C : Set Point} {n : ℕ}
    (hAC : A ⊆ C) (hC : FiniteColorable C n) : FiniteColorable A n := by
  obtain ⟨c, hc⟩ := hC
  let inclusion : A → C := fun p => ⟨p.1, hAC p.2⟩
  refine ⟨fun p => c (inclusion p), ?_⟩
  intro p q hpq
  exact hc hpq

namespace BlockConstruction

theorem mem_points_of_mem_block (B : BlockConstruction) {k : ℕ} {p : Point}
    (hp : p ∈ B.block k) : p ∈ B.points := by
  obtain ⟨i, rfl⟩ := hp
  exact ⟨⟨k, i⟩, rfl⟩

theorem block_finite (B : BlockConstruction) (k : ℕ) : (B.block k).Finite := by
  exact Set.finite_range (B.point k)

theorem points_countable (B : BlockConstruction) : B.points.Countable := by
  exact Set.countable_range (fun z : BlockIndex B.size => B.point z.1 z.2)

theorem block_indices_eq_of_adj (B : BlockConstruction) {k l : ℕ}
    (i : Fin (B.size k)) (j : Fin (B.size l))
    (h : IntegerDistanceAdj (B.point k i) (B.point l j)) : k = l := by
  by_contra hkl
  exact B.no_cross_edges hkl i j h

theorem adjacent_mem_same_block (B : BlockConstruction) {k : ℕ} {p q : Point}
    (hp : p ∈ B.block k) (hq : q ∈ B.points)
    (hpq : IntegerDistanceAdj p q) : q ∈ B.block k := by
  obtain ⟨i, rfl⟩ := hp
  obtain ⟨⟨l, j⟩, rfl⟩ := hq
  have hkl : k = l := B.block_indices_eq_of_adj i j hpq
  subst l
  exact ⟨j, rfl⟩

theorem reachable_mem_same_block (B : BlockConstruction) {k : ℕ} {p q : Point}
    (hp : p ∈ B.block k) (hpq : ReachableWithin B.points p q) :
    q ∈ B.block k := by
  induction hpq with
  | refl => exact hp
  | tail hxy hyz ih =>
      exact B.adjacent_mem_same_block ih hyz.2.1 hyz.2.2

theorem component_subset_block (B : BlockConstruction) {k : ℕ} {p : Point}
    (hp : p ∈ B.block k) :
    ConnectedComponentWithin B.points p ⊆ B.block k := by
  intro q hq
  exact B.reachable_mem_same_block hp hq.2

theorem component_eq_block (B : BlockConstruction) {k : ℕ} {p : Point}
    (hp : p ∈ B.block k) :
    ConnectedComponentWithin B.points p = B.block k := by
  apply Set.Subset.antisymm (B.component_subset_block hp)
  intro q hq
  refine ⟨B.mem_points_of_mem_block hq, ?_⟩
  have hpath : ReachableWithin (B.block k) p q :=
    B.block_connected k hp hq
  exact hpath.mono (fun a b hab =>
    ⟨B.mem_points_of_mem_block hab.1,
      B.mem_points_of_mem_block hab.2.1, hab.2.2⟩)

theorem all_components_finite (B : BlockConstruction) :
    AllComponentsFinite B.points := by
  intro p hp
  obtain ⟨⟨k, i⟩, rfl⟩ := hp
  rw [B.component_eq_block (k := k) ⟨i, rfl⟩]
  exact B.block_finite k

theorem block_nonempty_of_not_colorable (B : BlockConstruction) {k n : ℕ}
    (hk : ¬FiniteColorable (B.block k) n) : (B.block k).Nonempty := by
  by_contra hempty
  apply hk
  refine ⟨fun p => (hempty ⟨p.1, p.2⟩).elim, ?_⟩
  intro p _q _hpq
  exact (hempty ⟨p.1, p.2⟩).elim

theorem component_chromatic_numbers_unbounded (B : BlockConstruction) :
    ∀ n : ℕ, ∃ p ∈ B.points,
      (ConnectedComponentWithin B.points p).Finite ∧
        ¬FiniteColorable (ConnectedComponentWithin B.points p) n := by
  intro n
  obtain ⟨k, hk⟩ := B.unbounded_chromatic n
  have hnonempty : (B.block k).Nonempty :=
    B.block_nonempty_of_not_colorable hk
  obtain ⟨p, hp⟩ := hnonempty
  refine ⟨p, B.mem_points_of_mem_block hp, ?_, ?_⟩
  · rw [B.component_eq_block hp]
    exact B.block_finite k
  · rw [B.component_eq_block hp]
    exact hk

theorem points_triangle_free (B : BlockConstruction) :
    TriangleFreeOn B.points := by
  intro p q r hp hq hr htriangle
  obtain ⟨⟨k, i⟩, rfl⟩ := hp
  obtain ⟨⟨l, j⟩, rfl⟩ := hq
  obtain ⟨⟨m, t⟩, rfl⟩ := hr
  have hkl : k = l := B.block_indices_eq_of_adj i j htriangle.1
  subst l
  have hkm : k = m := B.block_indices_eq_of_adj i t
    (integerDistanceAdj_symm htriangle.2.2)
  subst m
  exact B.block_triangle_free k ⟨i, rfl⟩ ⟨j, rfl⟩ ⟨t, rfl⟩ htriangle

theorem points_not_finite_colorable (B : BlockConstruction) (n : ℕ) :
    ¬FiniteColorable B.points n := by
  intro hcolor
  obtain ⟨k, hk⟩ := B.unbounded_chromatic n
  apply hk
  exact finiteColorable_mono
    (A := B.block k) (C := B.points)
    (fun {_p} hp => B.mem_points_of_mem_block (k := k) hp) hcolor

theorem points_nat_colorable (B : BlockConstruction) : NatColorable B.points := by
  letI : Countable B.points := B.points_countable.to_subtype
  obtain ⟨c, hc⟩ := Countable.exists_injective_nat B.points
  refine ⟨c, ?_⟩
  intro p q hpq hcolor
  have hpq' : p = q := hc hcolor
  exact hpq.1 (congrArg Subtype.val hpq')

theorem points_chromatic_exactly_aleph0 (B : BlockConstruction) :
    ChromaticExactlyAleph0 B.points := by
  exact ⟨B.points_nat_colorable, B.points_not_finite_colorable⟩

theorem points_infinite (B : BlockConstruction) : B.points.Infinite := by
  classical
  intro hfinite
  letI : Fintype B.points := hfinite.fintype
  let e : B.points ≃ Fin (Fintype.card B.points) := Fintype.equivFin B.points
  have hcolor : FiniteColorable B.points (Fintype.card B.points) := by
    refine ⟨e, ?_⟩
    intro p q hpq hsame
    have hpq' : p = q := e.injective hsame
    exact hpq.1 (congrArg Subtype.val hpq')
  exact B.points_not_finite_colorable (Fintype.card B.points) hcolor

theorem points_countably_infinite (B : BlockConstruction) :
    B.points.Countable ∧ B.points.Infinite :=
  ⟨B.points_countable, B.points_infinite⟩

theorem points_has_edge (B : BlockConstruction) : HasEdgeOn B.points := by
  by_contra hnoedge
  obtain ⟨k, hk⟩ := B.unbounded_chromatic 1
  apply hk
  refine ⟨fun _ => 0, ?_⟩
  intro p q hpq
  have hp : (p.1 : Point) ∈ B.points :=
    B.mem_points_of_mem_block p.2
  have hq : (q.1 : Point) ∈ B.points :=
    B.mem_points_of_mem_block q.2
  exact (hnoedge ⟨p.1, hp, q.1, hq, hpq⟩).elim

theorem points_clique_number_two (B : BlockConstruction) :
    CliqueNumberTwoOn B.points :=
  ⟨B.points_has_edge, B.points_triangle_free⟩

/-- The eight properties of the constructed witness, bundled for convenient
downstream use. -/
structure StrongConclusions (B : BlockConstruction) : Prop where
  full_general_position : FullGeneralPosition B.points
  countably_infinite : B.points.Countable ∧ B.points.Infinite
  triangle_free : TriangleFreeOn B.points
  has_edge : HasEdgeOn B.points
  no_finite_coloring : ∀ n : ℕ, ¬FiniteColorable B.points n
  countably_colorable : NatColorable B.points
  components_finite : AllComponentsFinite B.points
  component_chromatic_numbers_unbounded :
    ∀ n : ℕ, ∃ p ∈ B.points,
      (ConnectedComponentWithin B.points p).Finite ∧
        ¬FiniteColorable (ConnectedComponentWithin B.points p) n
  clique_number_two : CliqueNumberTwoOn B.points

theorem strong_conclusions (B : BlockConstruction) : StrongConclusions B where
  full_general_position := B.full_general_position
  countably_infinite := B.points_countably_infinite
  triangle_free := B.points_triangle_free
  has_edge := B.points_has_edge
  no_finite_coloring := B.points_not_finite_colorable
  countably_colorable := B.points_nat_colorable
  components_finite := B.all_components_finite
  component_chromatic_numbers_unbounded :=
    B.component_chromatic_numbers_unbounded
  clique_number_two := B.points_clique_number_two

end BlockConstruction

end Erdos130
