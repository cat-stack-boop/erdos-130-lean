import Erdos130.PlacementBridge
import Mathlib.Data.Set.Finite.Lattice

/-!
# Countable assembly of finite blocks

This module turns any countable sequence of finite configurations with the
required internal graph properties into one `BlockConstruction`.  The only
geometric input is `Placement.genericPlacement`; translations are selected by
strong recursion, and every finite stage is proved to remain in full general
position with no cross-block integer-distance edge.
-/

namespace Erdos130.Assembly

open Set
open Erdos130.Placement

noncomputable section

/-- Finite blocks before they are separated by translations. -/
structure RawBlocks where
  size : ℕ → ℕ
  point : (k : ℕ) → Fin (size k) → Erdos130.Point
  point_injective : ∀ k, Function.Injective (point k)
  full_general_position :
    ∀ k, Erdos130.FullGeneralPosition (Set.range (point k))
  triangle_free : ∀ k, Erdos130.TriangleFreeOn (Set.range (point k))
  connected : ∀ k, Erdos130.ConnectedOn (Set.range (point k))
  unbounded_chromatic :
    ∀ n : ℕ, ∃ k : ℕ, ¬Erdos130.FiniteColorable (Set.range (point k)) n

namespace RawBlocks

def block (R : RawBlocks) (k : ℕ) : Set Erdos130.Point := Set.range (R.point k)

theorem block_finite (R : RawBlocks) (k : ℕ) : (R.block k).Finite :=
  Set.finite_range (R.point k)

theorem block_placement_gp (R : RawBlocks) (k : ℕ) :
    Placement.FullGeneralPosition (R.block k) :=
  (Placement.fullGeneralPosition_iff_main (R.block k)).2
    (R.full_general_position k)

end RawBlocks

/-- A total choice function for the placement lemma.  Outside its hypotheses
it returns the origin; the recursive construction below proves that the good
branch is always taken. -/
noncomputable def pickTranslation (P C : Set Erdos130.Point) : Erdos130.Point :=
  by
  classical
  exact if h : P.Finite ∧ C.Finite ∧
      Placement.FullGeneralPosition P ∧ Placement.FullGeneralPosition C then
    Classical.choose (Placement.genericPlacement h.1 h.2.1 h.2.2.1 h.2.2.2)
  else (0, 0)

theorem pickTranslation_spec {P C : Set Erdos130.Point}
    (hP : P.Finite) (hC : C.Finite)
    (hgpP : Placement.FullGeneralPosition P)
    (hgpC : Placement.FullGeneralPosition C) :
    Placement.FullGeneralPosition
        (P ∪ Placement.translateSet (pickTranslation P C) C) ∧
      Disjoint P (Placement.translateSet (pickTranslation P C) C) ∧
      ∀ p ∈ P, ∀ c ∈ C,
        ¬Placement.PositiveIntegerDistance p
          (Placement.translate (pickTranslation P C) c) := by
  let h := And.intro hP (And.intro hC (And.intro hgpP hgpC))
  simpa [pickTranslation, h] using
    (Classical.choose_spec
      (Placement.genericPlacement hP hC hgpP hgpC))

namespace RawBlocks

/-- The already placed points, expressed using the recursive approximations
available at a strong-recursion step. -/
def priorFrom (R : RawBlocks) (k : ℕ)
    (prev : ∀ m : ℕ, m < k → Erdos130.Point) : Set Erdos130.Point :=
  {p | ∃ m : ℕ, ∃ h : m < k,
    p ∈ Placement.translateSet (prev m h) (R.block m)}

/-- Translation of block `k`, selected from all translations at smaller
indices by strong recursion. -/
noncomputable def translation (R : RawBlocks) : ℕ → Erdos130.Point :=
  Nat.strongRec (fun k prev =>
    pickTranslation (priorFrom R k prev) (R.block k))

def placedBlock (R : RawBlocks) (k : ℕ) : Set Erdos130.Point :=
  Placement.translateSet (translation R k) (R.block k)

def stagePoints (R : RawBlocks) (k : ℕ) : Set Erdos130.Point :=
  {p | ∃ m : ℕ, m < k ∧ p ∈ R.placedBlock m}

theorem priorFrom_translation (R : RawBlocks) (k : ℕ) :
    priorFrom R k (fun m _ => translation R m) = R.stagePoints k := by
  ext p
  simp [priorFrom, stagePoints, placedBlock]

theorem translation_eq_pickTranslation (R : RawBlocks) (k : ℕ) :
    translation R k = pickTranslation (R.stagePoints k) (R.block k) := by
  rw [translation, Nat.strongRec_eq]
  congr 1
  exact priorFrom_translation R k

theorem placedBlock_eq (R : RawBlocks) (k : ℕ) :
    R.placedBlock k =
      Placement.translateSet (pickTranslation (R.stagePoints k) (R.block k))
        (R.block k) := by
  rw [placedBlock, translation_eq_pickTranslation]

theorem stage_zero (R : RawBlocks) : R.stagePoints 0 = ∅ := by
  ext p
  simp [stagePoints]

theorem stage_succ (R : RawBlocks) (k : ℕ) :
    R.stagePoints (k + 1) = R.stagePoints k ∪ R.placedBlock k := by
  ext p
  constructor
  · rintro ⟨m, hm, hp⟩
    have hmk : m ≤ k := Nat.lt_succ_iff.mp (by simpa using hm)
    rcases Nat.lt_or_eq_of_le hmk with hmk | rfl
    · exact Or.inl ⟨m, hmk, hp⟩
    · exact Or.inr hp
  · intro hp
    rcases hp with hp | hp
    · obtain ⟨m, hm, hp⟩ := hp
      exact ⟨m, Nat.lt_succ_of_lt hm, hp⟩
    · exact ⟨k, by omega, hp⟩

theorem placedBlock_finite (R : RawBlocks) (k : ℕ) :
    (R.placedBlock k).Finite :=
  (R.block_finite k).image _

theorem stage_finite (R : RawBlocks) : ∀ k, (R.stagePoints k).Finite := by
  intro k
  induction k with
  | zero => rw [R.stage_zero]; exact Set.finite_empty
  | succ k ih =>
      rw [R.stage_succ]
      exact ih.union (R.placedBlock_finite k)

theorem stage_placement_gp (R : RawBlocks) :
    ∀ k, Placement.FullGeneralPosition (R.stagePoints k) := by
  intro k
  induction k with
  | zero =>
      rw [R.stage_zero]
      constructor <;> simp
  | succ k ih =>
      have hspec := pickTranslation_spec
        (R.stage_finite k) (R.block_finite k) ih (R.block_placement_gp k)
      rw [R.stage_succ, R.placedBlock_eq]
      exact hspec.1

theorem new_disjoint_prior (R : RawBlocks) (k : ℕ) :
    Disjoint (R.stagePoints k) (R.placedBlock k) := by
  have hspec := pickTranslation_spec
    (R.stage_finite k) (R.block_finite k) (R.stage_placement_gp k)
      (R.block_placement_gp k)
  rw [R.placedBlock_eq]
  exact hspec.2.1

theorem new_cross_nonintegral (R : RawBlocks) (k : ℕ) :
    ∀ p ∈ R.stagePoints k, ∀ c ∈ R.block k,
      ¬Placement.PositiveIntegerDistance p
        (Placement.translate (translation R k) c) := by
  have hspec := pickTranslation_spec
    (R.stage_finite k) (R.block_finite k) (R.stage_placement_gp k)
      (R.block_placement_gp k)
  rw [translation_eq_pickTranslation]
  exact hspec.2.2

theorem mem_stage_of_mem_placedBlock (R : RawBlocks) {m k : ℕ}
    (hmk : m < k) {p : Erdos130.Point} (hp : p ∈ R.placedBlock m) :
    p ∈ R.stagePoints k :=
  ⟨m, hmk, hp⟩

theorem sqDist_translate (t p q : Erdos130.Point) :
    Erdos130.sqDist (Placement.translate t p) (Placement.translate t q) =
      Erdos130.sqDist p q := by
  simp [Erdos130.sqDist, Placement.translate, Placement.add]

theorem integerDistanceAdj_translate_iff (t p q : Erdos130.Point) :
    Erdos130.IntegerDistanceAdj (Placement.translate t p)
        (Placement.translate t q) ↔ Erdos130.IntegerDistanceAdj p q := by
  rw [Placement.integerDistanceAdj_iff_sqDist,
    Placement.integerDistanceAdj_iff_sqDist]
  constructor
  · rintro ⟨hpq, n, hn, hsq⟩
    refine ⟨fun h => hpq (congrArg (Placement.translate t) h), n, hn, ?_⟩
    simpa [sqDist_translate] using hsq
  · rintro ⟨hpq, n, hn, hsq⟩
    refine ⟨fun h => hpq (Placement.translate_injective t h), n, hn, ?_⟩
    simpa [sqDist_translate] using hsq

def placedPoint (R : RawBlocks) (k : ℕ) (i : Fin (R.size k)) :
    Erdos130.Point :=
  Placement.translate (translation R k) (R.point k i)

theorem placedBlock_eq_range (R : RawBlocks) (k : ℕ) :
    R.placedBlock k = Set.range (R.placedPoint k) := by
  ext p
  constructor
  · rintro ⟨q, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨R.point k i, ⟨i, rfl⟩, rfl⟩

theorem placedPoint_mem_placedBlock (R : RawBlocks) (k : ℕ)
    (i : Fin (R.size k)) : R.placedPoint k i ∈ R.placedBlock k := by
  rw [R.placedBlock_eq_range]
  exact ⟨i, rfl⟩

theorem placedPoint_injective (R : RawBlocks) (k : ℕ) :
    Function.Injective (R.placedPoint k) := by
  intro i j hij
  apply R.point_injective k
  exact Placement.translate_injective (translation R k) hij

theorem placedBlock_triangle_free (R : RawBlocks) (k : ℕ) :
    Erdos130.TriangleFreeOn (Set.range (R.placedPoint k)) := by
  intro p q r hp hq hr htri
  obtain ⟨i, rfl⟩ := hp
  obtain ⟨j, rfl⟩ := hq
  obtain ⟨l, rfl⟩ := hr
  apply R.triangle_free k ⟨i, rfl⟩ ⟨j, rfl⟩ ⟨l, rfl⟩
  exact ⟨
    (integerDistanceAdj_translate_iff _ _ _).1 htri.1,
    (integerDistanceAdj_translate_iff _ _ _).1 htri.2.1,
    (integerDistanceAdj_translate_iff _ _ _).1 htri.2.2⟩

theorem reachable_translate {A : Set Erdos130.Point} (t : Erdos130.Point)
    {p q : Erdos130.Point} (h : Erdos130.ReachableWithin A p q) :
    Erdos130.ReachableWithin (Placement.translateSet t A)
      (Placement.translate t p) (Placement.translate t q) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail x y hpx hxy ih =>
      exact ih.tail ⟨
        ⟨x, hxy.1, rfl⟩,
        ⟨y, hxy.2.1, rfl⟩,
        (integerDistanceAdj_translate_iff t x y).2 hxy.2.2⟩

theorem placedBlock_connected (R : RawBlocks) (k : ℕ) :
    Erdos130.ConnectedOn (Set.range (R.placedPoint k)) := by
  intro p q hp hq
  obtain ⟨i, rfl⟩ := hp
  obtain ⟨j, rfl⟩ := hq
  rw [← R.placedBlock_eq_range]
  exact reachable_translate (translation R k)
    (R.connected k ⟨i, rfl⟩ ⟨j, rfl⟩)

theorem not_colorable_placed_of_not_colorable_raw (R : RawBlocks)
    {k n : ℕ} (hraw : ¬Erdos130.FiniteColorable (R.block k) n) :
    ¬Erdos130.FiniteColorable (Set.range (R.placedPoint k)) n := by
  intro hplaced
  obtain ⟨c, hc⟩ := hplaced
  apply hraw
  let liftPoint : R.block k → Set.range (R.placedPoint k) := fun p =>
    ⟨Placement.translate (translation R k) p.1, by
      obtain ⟨i, hi⟩ := p.2
      exact ⟨i, by simp [placedPoint, hi]⟩⟩
  refine ⟨fun p => c (liftPoint p), ?_⟩
  intro p q hpq hsame
  have hadj : Erdos130.IntegerDistanceAdj (liftPoint p).1 (liftPoint q).1 := by
    simpa [liftPoint] using
      ((integerDistanceAdj_translate_iff (translation R k) p.1 q.1).2 hpq)
  exact (hc hadj) hsame

theorem placed_unbounded_chromatic (R : RawBlocks) :
    ∀ n : ℕ, ∃ k : ℕ,
      ¬Erdos130.FiniteColorable (Set.range (R.placedPoint k)) n := by
  intro n
  obtain ⟨k, hk⟩ := R.unbounded_chromatic n
  exact ⟨k, R.not_colorable_placed_of_not_colorable_raw hk⟩

def allPoints (R : RawBlocks) : Set Erdos130.Point :=
  Set.range (fun z : Erdos130.BlockIndex R.size => R.placedPoint z.1 z.2)

theorem mem_allPoints_iff (R : RawBlocks) {p : Erdos130.Point} :
    p ∈ R.allPoints ↔ ∃ k : ℕ, p ∈ R.placedBlock k := by
  constructor
  · rintro ⟨⟨k, i⟩, rfl⟩
    exact ⟨k, R.placedPoint_mem_placedBlock k i⟩
  · rintro ⟨k, hp⟩
    rw [R.placedBlock_eq_range] at hp
    obtain ⟨i, rfl⟩ := hp
    exact ⟨⟨k, i⟩, rfl⟩

theorem mem_stage_succ_of_mem_placedBlock (R : RawBlocks) {k : ℕ}
    {p : Erdos130.Point} (hp : p ∈ R.placedBlock k) :
    p ∈ R.stagePoints (k + 1) :=
  ⟨k, by omega, hp⟩

theorem allPoints_main_gp (R : RawBlocks) :
    Erdos130.FullGeneralPosition R.allPoints := by
  constructor
  · intro p q r hp hq hr hdistinct hcol
    obtain ⟨kp, hkp⟩ := (R.mem_allPoints_iff).1 hp
    obtain ⟨kq, hkq⟩ := (R.mem_allPoints_iff).1 hq
    obtain ⟨kr, hkr⟩ := (R.mem_allPoints_iff).1 hr
    let N := max (max kp kq) kr + 1
    have hpN : p ∈ R.stagePoints N :=
      ⟨kp, by dsimp [N]; omega, hkp⟩
    have hqN : q ∈ R.stagePoints N :=
      ⟨kq, by dsimp [N]; omega, hkq⟩
    have hrN : r ∈ R.stagePoints N :=
      ⟨kr, by dsimp [N]; omega, hkr⟩
    have hmain := (Placement.fullGeneralPosition_iff_main (R.stagePoints N)).1
      (R.stage_placement_gp N)
    exact hmain.1 hpN hqN hrN hdistinct hcol
  · intro p q r s hp hq hr hs hdistinct hcircle
    obtain ⟨kp, hkp⟩ := (R.mem_allPoints_iff).1 hp
    obtain ⟨kq, hkq⟩ := (R.mem_allPoints_iff).1 hq
    obtain ⟨kr, hkr⟩ := (R.mem_allPoints_iff).1 hr
    obtain ⟨ks, hks⟩ := (R.mem_allPoints_iff).1 hs
    let N := max (max kp kq) (max kr ks) + 1
    have hpN : p ∈ R.stagePoints N :=
      ⟨kp, by dsimp [N]; omega, hkp⟩
    have hqN : q ∈ R.stagePoints N :=
      ⟨kq, by dsimp [N]; omega, hkq⟩
    have hrN : r ∈ R.stagePoints N :=
      ⟨kr, by dsimp [N]; omega, hkr⟩
    have hsN : s ∈ R.stagePoints N :=
      ⟨ks, by dsimp [N]; omega, hks⟩
    have hmain := (Placement.fullGeneralPosition_iff_main (R.stagePoints N)).1
      (R.stage_placement_gp N)
    exact hmain.2 hpN hqN hrN hsN hdistinct hcircle

theorem placedPoint_global_injective (R : RawBlocks) :
    Function.Injective
      (fun z : Erdos130.BlockIndex R.size => R.placedPoint z.1 z.2) := by
  rintro ⟨k, i⟩ ⟨l, j⟩ hpoint
  change R.placedPoint k i = R.placedPoint l j at hpoint
  by_cases hkl : k = l
  · subst l
    have hij : i = j := R.placedPoint_injective k hpoint
    subst j
    rfl
  · rcases Nat.lt_or_gt_of_ne hkl with hkl | hlk
    · have hold : R.placedPoint k i ∈ R.stagePoints l :=
        R.mem_stage_of_mem_placedBlock hkl (R.placedPoint_mem_placedBlock k i)
      have hnew : R.placedPoint k i ∈ R.placedBlock l := by
        rw [hpoint]
        exact R.placedPoint_mem_placedBlock l j
      exact ((Set.disjoint_left.1 (R.new_disjoint_prior l)) hold hnew).elim
    · have hold : R.placedPoint l j ∈ R.stagePoints k :=
        R.mem_stage_of_mem_placedBlock hlk (R.placedPoint_mem_placedBlock l j)
      have hnew : R.placedPoint l j ∈ R.placedBlock k := by
        rw [← hpoint]
        exact R.placedPoint_mem_placedBlock k i
      exact ((Set.disjoint_left.1 (R.new_disjoint_prior k)) hold hnew).elim

theorem no_cross_edges (R : RawBlocks) {k l : ℕ} (hkl : k ≠ l)
    (i : Fin (R.size k)) (j : Fin (R.size l)) :
    ¬Erdos130.IntegerDistanceAdj (R.placedPoint k i) (R.placedPoint l j) := by
  intro hadj
  rcases Nat.lt_or_gt_of_ne hkl with hlt | hgt
  · have hold : R.placedPoint k i ∈ R.stagePoints l :=
      R.mem_stage_of_mem_placedBlock hlt (R.placedPoint_mem_placedBlock k i)
    have hraw : R.point l j ∈ R.block l := ⟨j, rfl⟩
    apply R.new_cross_nonintegral l (R.placedPoint k i) hold (R.point l j) hraw
    apply (Placement.positiveIntegerDistance_iff_main).2
    exact ⟨hadj.1, by simpa [placedPoint] using hadj⟩
  · have hold : R.placedPoint l j ∈ R.stagePoints k :=
      R.mem_stage_of_mem_placedBlock hgt (R.placedPoint_mem_placedBlock l j)
    have hraw : R.point k i ∈ R.block k := ⟨i, rfl⟩
    apply R.new_cross_nonintegral k (R.placedPoint l j) hold (R.point k i) hraw
    have hadj' := Erdos130.integerDistanceAdj_symm hadj
    apply (Placement.positiveIntegerDistance_iff_main).2
    exact ⟨hadj'.1, by simpa [placedPoint] using hadj'⟩

/-- The recursively separated sequence is the exact block construction used by
the graph-theoretic consequence layer. -/
noncomputable def toBlockConstruction (R : RawBlocks) :
    Erdos130.BlockConstruction where
  size := R.size
  point := R.placedPoint
  point_injective := R.placedPoint_global_injective
  full_general_position := by
    simpa [allPoints] using R.allPoints_main_gp
  block_triangle_free := R.placedBlock_triangle_free
  block_connected := R.placedBlock_connected
  no_cross_edges := fun {_ _} hkl i j => R.no_cross_edges hkl i j
  unbounded_chromatic := R.placed_unbounded_chromatic

theorem assembled_strong_conclusions (R : RawBlocks) :
    Erdos130.BlockConstruction.StrongConclusions R.toBlockConstruction :=
  Erdos130.BlockConstruction.strong_conclusions R.toBlockConstruction

end RawBlocks

end

end Erdos130.Assembly
