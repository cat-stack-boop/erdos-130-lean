import Erdos130.Johnson
import Erdos130.Scaling
import Erdos130.Assembly
import Mathlib.Data.Fintype.EquivFin

/-!
# A general closing bridge from realizable Johnson seeds to raw blocks

The probabilistic construction and the arithmetic realization theorem are
kept out of this file.  Its hypotheses are exactly their two outputs, and its
conclusion is the `RawBlocks` object consumed by countable assembly.
-/

namespace Erdos130.GeometricBlocksCore

open Erdos130.Johnson

noncomputable section

structure SeedSequence where
  rank : ℕ → ℕ
  family : (k : ℕ) → Family (rank k)
  connected : ∀ k, Connected (family k)
  triangleFree : ∀ k, TriangleFree (family k)
  notColorable : ∀ k, ¬Johnson.FiniteColorable (family k) k

namespace SeedSequence

variable (S : SeedSequence)

abbrev Index (k : ℕ) :=
  {v : Vertex (S.rank k) // v ∈ S.family k}

def size (k : ℕ) : ℕ := (S.family k).card

theorem family_nonempty (k : ℕ) : (S.family k).Nonempty := by
  by_contra hempty
  apply S.notColorable k
  have hzero : S.family k = ∅ := Finset.not_nonempty_iff_eq_empty.mp hempty
  have impossible (v : Vertex (S.rank k)) (hv : v ∈ S.family k) : False := by
    rw [hzero] at hv
    simpa using hv
  refine ⟨fun v => (impossible v.1 v.2).elim, ?_⟩
  intro v _w _hvw
  exact (impossible v.1 v.2).elim

theorem size_pos (k : ℕ) : 0 < S.size k :=
  Finset.card_pos.mpr (S.family_nonempty k)

theorem index_card (k : ℕ) : Fintype.card (S.Index k) = S.size k := by
  simp [Index, size]

noncomputable def indexEquiv (k : ℕ) : S.Index k ≃ Fin (S.size k) :=
  Fintype.equivFinOfCardEq (S.index_card k)

noncomputable def indexedVertex (k : ℕ) (i : Fin (S.size k)) : S.Index k :=
  (S.indexEquiv k).symm i

theorem indexedVertex_injective (k : ℕ) :
    Function.Injective (S.indexedVertex k) :=
  (S.indexEquiv k).symm.injective

theorem indexedVertex_surjective (k : ℕ) :
    Function.Surjective (S.indexedVertex k) :=
  (S.indexEquiv k).symm.surjective

def FaithfulRealizations : Prop :=
  ∀ k : ℕ, Nonempty
    (Scaling.RationalConfig (S.Index k)
      (fun u v => Adjacent u.1 v.1))

variable (hreal : S.FaithfulRealizations)

noncomputable def config (k : ℕ) :
    Scaling.RationalConfig (S.Index k)
      (fun u v => Adjacent u.1 v.1) :=
  Classical.choice (hreal k)

noncomputable def point (k : ℕ) (i : Fin (S.size k)) : Point :=
  (S.config hreal k).scaledPoint (S.indexedVertex k i)

theorem point_injective (k : ℕ) : Function.Injective (S.point hreal k) :=
  (S.config hreal k).scaledPoint_injective.comp (S.indexedVertex_injective k)

theorem range_point_eq (k : ℕ) :
    Set.range (S.point hreal k) = Set.range (S.config hreal k).scaledPoint := by
  apply Set.Subset.antisymm
  · rintro _ ⟨i, rfl⟩
    exact ⟨S.indexedVertex k i, rfl⟩
  · rintro _ ⟨v, rfl⟩
    obtain ⟨i, rfl⟩ := S.indexedVertex_surjective k v
    exact ⟨i, rfl⟩

theorem full_general_position (k : ℕ) :
    FullGeneralPosition (Set.range (S.point hreal k)) := by
  rw [S.range_point_eq hreal k]
  exact (S.config hreal k).scaled_full_general_position

theorem triangle_free (k : ℕ) :
    TriangleFreeOn (Set.range (S.point hreal k)) := by
  intro p q r hp hq hr
  rintro ⟨hpq, hqr, hrp⟩
  obtain ⟨i, rfl⟩ := hp
  obtain ⟨j, rfl⟩ := hq
  obtain ⟨l, rfl⟩ := hr
  apply S.triangleFree k
      (S.indexedVertex k i).2 (S.indexedVertex k j).2
      (S.indexedVertex k l).2
  exact ⟨((S.config hreal k).scaled_faithful).mp hpq,
    ((S.config hreal k).scaled_faithful).mp hqr,
    ((S.config hreal k).scaled_faithful).mp hrp⟩

private theorem reachable_map {k : ℕ} (u v : S.Index k)
    (h : Reachable (S.family k) u.1 v.1) :
    ReachableWithin (Set.range (S.config hreal k).scaledPoint)
      ((S.config hreal k).scaledPoint u)
      ((S.config hreal k).scaledPoint v) := by
  let f : Vertex (S.rank k) → Point := fun w =>
    if hw : w ∈ S.family k then
      (S.config hreal k).scaledPoint ⟨w, hw⟩
    else (0, 0)
  have hlift : Relation.ReflTransGen
      (Erdos130.EdgeWithin (Set.range (S.config hreal k).scaledPoint))
      (f u.1) (f v.1) := by
    apply h.lift f
    intro a b hab
    have ha : a ∈ S.family k := hab.1
    have hb : b ∈ S.family k := hab.2.1
    have hadj : Adjacent a b := hab.2.2
    simp only [f, dif_pos ha, dif_pos hb]
    exact ⟨⟨⟨a, ha⟩, rfl⟩, ⟨⟨b, hb⟩, rfl⟩,
      ((S.config hreal k).scaled_faithful).mpr hadj⟩
  simpa only [f, dif_pos u.2, dif_pos v.2] using hlift

theorem connected_block (k : ℕ) :
    ConnectedOn (Set.range (S.point hreal k)) := by
  intro p q hp hq
  obtain ⟨i, rfl⟩ := hp
  obtain ⟨j, rfl⟩ := hq
  rw [S.range_point_eq hreal k]
  exact S.reachable_map hreal (S.indexedVertex k i) (S.indexedVertex k j)
    (S.connected k (S.indexedVertex k i).2 (S.indexedVertex k j).2)

theorem geometric_not_colorable (k : ℕ) :
    ¬Erdos130.FiniteColorable (Set.range (S.point hreal k)) k := by
  intro hcolor
  obtain ⟨c, hc⟩ := hcolor
  let embed : S.Index k → (Set.range (S.point hreal k)) := fun v =>
    ⟨(S.config hreal k).scaledPoint v, by
      rw [S.range_point_eq hreal k]
      exact ⟨v, rfl⟩⟩
  apply S.notColorable k
  refine ⟨fun v => c (embed v), ?_⟩
  intro u v huv
  apply hc
  exact ((S.config hreal k).scaled_faithful).mpr huv

noncomputable def rawBlocks : Assembly.RawBlocks where
  size := S.size
  point := S.point hreal
  point_injective := S.point_injective hreal
  full_general_position := S.full_general_position hreal
  triangle_free := S.triangle_free hreal
  connected := S.connected_block hreal
  unbounded_chromatic := fun n => ⟨n, S.geometric_not_colorable hreal n⟩

/-- The assembled countable construction obtained from the two finite input
theorems. -/
noncomputable def blockConstruction : BlockConstruction :=
  (S.rawBlocks hreal).toBlockConstruction

theorem strong_conclusions :
    BlockConstruction.StrongConclusions (S.blockConstruction hreal) :=
  Assembly.RawBlocks.assembled_strong_conclusions (S.rawBlocks hreal)

end SeedSequence

end

end Erdos130.GeometricBlocksCore
