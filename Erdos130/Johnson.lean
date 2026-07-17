import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Logic.Relation

/-!
# Finite Johnson graphs

This module gives a self-contained finite API for the Johnson graph
`J(2r,r)`.  A family is a `Finset` of vertices, so all graph predicates below
refer to the induced Johnson graph on that family.
-/

namespace Erdos130.Johnson

/-- A vertex of `J(2r,r)` is an `r`-subset of `Fin (2r)`. -/
abbrev Vertex (r : ℕ) := {S : Finset (Fin (2 * r)) // S.card = r}

/-- A finite induced vertex family in `J(2r,r)`. -/
abbrev Family (r : ℕ) := Finset (Vertex r)

/-- Johnson adjacency: one element is exchanged in each direction. -/
def Adjacent {r : ℕ} (S T : Vertex r) : Prop :=
  (S.1 \ T.1).card = 1 ∧ (T.1 \ S.1).card = 1

instance instDecidableAdjacent {r : ℕ} : DecidableRel (@Adjacent r) :=
  fun S T => by
    unfold Adjacent
    infer_instance

/-- Equivalent common-core presentation of a Johnson edge. -/
def CommonCoreAdjacent {r : ℕ} (S T : Vertex r) : Prop :=
  ∃ (R : Finset (Fin (2 * r))) (a b : Fin (2 * r)),
    a ∉ R ∧ b ∉ R ∧ a ≠ b ∧
      S.1 = insert a R ∧ T.1 = insert b R

theorem adjacent_symm {r : ℕ} {S T : Vertex r}
    (h : Adjacent S T) : Adjacent T S :=
  ⟨h.2, h.1⟩

theorem not_adjacent_self {r : ℕ} (S : Vertex r) : ¬Adjacent S S := by
  intro h
  simpa using h.1

theorem ne_of_adjacent {r : ℕ} {S T : Vertex r} (h : Adjacent S T) : S ≠ T := by
  intro hST
  subst T
  exact not_adjacent_self S h

theorem adjacent_iff_commonCoreAdjacent {r : ℕ} {S T : Vertex r} :
    Adjacent S T ↔ CommonCoreAdjacent S T := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h.1
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp h.2
    let R := S.1 ∩ T.1
    have haDiff : a ∈ S.1 \ T.1 := by rw [ha]; simp
    have hbDiff : b ∈ T.1 \ S.1 := by rw [hb]; simp
    have haST : a ∈ S.1 ∧ a ∉ T.1 := Finset.mem_sdiff.mp haDiff
    have hbTS : b ∈ T.1 ∧ b ∉ S.1 := Finset.mem_sdiff.mp hbDiff
    have haR : a ∉ R := by simp [R, haST.2]
    have hbR : b ∉ R := by simp [R, hbTS.2]
    have hab : a ≠ b := by
      intro hab
      subst b
      exact haST.2 hbTS.1
    have hS : S.1 = insert a R := by
      calc
        S.1 = S.1 \ T.1 ∪ S.1 ∩ T.1 :=
          (Finset.sdiff_union_inter S.1 T.1).symm
        _ = {a} ∪ R := by rw [ha]
        _ = insert a R := by simp
    have hT : T.1 = insert b R := by
      calc
        T.1 = T.1 \ S.1 ∪ T.1 ∩ S.1 :=
          (Finset.sdiff_union_inter T.1 S.1).symm
        _ = {b} ∪ R := by rw [hb, Finset.inter_comm]
        _ = insert b R := by simp
    exact ⟨R, a, b, haR, hbR, hab, hS, hT⟩
  · rintro ⟨R, a, b, ha, hb, hab, hS, hT⟩
    rw [Adjacent, hS, hT]
    constructor
    · rw [Finset.card_eq_one]
      refine ⟨a, ?_⟩
      ext x
      constructor
      · intro hx
        have hx' := Finset.mem_sdiff.mp hx
        rcases Finset.mem_insert.mp hx'.1 with hxa | hxR
        · simp [hxa]
        · exact (hx'.2 (Finset.mem_insert_of_mem hxR)).elim
      · intro hx
        have hxa : x = a := by simpa using hx
        subst x
        exact Finset.mem_sdiff.mpr
          ⟨Finset.mem_insert_self a R, by simp [ha, hab]⟩
    · rw [Finset.card_eq_one]
      refine ⟨b, ?_⟩
      ext x
      constructor
      · intro hx
        have hx' := Finset.mem_sdiff.mp hx
        rcases Finset.mem_insert.mp hx'.1 with hxb | hxR
        · simp [hxb]
        · exact (hx'.2 (Finset.mem_insert_of_mem hxR)).elim
      · intro hx
        have hxb : x = b := by simpa using hx
        subst x
        exact Finset.mem_sdiff.mpr
          ⟨Finset.mem_insert_self b R, by simp [hb, hab.symm]⟩

/-- The edge relation restricted to an induced family. -/
def EdgeWithin {r : ℕ} (F : Family r) (S T : Vertex r) : Prop :=
  S ∈ F ∧ T ∈ F ∧ Adjacent S T

/-- Triangle-freeness of the induced Johnson graph. -/
def TriangleFree {r : ℕ} (F : Family r) : Prop :=
  ∀ ⦃S T U : Vertex r⦄, S ∈ F → T ∈ F → U ∈ F →
    ¬(Adjacent S T ∧ Adjacent T U ∧ Adjacent U S)

/-- An independent subfamily. -/
def Independent {r : ℕ} (I : Family r) : Prop :=
  ∀ ⦃S T : Vertex r⦄, S ∈ I → T ∈ I → ¬Adjacent S T

/-- A proper coloring of an induced Johnson family. -/
def ProperColoring {r : ℕ} (F : Family r) {Color : Type*}
    (c : {S : Vertex r // S ∈ F} → Color) : Prop :=
  ∀ ⦃S T : {S : Vertex r // S ∈ F}⦄,
    Adjacent S.1 T.1 → c S ≠ c T

/-- Colorability with the finite palette `Fin k`. -/
def FiniteColorable {r : ℕ} (F : Family r) (k : ℕ) : Prop :=
  ∃ c : {S : Vertex r // S ∈ F} → Fin k, ProperColoring F c

/-- Reachability by a finite path in the induced Johnson graph. -/
def Reachable {r : ℕ} (F : Family r) (S T : Vertex r) : Prop :=
  Relation.ReflTransGen (EdgeWithin F) S T

/-- Connectedness of an induced Johnson family. -/
def Connected {r : ℕ} (F : Family r) : Prop :=
  ∀ ⦃S T : Vertex r⦄, S ∈ F → T ∈ F → Reachable F S T

/-- The connected component of `S` inside `F`. -/
noncomputable def component {r : ℕ} (F : Family r) (S : Vertex r) : Family r := by
  classical
  exact F.filter (Reachable F S)

theorem mem_component_iff {r : ℕ} {F : Family r} {S T : Vertex r} :
    T ∈ component F S ↔ T ∈ F ∧ Reachable F S T := by
  simp [component]

theorem adjacent_of_edgeWithin {r : ℕ} {F : Family r} {S T : Vertex r}
    (h : EdgeWithin F S T) : Adjacent S T := h.2.2

theorem edgeWithin_symm {r : ℕ} {F : Family r} {S T : Vertex r}
    (h : EdgeWithin F S T) : EdgeWithin F T S :=
  ⟨h.2.1, h.1, adjacent_symm h.2.2⟩

theorem reachable_symm {r : ℕ} {F : Family r} {S T : Vertex r}
    (h : Reachable F S T) : Reachable F T S :=
  h.symmetric (fun _ _ => edgeWithin_symm)

theorem mem_component_self {r : ℕ} {F : Family r} {S : Vertex r}
    (hS : S ∈ F) : S ∈ component F S := by
  exact mem_component_iff.2 ⟨hS, Relation.ReflTransGen.refl⟩

theorem component_subset {r : ℕ} (F : Family r) (S : Vertex r) :
    component F S ⊆ F := by
  intro T hT
  exact (mem_component_iff.1 hT).1

theorem mem_component_of_adjacent {r : ℕ} {F : Family r} {R S T : Vertex r}
    (hS : S ∈ component F R) (hT : T ∈ F) (hST : Adjacent S T) :
    T ∈ component F R := by
  have hRS : Reachable F R S := (mem_component_iff.1 hS).2
  exact mem_component_iff.2
    ⟨hT, hRS.tail ⟨(mem_component_iff.1 hS).1, hT, hST⟩⟩

theorem component_connected {r : ℕ} {F : Family r} {S : Vertex r}
    (_hS : S ∈ F) : Connected (component F S) := by
  intro U V hU hV
  have hSU : Reachable F S U := (mem_component_iff.1 hU).2
  have hSV : Reachable F S V := (mem_component_iff.1 hV).2
  have hUV : Reachable F U V := (reachable_symm hSU).trans hSV
  induction hUV with
  | refl => exact Relation.ReflTransGen.refl
  | @tail A B hUA hAB ih =>
      have hSA : Reachable F S A := hSU.trans hUA
      have hSB : Reachable F S B := hSA.tail hAB
      have hAcomp : A ∈ component F S :=
        mem_component_iff.2 ⟨hAB.1, hSA⟩
      have hBcomp : B ∈ component F S :=
        mem_component_iff.2 ⟨hAB.2.1, hSB⟩
      exact (ih hAcomp hSA).tail ⟨hAcomp, hBcomp, hAB.2.2⟩

theorem triangleFree_mono {r : ℕ} {F G : Family r}
    (hGF : G ⊆ F) (hF : TriangleFree F) : TriangleFree G := by
  intro S T U hS hT hU
  exact hF (hGF hS) (hGF hT) (hGF hU)

theorem finiteColorable_mono {r k : ℕ} {F G : Family r}
    (hGF : G ⊆ F) (hF : FiniteColorable F k) : FiniteColorable G k := by
  obtain ⟨c, hc⟩ := hF
  let inclusion : {S : Vertex r // S ∈ G} → {S : Vertex r // S ∈ F} :=
    fun S => ⟨S.1, hGF S.2⟩
  refine ⟨fun S => c (inclusion S), ?_⟩
  intro S T hST
  exact hc hST

theorem finiteColorable_of_component_and_compl {r k : ℕ}
    {F : Family r} {S : Vertex r}
    (hC : FiniteColorable (component F S) k)
    (hG : FiniteColorable (F \ component F S) k) :
    FiniteColorable F k := by
  classical
  obtain ⟨cC, hcC⟩ := hC
  obtain ⟨cG, hcG⟩ := hG
  let c : {T : Vertex r // T ∈ F} → Fin k := fun T =>
    if hT : T.1 ∈ component F S then cC ⟨T.1, hT⟩
    else cG ⟨T.1, Finset.mem_sdiff.mpr ⟨T.2, hT⟩⟩
  refine ⟨c, ?_⟩
  intro U V hUV
  by_cases hU : U.1 ∈ component F S
  · have hV : V.1 ∈ component F S :=
      mem_component_of_adjacent hU V.2 hUV
    simpa [c, hU, hV] using hcC (S := ⟨U.1, hU⟩) (T := ⟨V.1, hV⟩) hUV
  · have hV : V.1 ∉ component F S := by
      intro hV
      exact hU (mem_component_of_adjacent hV U.2 (adjacent_symm hUV))
    have hUG : U.1 ∈ F \ component F S := Finset.mem_sdiff.mpr ⟨U.2, hU⟩
    have hVG : V.1 ∈ F \ component F S := Finset.mem_sdiff.mpr ⟨V.2, hV⟩
    simpa [c, hU, hV] using hcG (S := ⟨U.1, hUG⟩) (T := ⟨V.1, hVG⟩) hUV

/-- A non-`k`-colorable finite induced family contains a connected induced
subfamily which is still non-`k`-colorable. -/
theorem exists_connected_noncolorable_subfamily {r k : ℕ} (F : Family r)
    (hF : ¬FiniteColorable F k) :
    ∃ G : Family r, G ⊆ F ∧ Connected G ∧ ¬FiniteColorable G k := by
  classical
  induction F using Finset.strongInductionOn with
  | _ F ih =>
      have hne : F.Nonempty := by
        by_contra hempty
        apply hF
        refine ⟨fun T => (hempty ⟨T.1, T.2⟩).elim, ?_⟩
        intro T _U _hTU
        exact (hempty ⟨T.1, T.2⟩).elim
      obtain ⟨S, hS⟩ := hne
      by_cases hC : FiniteColorable (component F S) k
      · let G : Family r := F \ component F S
        have hG : ¬FiniteColorable G k := by
          intro hGcolor
          exact hF (finiteColorable_of_component_and_compl hC hGcolor)
        have hGF : G ⊂ F := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, ?_⟩
          intro hEq
          have hSC : S ∈ component F S := mem_component_self hS
          have hSG : S ∉ G := by simp [G, hSC]
          exact hSG (hEq ▸ hS)
        obtain ⟨H, hHG, hHconn, hHcolor⟩ := ih G hGF hG
        exact ⟨H, hHG.trans hGF.subset, hHconn, hHcolor⟩
      · exact ⟨component F S, component_subset F S,
          component_connected hS, hC⟩

/-- The complete vertex family of `J(2r,r)`. -/
noncomputable def univ (r : ℕ) : Family r := by
  classical
  exact Finset.univ

@[simp] theorem mem_univ {r : ℕ} (S : Vertex r) : S ∈ univ r := by
  simp [univ]

/-- The number of vertices of `J(2r,r)`. -/
theorem univ_card (r : ℕ) : (univ r).card = Nat.choose (2 * r) r := by
  classical
  simp [univ, Vertex]

end Erdos130.Johnson
