import Erdos130.Johnson
import Erdos130.ForcedDegeneracies
import Erdos130.Scaling

/-!
# From finite Johnson families to rational configurations

This module contains the deterministic part of the finite-realization
argument.  The number-theoretic specialization is isolated in the explicit
`SpecializationWitness` structure near the end of the file.
-/

namespace Erdos130.FiniteRealization

open scoped BigOperators

noncomputable section

abbrev IndexedVertex {r : ℕ} (F : Johnson.Family r) :=
  {S : Johnson.Vertex r // S ∈ F}

/-- Complementation inside the `2r`-element ground set preserves the middle
level. -/
def complementVertex {r : ℕ} (S : Johnson.Vertex r) : Johnson.Vertex r :=
  ⟨S.1ᶜ, by
    have hcard : Fintype.card (Fin (2 * r)) = 2 * r := Fintype.card_fin _
    rw [Finset.card_compl, hcard, S.2]
    omega⟩

@[simp] theorem complementVertex_val {r : ℕ} (S : Johnson.Vertex r) :
    (complementVertex S).1 = S.1ᶜ := rfl

theorem complementVertex_injective {r : ℕ} :
    Function.Injective (@complementVertex r) := by
  intro S T h
  apply Subtype.ext
  have hc : S.1ᶜ = T.1ᶜ := congrArg Subtype.val h
  simpa using congrArg (fun X : Finset (Fin (2 * r)) => Xᶜ) hc

/-- Complementation is a Johnson-graph automorphism. -/
theorem adjacent_complement_iff {r : ℕ} (S T : Johnson.Vertex r) :
    Johnson.Adjacent (complementVertex S) (complementVertex T) ↔
      Johnson.Adjacent S T := by
  have hST : S.1ᶜ \ T.1ᶜ = T.1 \ S.1 := by
    ext x
    simp [and_comm]
  have hTS : T.1ᶜ \ S.1ᶜ = S.1 \ T.1 := by
    ext x
    simp [and_comm]
  simp only [Johnson.Adjacent, complementVertex_val, hST, hTS]
  tauto

/-- The monomial model on complemented Johnson vertices.  This is the model
in which the forced-degeneracy classification applies directly. -/
def formalPoint {r : ℕ} (u : Fin (2 * r) → ℝ) (S : Johnson.Vertex r) : Point :=
  ForcedDegeneracies.monomialPoint u (complementVertex S).1

theorem complement_vertices_pairwise_distinct {r : ℕ}
    {S T U : Johnson.Vertex r} (hST : S ≠ T) (hSU : S ≠ U) (hTU : T ≠ U) :
    (complementVertex S).1 ≠ (complementVertex T).1 ∧
      (complementVertex S).1 ≠ (complementVertex U).1 ∧
      (complementVertex T).1 ≠ (complementVertex U).1 := by
  constructor
  · intro h
    exact hST (complementVertex_injective (Subtype.ext h))
  constructor
  · intro h
    exact hSU (complementVertex_injective (Subtype.ext h))
  · intro h
    exact hTU (complementVertex_injective (Subtype.ext h))

theorem complement_vertices_pairwise_distinct4 {r : ℕ}
    {S T U V : Johnson.Vertex r}
    (hST : S ≠ T) (hSU : S ≠ U) (hSV : S ≠ V)
    (hTU : T ≠ U) (hTV : T ≠ V) (hUV : U ≠ V) :
    (complementVertex S).1 ≠ (complementVertex T).1 ∧
      (complementVertex S).1 ≠ (complementVertex U).1 ∧
      (complementVertex S).1 ≠ (complementVertex V).1 ∧
      (complementVertex T).1 ≠ (complementVertex U).1 ∧
      (complementVertex T).1 ≠ (complementVertex V).1 ∧
      (complementVertex U).1 ≠ (complementVertex V).1 := by
  repeat' apply And.intro
  all_goals intro h
  · exact hST (complementVertex_injective (Subtype.ext h))
  · exact hSU (complementVertex_injective (Subtype.ext h))
  · exact hSV (complementVertex_injective (Subtype.ext h))
  · exact hTU (complementVertex_injective (Subtype.ext h))
  · exact hTV (complementVertex_injective (Subtype.ext h))
  · exact hUV (complementVertex_injective (Subtype.ext h))

/-- A forced star among complemented vertices would give a Johnson triangle in
the original family. -/
theorem triangleFree_not_identicallyCollinear {r : ℕ} {F : Johnson.Family r}
    (hF : Johnson.TriangleFree F)
    {S T U : Johnson.Vertex r} (hS : S ∈ F) (hT : T ∈ F) (hU : U ∈ F)
    (hST : S ≠ T) (hSU : S ≠ U) (hTU : T ≠ U) :
    ¬ ForcedDegeneracies.IdenticallyCollinear
      (complementVertex S).1 (complementVertex T).1 (complementVertex U).1 := by
  intro hident
  rcases complement_vertices_pairwise_distinct hST hSU hTU with
    ⟨hcST, hcSU, hcTU⟩
  have hcardST : (complementVertex S).1.card = (complementVertex T).1.card :=
    (complementVertex S).2.trans (complementVertex T).2.symm
  have hcardSU : (complementVertex S).1.card = (complementVertex U).1.card :=
    (complementVertex S).2.trans (complementVertex U).2.symm
  have hstar := ForcedDegeneracies.identicallyCollinear_isStar3
    hcardST hcardSU hcST hcSU hcTU hident
  rcases ForcedDegeneracies.star3_pairwise_johnsonAdjacent hstar with
    ⟨hCST, hCTU, hCUS⟩
  have hAdjST : Johnson.Adjacent S T :=
    (adjacent_complement_iff S T).mp
      (Johnson.adjacent_iff_commonCoreAdjacent.mpr hCST)
  have hAdjTU : Johnson.Adjacent T U :=
    (adjacent_complement_iff T U).mp
      (Johnson.adjacent_iff_commonCoreAdjacent.mpr hCTU)
  have hAdjUS : Johnson.Adjacent U S :=
    (adjacent_complement_iff U S).mp
      (Johnson.adjacent_iff_commonCoreAdjacent.mpr hCUS)
  exact hF hS hT hU ⟨hAdjST, hAdjTU, hAdjUS⟩

/-- A forced star or top among four complemented vertices likewise contains a
Johnson triangle, contradicting triangle-freeness of the original family. -/
theorem triangleFree_not_identicallyConcyclic {r : ℕ} {F : Johnson.Family r}
    (hF : Johnson.TriangleFree F)
    {S T U V : Johnson.Vertex r}
    (hS : S ∈ F) (hT : T ∈ F) (hU : U ∈ F) (hV : V ∈ F)
    (hST : S ≠ T) (hSU : S ≠ U) (hSV : S ≠ V)
    (hTU : T ≠ U) (hTV : T ≠ V) (hUV : U ≠ V) :
    ¬ ForcedDegeneracies.IdenticallyConcyclic
      (complementVertex S).1 (complementVertex T).1
      (complementVertex U).1 (complementVertex V).1 := by
  intro hident
  rcases complement_vertices_pairwise_distinct4 hST hSU hSV hTU hTV hUV with
    ⟨hcST, hcSU, hcSV, hcTU, hcTV, hcUV⟩
  have hcardST : (complementVertex S).1.card = (complementVertex T).1.card :=
    (complementVertex S).2.trans (complementVertex T).2.symm
  have hcardSU : (complementVertex S).1.card = (complementVertex U).1.card :=
    (complementVertex S).2.trans (complementVertex U).2.symm
  have hcardSV : (complementVertex S).1.card = (complementVertex V).1.card :=
    (complementVertex S).2.trans (complementVertex V).2.symm
  rcases (ForcedDegeneracies.identicallyConcyclic_iff_star4_or_top4
      hcardST hcardSU hcardSV hcST hcSU hcSV hcTU hcTV hcUV).mp hident with
    hstar | htop
  · exact triangleFree_not_identicallyCollinear hF hS hT hU hST hSU hTU
      (ForcedDegeneracies.star3_identicallyCollinear
        (ForcedDegeneracies.star4_first_three hstar))
  · rcases ForcedDegeneracies.top4_first_three_johnsonTriangle htop with
      ⟨hCST, hCTU, hCUS⟩
    have hAdjST : Johnson.Adjacent S T :=
      (adjacent_complement_iff S T).mp
        (Johnson.adjacent_iff_commonCoreAdjacent.mpr hCST)
    have hAdjTU : Johnson.Adjacent T U :=
      (adjacent_complement_iff T U).mp
        (Johnson.adjacent_iff_commonCoreAdjacent.mpr hCTU)
    have hAdjUS : Johnson.Adjacent U S :=
      (adjacent_complement_iff U S).mp
        (Johnson.adjacent_iff_commonCoreAdjacent.mpr hCUS)
    exact hF hS hT hU ⟨hAdjST, hAdjTU, hAdjUS⟩

theorem exists_formal_collinearDet_ne {r : ℕ} {F : Johnson.Family r}
    (hF : Johnson.TriangleFree F)
    {S T U : Johnson.Vertex r} (hS : S ∈ F) (hT : T ∈ F) (hU : U ∈ F)
    (hST : S ≠ T) (hSU : S ≠ U) (hTU : T ≠ U) :
    ∃ u : Fin (2 * r) → ℝ,
      CollinearDet (formalPoint u S) (formalPoint u T) (formalPoint u U) ≠ 0 := by
  have h := triangleFree_not_identicallyCollinear hF hS hT hU hST hSU hTU
  rw [ForcedDegeneracies.IdenticallyCollinear] at h
  push_neg at h
  rcases h with ⟨u, hu⟩
  exact ⟨u, by simpa [Collinear] using hu⟩

theorem exists_formal_concyclicDet_ne {r : ℕ} {F : Johnson.Family r}
    (hF : Johnson.TriangleFree F)
    {S T U V : Johnson.Vertex r}
    (hS : S ∈ F) (hT : T ∈ F) (hU : U ∈ F) (hV : V ∈ F)
    (hST : S ≠ T) (hSU : S ≠ U) (hSV : S ≠ V)
    (hTU : T ≠ U) (hTV : T ≠ V) (hUV : U ≠ V) :
    ∃ u : Fin (2 * r) → ℝ,
      ConcyclicDet (formalPoint u S) (formalPoint u T)
        (formalPoint u U) (formalPoint u V) ≠ 0 := by
  have h := triangleFree_not_identicallyConcyclic hF hS hT hU hV
    hST hSU hSV hTU hTV hUV
  rw [ForcedDegeneracies.IdenticallyConcyclic] at h
  push_neg at h
  rcases h with ⟨u, hu⟩
  exact ⟨u, by simpa [Concyclic] using hu⟩

private theorem monomial_zero_parameters {I : Type*} [DecidableEq I]
    (S : Finset I) :
    ForcedDegeneracies.monomial (fun _ => 0) S = 1 := by
  simp [ForcedDegeneracies.monomial]

theorem exists_monomialPoint_ne_of_ne {I : Type*} [DecidableEq I]
    {S T : Finset I} (hST : S ≠ T) :
    ∃ u : I → ℝ,
      ForcedDegeneracies.monomialPoint u S ≠
        ForcedDegeneracies.monomialPoint u T := by
  have hdiff : (S \ T).Nonempty ∨ (T \ S).Nonempty := by
    by_contra h
    rw [not_or] at h
    have hSTsub := Finset.sdiff_eq_empty_iff_subset.mp
      (Finset.not_nonempty_iff_eq_empty.mp h.1)
    have hTSsub := Finset.sdiff_eq_empty_iff_subset.mp
      (Finset.not_nonempty_iff_eq_empty.mp h.2)
    exact hST (Finset.Subset.antisymm hSTsub hTSsub)
  rcases hdiff with hdiff | hdiff
  · rcases hdiff with ⟨i, hi⟩
    have hiS : i ∈ S := (Finset.mem_sdiff.mp hi).1
    have hiT : i ∉ T := (Finset.mem_sdiff.mp hi).2
    let u : I → ℝ := Function.update (fun _ => 0) i 1
    refine ⟨u, ?_⟩
    rw [ForcedDegeneracies.monomialPoint,
      ForcedDegeneracies.monomialPoint,
      ForcedDegeneracies.monomial_update_of_mem (fun _ => 0) i 1 S hiS,
      ForcedDegeneracies.monomial_update_of_notMem (fun _ => 0) i 1 T hiT,
      monomial_zero_parameters, monomial_zero_parameters]
    norm_num [ForcedDegeneracies.linearFactor, ProductModel.toPoint]
  · rcases hdiff with ⟨i, hi⟩
    have hiT : i ∈ T := (Finset.mem_sdiff.mp hi).1
    have hiS : i ∉ S := (Finset.mem_sdiff.mp hi).2
    let u : I → ℝ := Function.update (fun _ => 0) i 1
    refine ⟨u, ?_⟩
    rw [ForcedDegeneracies.monomialPoint,
      ForcedDegeneracies.monomialPoint,
      ForcedDegeneracies.monomial_update_of_notMem (fun _ => 0) i 1 S hiS,
      ForcedDegeneracies.monomial_update_of_mem (fun _ => 0) i 1 T hiT,
      monomial_zero_parameters, monomial_zero_parameters]
    norm_num [ForcedDegeneracies.linearFactor, ProductModel.toPoint]

theorem exists_formalPoint_ne {r : ℕ} {S T : Johnson.Vertex r} (hST : S ≠ T) :
    ∃ u : Fin (2 * r) → ℝ, formalPoint u S ≠ formalPoint u T := by
  apply exists_monomialPoint_ne_of_ne
  intro h
  exact hST (complementVertex_injective (Subtype.ext h))

/-- Rational parameters viewed as the real variables of the monomial model. -/
def realParameters {r : ℕ} (t : Fin (2 * r) → ℚ) : Fin (2 * r) → ℝ :=
  fun i => (ProductModel.a (t i) : ℝ)

theorem q_eq_inverse_linearFactor (t : ℚ) :
    ProductModel.q t =
      (ForcedDegeneracies.linearFactor (ProductModel.a t : ℝ))⁻¹ := by
  simp [ProductModel.q, ProductModel.x, ForcedDegeneracies.linearFactor]

theorem z_eq_monomial_inverse {r : ℕ} (t : Fin (2 * r) → ℚ)
    (S : Finset (Fin (2 * r))) :
    ProductModel.z t S =
      (ForcedDegeneracies.monomial (realParameters t) S)⁻¹ := by
  simp only [ProductModel.z, ForcedDegeneracies.monomial, realParameters]
  simp_rw [q_eq_inverse_linearFactor]
  exact Finset.prod_inv_distrib _

theorem complement_eq_univ_sdiff {r : ℕ} (S : Johnson.Vertex r) :
    (complementVertex S).1 = (Finset.univ \ S.1) := by
  ext x
  simp

/-- The rational product point is a common nonzero complex scaling of the
complemented monomial point.  The common factor is independent of the vertex. -/
theorem z_eq_commonScale_mul_complement {r : ℕ}
    (t : Fin (2 * r) → ℚ) (S : Johnson.Vertex r) :
    ProductModel.z t S =
      (ForcedDegeneracies.monomial (realParameters t) Finset.univ)⁻¹ *
        ForcedDegeneracies.monomial (realParameters t) (complementVertex S).1 := by
  rw [z_eq_monomial_inverse, complement_eq_univ_sdiff]
  have hsub : S.1 ⊆ (Finset.univ : Finset (Fin (2 * r))) := Finset.subset_univ _
  rw [ForcedDegeneracies.monomial_sdiff_eq_mul_inv
    (realParameters t) S.1 Finset.univ hsub]
  rw [← mul_assoc, inv_mul_cancel₀
    (ForcedDegeneracies.monomial_ne_zero (realParameters t) Finset.univ), one_mul]

def rationalPoint {r : ℕ} {F : Johnson.Family r}
    (t : Fin (2 * r) → ℚ) (S : IndexedVertex F) : Point :=
  ProductModel.toPoint (ProductModel.z t S.1.1)

theorem rationalPoint_eq_commonScale {r : ℕ} {F : Johnson.Family r}
    (t : Fin (2 * r) → ℚ) (S : IndexedVertex F) :
    rationalPoint t S = ProductModel.toPoint
      ((ForcedDegeneracies.monomial (realParameters t) Finset.univ)⁻¹ *
        ForcedDegeneracies.monomial (realParameters t) (complementVertex S.1).1) := by
  simp only [rationalPoint]
  rw [z_eq_commonScale_mul_complement]

theorem collinearDet_rationalPoint {r : ℕ} {F : Johnson.Family r}
    (t : Fin (2 * r) → ℚ) (S T U : IndexedVertex F) :
    CollinearDet (rationalPoint t S) (rationalPoint t T) (rationalPoint t U) =
      Complex.normSq
          (ForcedDegeneracies.monomial (realParameters t) Finset.univ)⁻¹ *
        CollinearDet (formalPoint (realParameters t) S.1)
          (formalPoint (realParameters t) T.1)
          (formalPoint (realParameters t) U.1) := by
  rw [rationalPoint_eq_commonScale, rationalPoint_eq_commonScale,
    rationalPoint_eq_commonScale]
  exact ForcedDegeneracies.collinearDet_mul_left _ _ _ _

theorem concyclicDet_rationalPoint {r : ℕ} {F : Johnson.Family r}
    (t : Fin (2 * r) → ℚ) (S T U V : IndexedVertex F) :
    ConcyclicDet (rationalPoint t S) (rationalPoint t T)
        (rationalPoint t U) (rationalPoint t V) =
      Complex.normSq
          (ForcedDegeneracies.monomial (realParameters t) Finset.univ)⁻¹ ^ 2 *
        ConcyclicDet (formalPoint (realParameters t) S.1)
          (formalPoint (realParameters t) T.1)
          (formalPoint (realParameters t) U.1)
          (formalPoint (realParameters t) V.1) := by
  rw [rationalPoint_eq_commonScale, rationalPoint_eq_commonScale,
    rationalPoint_eq_commonScale, rationalPoint_eq_commonScale]
  exact ForcedDegeneracies.concyclicDet_mul_left _ _ _ _ _

theorem commonScale_ne_zero {r : ℕ} (t : Fin (2 * r) → ℚ) :
    (ForcedDegeneracies.monomial (realParameters t) Finset.univ)⁻¹ ≠ 0 := by
  exact inv_ne_zero (ForcedDegeneracies.monomial_ne_zero _ _)

theorem commonScale_normSq_ne_zero {r : ℕ} (t : Fin (2 * r) → ℚ) :
    Complex.normSq
      (ForcedDegeneracies.monomial (realParameters t) Finset.univ)⁻¹ ≠ 0 := by
  exact mt Complex.normSq_eq_zero.mp (commonScale_ne_zero t)

theorem toPoint_injective : Function.Injective ProductModel.toPoint := by
  intro p q h
  apply Complex.ext
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

theorem rationalPoint_injective_of_formal {r : ℕ} {F : Johnson.Family r}
    (t : Fin (2 * r) → ℚ)
    (hformal : Function.Injective (fun S : IndexedVertex F =>
      formalPoint (realParameters t) S.1)) :
    Function.Injective (fun S : IndexedVertex F => rationalPoint t S) := by
  intro S T hST
  apply hformal
  have hz : ProductModel.z t S.1.1 = ProductModel.z t T.1.1 :=
    toPoint_injective hST
  rw [z_eq_commonScale_mul_complement,
    z_eq_commonScale_mul_complement] at hz
  have hm : ForcedDegeneracies.monomial (realParameters t) (complementVertex S.1).1 =
      ForcedDegeneracies.monomial (realParameters t) (complementVertex T.1).1 :=
    mul_left_cancel₀ (commonScale_ne_zero t) hz
  exact congrArg ProductModel.toPoint hm

structure GoodParameters {r : ℕ} (t : Fin (2 * r) → ℚ) : Prop where
  avoids_poles : ∀ i, t i ≠ 1 ∧ t i ≠ -1
  a_injective : Function.Injective (fun i => ProductModel.a (t i))

private theorem sqDist_nonneg (p q : Point) : 0 ≤ sqDist p q := by
  simp [sqDist]
  positivity

theorem sqDist_eq_euclideanDist_sq (p q : Point) :
    sqDist p q = euclideanDist p q ^ 2 := by
  rw [euclideanDist, Real.sq_sqrt (sqDist_nonneg p q)]

/-- Every Johnson edge has positive rational length at any good rational
specialization. -/
theorem edge_has_positive_rational_sqDist {r : ℕ} {F : Johnson.Family r}
    (t : Fin (2 * r) → ℚ) (ht : GoodParameters t)
    {S T : IndexedVertex F} (hST : Johnson.Adjacent S.1 T.1) :
    ∃ d : ℚ, 0 < d ∧
      sqDist (rationalPoint t S) (rationalPoint t T) = (d : ℝ) ^ 2 := by
  rcases (Johnson.adjacent_iff_commonCoreAdjacent.mp hST) with
    ⟨R, i, j, hiR, hjR, hij, hS, hT⟩
  have hcore : ∀ k ∈ R, t k ≠ 1 ∧ t k ≠ -1 := by
    intro k _hk
    exact ht.avoids_poles k
  rcases ProductModel.johnsonEdge_toPoint_hasPositiveRationalDistance
      t R i j hiR hjR hcore (ht.avoids_poles i) (ht.avoids_poles j)
      (fun ha => hij (ht.a_injective ha)) with ⟨d, hd, hdist⟩
  refine ⟨d, hd, ?_⟩
  rw [sqDist_eq_euclideanDist_sq]
  change euclideanDist
      (ProductModel.toPoint (ProductModel.z t S.1.1))
      (ProductModel.toPoint (ProductModel.z t T.1.1)) ^ 2 = (d : ℝ) ^ 2
  rw [hS, hT, hdist]

/-- The exact output required from the still-separate simultaneous
specialization argument.  All fields are finite conditions: pole avoidance,
collision and determinant avoidance, and preservation of every nonedge square
class. -/
structure SpecializationWitness {r : ℕ} (F : Johnson.Family r) where
  t : Fin (2 * r) → ℚ
  good : GoodParameters t
  formal_point_injective : Function.Injective (fun S : IndexedVertex F =>
    formalPoint (realParameters t) S.1)
  formal_collinear_ne : ∀ (S T U : IndexedVertex F),
    S ≠ T → S ≠ U → T ≠ U →
    CollinearDet (formalPoint (realParameters t) S.1)
      (formalPoint (realParameters t) T.1)
      (formalPoint (realParameters t) U.1) ≠ 0
  formal_concyclic_ne : ∀ (S T U V : IndexedVertex F),
    S ≠ T → S ≠ U → S ≠ V → T ≠ U → T ≠ V → U ≠ V →
    ConcyclicDet (formalPoint (realParameters t) S.1)
      (formalPoint (realParameters t) T.1)
      (formalPoint (realParameters t) U.1)
      (formalPoint (realParameters t) V.1) ≠ 0
  nonedge_nonsquare : ∀ (S T : IndexedVertex F), S ≠ T →
    ¬ Johnson.Adjacent S.1 T.1 →
    ∃ q : ℚ, sqDist (rationalPoint t S) (rationalPoint t T) = (q : ℝ) ∧
      ¬ IsSquare q

namespace SpecializationWitness

variable {r : ℕ} {F : Johnson.Family r}

theorem point_injective (W : SpecializationWitness F) :
    Function.Injective (fun S : IndexedVertex F => rationalPoint W.t S) :=
  rationalPoint_injective_of_formal W.t W.formal_point_injective

theorem collinearDet_ne (W : SpecializationWitness F)
    (S T U : IndexedVertex F) (hST : S ≠ T) (hSU : S ≠ U) (hTU : T ≠ U) :
    CollinearDet (rationalPoint W.t S) (rationalPoint W.t T)
      (rationalPoint W.t U) ≠ 0 := by
  rw [collinearDet_rationalPoint]
  exact mul_ne_zero (commonScale_normSq_ne_zero W.t)
    (W.formal_collinear_ne S T U hST hSU hTU)

theorem concyclicDet_ne (W : SpecializationWitness F)
    (S T U V : IndexedVertex F)
    (hST : S ≠ T) (hSU : S ≠ U) (hSV : S ≠ V)
    (hTU : T ≠ U) (hTV : T ≠ V) (hUV : U ≠ V) :
    ConcyclicDet (rationalPoint W.t S) (rationalPoint W.t T)
      (rationalPoint W.t U) (rationalPoint W.t V) ≠ 0 := by
  rw [concyclicDet_rationalPoint]
  exact mul_ne_zero (pow_ne_zero _ (commonScale_normSq_ne_zero W.t))
    (W.formal_concyclic_ne S T U V hST hSU hSV hTU hTV hUV)

theorem fullGeneralPosition (W : SpecializationWitness F) :
    Erdos130.FullGeneralPosition
      (Set.range (fun S : IndexedVertex F => rationalPoint W.t S)) := by
  constructor
  · rintro p q s ⟨P, rfl⟩ ⟨Q, rfl⟩ ⟨S, rfl⟩ hdistinct hcol
    have hPQ : P ≠ Q := by
      intro h
      subst Q
      exact hdistinct.1 rfl
    have hPS : P ≠ S := by
      intro h
      subst S
      exact hdistinct.2.1 rfl
    have hQS : Q ≠ S := by
      intro h
      subst S
      exact hdistinct.2.2 rfl
    exact W.collinearDet_ne P Q S hPQ hPS hQS hcol
  · rintro p q s w ⟨P, rfl⟩ ⟨Q, rfl⟩ ⟨S, rfl⟩ ⟨W', rfl⟩
      hdistinct hcircle
    have hPQ : P ≠ Q := fun h => hdistinct.1 (congrArg _ h)
    have hPS : P ≠ S := fun h => hdistinct.2.1 (congrArg _ h)
    have hPW : P ≠ W' := fun h => hdistinct.2.2.1 (congrArg _ h)
    have hQS : Q ≠ S := fun h => hdistinct.2.2.2.1 (congrArg _ h)
    have hQW : Q ≠ W' := fun h => hdistinct.2.2.2.2.1 (congrArg _ h)
    have hSW : S ≠ W' := fun h => hdistinct.2.2.2.2.2 (congrArg _ h)
    exact W.concyclicDet_ne P Q S W' hPQ hPS hPW hQS hQW hSW hcircle

/-- Conditional deterministic packaging: any simultaneous specialization
witness immediately gives the rational configuration consumed by the common
denominator scaling theorem. -/
def toRationalConfig (W : SpecializationWitness F) :
    Scaling.RationalConfig (IndexedVertex F)
      (fun S T => Johnson.Adjacent S.1 T.1) where
  point := fun S => rationalPoint W.t S
  adj_irrefl := fun S => Johnson.not_adjacent_self S.1
  point_injective := W.point_injective
  full_general_position := W.fullGeneralPosition
  edge_rational := fun _S _T h =>
    edge_has_positive_rational_sqDist W.t W.good h
  nonedge_nonsquare := fun S T hST hnon =>
    W.nonedge_nonsquare S T hST hnon

theorem scaled_faithful (W : SpecializationWitness F) {S T : IndexedVertex F} :
    IntegerDistanceAdj (W.toRationalConfig.scaledPoint S)
      (W.toRationalConfig.scaledPoint T) ↔ Johnson.Adjacent S.1 T.1 :=
  W.toRationalConfig.scaled_faithful

theorem scaled_full_general_position (W : SpecializationWitness F) :
    FullGeneralPosition (Set.range W.toRationalConfig.scaledPoint) :=
  W.toRationalConfig.scaled_full_general_position

end SpecializationWitness

end

end Erdos130.FiniteRealization
