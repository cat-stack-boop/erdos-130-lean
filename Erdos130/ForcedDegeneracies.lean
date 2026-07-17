import Erdos130.ProductModel
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

/-!
# Forced degeneracies in the product model

This file isolates the exact algebraic identity predicates and the finite-set
patterns which occur in the product-model argument.  In particular, none of
the words "identically", "star", or "top" below hides a geometric assumption:
the identity predicates quantify over every real specialization of all
parameters.
-/

namespace Erdos130.ForcedDegeneracies

open scoped BigOperators

noncomputable section

/-- The unspecialized product model evaluated at arbitrary real parameters. -/
def monomial {ι : Type*} (u : ι → ℝ) (S : Finset ι) : ℂ :=
  ∏ j ∈ S, (1 + Complex.I * (u j : ℂ))

/-- The corresponding Cartesian point. -/
def monomialPoint {ι : Type*} (u : ι → ℝ) (S : Finset ι) : Point :=
  ProductModel.toPoint (monomial u S)

/-- Collinearity as an identity in all real parameters. -/
def IdenticallyCollinear {ι : Type*}
    (S T U : Finset ι) : Prop :=
  ∀ u : ι → ℝ,
    Collinear (monomialPoint u S) (monomialPoint u T) (monomialPoint u U)

/-- Generalized concyclicity as an identity in all real parameters. -/
def IdenticallyConcyclic {ι : Type*}
    (S T U V : Finset ι) : Prop :=
  ∀ u : ι → ℝ,
    Concyclic (monomialPoint u S) (monomialPoint u T)
      (monomialPoint u U) (monomialPoint u V)

/-- Three equal-level subsets form a star when they share a core and differ in
one pairwise-distinct new element. -/
def IsStar3 {ι : Type*} [DecidableEq ι] (S T U : Finset ι) : Prop :=
  ∃ (R : Finset ι) (a b c : ι),
    a ∉ R ∧ b ∉ R ∧ c ∉ R ∧
    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    S = insert a R ∧ T = insert b R ∧ U = insert c R

/-- Four equal-level subsets form a star. -/
def IsStar4 {ι : Type*} [DecidableEq ι] (S T U V : Finset ι) : Prop :=
  ∃ (R : Finset ι) (a b c d : ι),
    a ∉ R ∧ b ∉ R ∧ c ∉ R ∧ d ∉ R ∧
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    S = insert a R ∧ T = insert b R ∧ U = insert c R ∧ V = insert d R

/-- Four subsets form a top when each is obtained by deleting one of four
pairwise-distinct elements from a common finite set. -/
def IsTop4 {ι : Type*} [DecidableEq ι] (S T U V : Finset ι) : Prop :=
  ∃ (Q : Finset ι) (a b c d : ι),
    a ∈ Q ∧ b ∈ Q ∧ c ∈ Q ∧ d ∈ Q ∧
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    S = Q.erase a ∧ T = Q.erase b ∧ U = Q.erase c ∧ V = Q.erase d

/-- Johnson adjacency, in its common-core form. -/
def JohnsonAdjacent {ι : Type*} [DecidableEq ι] (S T : Finset ι) : Prop :=
  ∃ (R : Finset ι) (a b : ι),
    a ∉ R ∧ b ∉ R ∧ a ≠ b ∧ S = insert a R ∧ T = insert b R

/-- A family has no Johnson triangle. -/
def JohnsonTriangleFree {ι : Type*} [DecidableEq ι] (F : Set (Finset ι)) : Prop :=
  ∀ ⦃S T U : Finset ι⦄,
    S ∈ F → T ∈ F → U ∈ F →
    S ≠ T → S ≠ U → T ≠ U →
    ¬(JohnsonAdjacent S T ∧ JohnsonAdjacent T U ∧ JohnsonAdjacent U S)

theorem johnsonAdjacent_symm {ι : Type*} [DecidableEq ι]
    {S T : Finset ι} (h : JohnsonAdjacent S T) : JohnsonAdjacent T S := by
  rcases h with ⟨R, a, b, ha, hb, hab, rfl, rfl⟩
  exact ⟨R, b, a, hb, ha, hab.symm, rfl, rfl⟩

theorem star3_pairwise_johnsonAdjacent {ι : Type*} [DecidableEq ι]
    {S T U : Finset ι} (h : IsStar3 S T U) :
    JohnsonAdjacent S T ∧ JohnsonAdjacent T U ∧ JohnsonAdjacent U S := by
  rcases h with ⟨R, a, b, c, ha, hb, hc, hab, hac, hbc, rfl, rfl, rfl⟩
  exact ⟨⟨R, a, b, ha, hb, hab, rfl, rfl⟩,
    ⟨R, b, c, hb, hc, hbc, rfl, rfl⟩,
    ⟨R, c, a, hc, ha, hac.symm, rfl, rfl⟩⟩

theorem insert_ne_insert_of_ne {ι : Type*} [DecidableEq ι]
    {R : Finset ι} {a b : ι} (ha : a ∉ R) (hb : b ∉ R) (hab : a ≠ b) :
    insert a R ≠ insert b R := by
  intro h
  have : a ∈ insert b R := h ▸ Finset.mem_insert_self a R
  simp [ha, hab] at this

theorem star3_pairwise_distinct {ι : Type*} [DecidableEq ι]
    {S T U : Finset ι} (h : IsStar3 S T U) :
    S ≠ T ∧ S ≠ U ∧ T ≠ U := by
  rcases h with ⟨R, a, b, c, ha, hb, hc, hab, hac, hbc, rfl, rfl, rfl⟩
  exact ⟨insert_ne_insert_of_ne ha hb hab,
    insert_ne_insert_of_ne ha hc hac,
    insert_ne_insert_of_ne hb hc hbc⟩

theorem star4_first_three {ι : Type*} [DecidableEq ι]
    {S T U V : Finset ι} (h : IsStar4 S T U V) : IsStar3 S T U := by
  rcases h with ⟨R, a, b, c, d, ha, hb, hc, hd,
    hab, hac, had, hbc, hbd, hcd, hS, hT, hU, hV⟩
  exact ⟨R, a, b, c, ha, hb, hc, hab, hac, hbc, hS, hT, hU⟩

private theorem erase_eq_insert_doubleErase {ι : Type*} [DecidableEq ι]
    {Q : Finset ι} {a b : ι} (ha : a ∈ Q) (hb : b ∈ Q) (hab : a ≠ b) :
    Q.erase a = insert b ((Q.erase a).erase b) := by
  ext x
  by_cases hxb : x = b
  · subst x
    simp [hb, hab.symm]
  · simp [hxb]

private theorem erase_ne_erase {ι : Type*} [DecidableEq ι]
    {Q : Finset ι} {a b : ι} (ha : a ∈ Q) (hb : b ∈ Q) (hab : a ≠ b) :
    Q.erase a ≠ Q.erase b := by
  intro h
  have hmem : b ∈ Q.erase a := by simp [hb, hab.symm]
  rw [h] at hmem
  simpa using hmem

theorem top4_first_three_pairwise_distinct {ι : Type*} [DecidableEq ι]
    {S T U V : Finset ι} (h : IsTop4 S T U V) :
    S ≠ T ∧ S ≠ U ∧ T ≠ U := by
  rcases h with ⟨Q, a, b, c, d, ha, hb, hc, hd,
    hab, hac, had, hbc, hbd, hcd, rfl, rfl, rfl, rfl⟩
  exact ⟨erase_ne_erase ha hb hab, erase_ne_erase ha hc hac,
    erase_ne_erase hb hc hbc⟩

theorem top4_first_three_johnsonTriangle {ι : Type*} [DecidableEq ι]
    {S T U V : Finset ι} (h : IsTop4 S T U V) :
    JohnsonAdjacent S T ∧ JohnsonAdjacent T U ∧ JohnsonAdjacent U S := by
  rcases h with ⟨Q, a, b, c, d, ha, hb, hc, hd,
    hab, hac, had, hbc, hbd, hcd, rfl, rfl, rfl, rfl⟩
  have hST₁ := erase_eq_insert_doubleErase ha hb hab
  have hST₂ := erase_eq_insert_doubleErase hb ha hab.symm
  have hTU₁ := erase_eq_insert_doubleErase hb hc hbc
  have hTU₂ := erase_eq_insert_doubleErase hc hb hbc.symm
  have hUS₁ := erase_eq_insert_doubleErase hc ha hac.symm
  have hUS₂ := erase_eq_insert_doubleErase ha hc hac
  have hST₂' : Q.erase b = insert a ((Q.erase a).erase b) := by
    simpa only [Finset.erase_right_comm] using hST₂
  have hTU₂' : Q.erase c = insert b ((Q.erase b).erase c) := by
    simpa only [Finset.erase_right_comm] using hTU₂
  have hUS₂' : Q.erase a = insert c ((Q.erase c).erase a) := by
    simpa only [Finset.erase_right_comm] using hUS₂
  exact ⟨⟨(Q.erase a).erase b, b, a, by simp, by simp, hab.symm,
      hST₁, hST₂'⟩,
    ⟨(Q.erase b).erase c, c, b, by simp, by simp, hbc.symm,
      hTU₁, hTU₂'⟩,
    ⟨(Q.erase c).erase a, a, c, by simp, by simp, hac,
      hUS₁, hUS₂'⟩⟩

theorem triangleFree_excludes_star3 {ι : Type*} [DecidableEq ι]
    {F : Set (Finset ι)} (hF : JohnsonTriangleFree F)
    {S T U : Finset ι} (hS : S ∈ F) (hT : T ∈ F) (hU : U ∈ F) :
    ¬ IsStar3 S T U := by
  intro hstar
  rcases star3_pairwise_distinct hstar with ⟨hST, hSU, hTU⟩
  exact hF hS hT hU hST hSU hTU (star3_pairwise_johnsonAdjacent hstar)

theorem triangleFree_excludes_star4 {ι : Type*} [DecidableEq ι]
    {F : Set (Finset ι)} (hF : JohnsonTriangleFree F)
    {S T U V : Finset ι}
    (hS : S ∈ F) (hT : T ∈ F) (hU : U ∈ F) (hV : V ∈ F) :
    ¬ IsStar4 S T U V := by
  intro h
  exact triangleFree_excludes_star3 hF hS hT hU (star4_first_three h)

theorem triangleFree_excludes_top4 {ι : Type*} [DecidableEq ι]
    {F : Set (Finset ι)} (hF : JohnsonTriangleFree F)
    {S T U V : Finset ι}
    (hS : S ∈ F) (hT : T ∈ F) (hU : U ∈ F) (hV : V ∈ F) :
    ¬ IsTop4 S T U V := by
  intro h
  rcases top4_first_three_pairwise_distinct h with ⟨hST, hSU, hTU⟩
  exact hF hS hT hU hST hSU hTU (top4_first_three_johnsonTriangle h)

/-- A single linear factor in the product model. -/
def linearFactor (v : ℝ) : ℂ := 1 + Complex.I * (v : ℂ)

theorem monomial_insert {ι : Type*} [DecidableEq ι]
    (u : ι → ℝ) (R : Finset ι) (a : ι) (ha : a ∉ R) :
    monomial u (insert a R) = monomial u R * linearFactor (u a) := by
  simp [monomial, linearFactor, Finset.prod_insert, ha, mul_comm]

/-- Common complex scaling multiplies the collinearity determinant by the
norm-square of the scaling factor. -/
theorem collinearDet_mul_left (c p q r : ℂ) :
    CollinearDet (ProductModel.toPoint (c * p))
        (ProductModel.toPoint (c * q)) (ProductModel.toPoint (c * r)) =
      Complex.normSq c *
        CollinearDet (ProductModel.toPoint p)
          (ProductModel.toPoint q) (ProductModel.toPoint r) := by
  simp only [CollinearDet, xCoord, yCoord, ProductModel.toPoint,
    Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
  ring

theorem collinear_mul_left (c p q r : ℂ)
    (h : Collinear (ProductModel.toPoint p)
      (ProductModel.toPoint q) (ProductModel.toPoint r)) :
    Collinear (ProductModel.toPoint (c * p))
      (ProductModel.toPoint (c * q)) (ProductModel.toPoint (c * r)) := by
  rw [Collinear, collinearDet_mul_left, h, mul_zero]

theorem linearFactors_collinear (a b c : ℝ) :
    Collinear (ProductModel.toPoint (linearFactor a))
      (ProductModel.toPoint (linearFactor b))
      (ProductModel.toPoint (linearFactor c)) := by
  simp [Collinear, CollinearDet, ProductModel.toPoint, linearFactor]

/-- Every combinatorial star triple is genuinely an identically collinear
triple in the product model. -/
theorem star3_identicallyCollinear {ι : Type*} [DecidableEq ι]
    {S T U : Finset ι} (h : IsStar3 S T U) :
    IdenticallyCollinear S T U := by
  rcases h with ⟨R, a, b, c, ha, hb, hc, hab, hac, hbc, rfl, rfl, rfl⟩
  intro u
  rw [monomialPoint, monomialPoint, monomialPoint,
    monomial_insert u R a ha, monomial_insert u R b hb,
    monomial_insert u R c hc]
  exact collinear_mul_left (monomial u R)
    (linearFactor (u a)) (linearFactor (u b)) (linearFactor (u c))
    (linearFactors_collinear (u a) (u b) (u c))

/-- Common complex scaling multiplies the generalized-circle determinant by
the square of the norm-square. -/
theorem concyclicDet_mul_left (c p q r s : ℂ) :
    ConcyclicDet (ProductModel.toPoint (c * p))
        (ProductModel.toPoint (c * q)) (ProductModel.toPoint (c * r))
        (ProductModel.toPoint (c * s)) =
      Complex.normSq c ^ 2 *
        ConcyclicDet (ProductModel.toPoint p) (ProductModel.toPoint q)
          (ProductModel.toPoint r) (ProductModel.toPoint s) := by
  simp only [ConcyclicDet, xCoord, yCoord, ProductModel.toPoint,
    Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
  ring

theorem concyclic_mul_left (c p q r s : ℂ)
    (h : Concyclic (ProductModel.toPoint p) (ProductModel.toPoint q)
      (ProductModel.toPoint r) (ProductModel.toPoint s)) :
    Concyclic (ProductModel.toPoint (c * p))
      (ProductModel.toPoint (c * q)) (ProductModel.toPoint (c * r))
      (ProductModel.toPoint (c * s)) := by
  rw [Concyclic, concyclicDet_mul_left, h, mul_zero]

theorem linearFactors_concyclic (a b c d : ℝ) :
    Concyclic (ProductModel.toPoint (linearFactor a))
      (ProductModel.toPoint (linearFactor b))
      (ProductModel.toPoint (linearFactor c))
      (ProductModel.toPoint (linearFactor d)) := by
  simp [Concyclic, ConcyclicDet, ProductModel.toPoint, linearFactor]

theorem linearFactor_ne_zero (a : ℝ) : linearFactor a ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simpa [linearFactor] using hre

theorem monomial_erase_eq_mul_inv {ι : Type*} [DecidableEq ι]
    (u : ι → ℝ) (Q : Finset ι) (a : ι) (ha : a ∈ Q) :
    monomial u (Q.erase a) =
      monomial u Q * (linearFactor (u a))⁻¹ := by
  have hnot : a ∉ Q.erase a := by simp
  have h := monomial_insert u (Q.erase a) a hnot
  rw [Finset.insert_erase ha] at h
  rw [h]
  simp [linearFactor_ne_zero]

/-- The reciprocal factors lie on the fixed generalized circle
`x^2 + y^2 = x`. -/
theorem inverseLinearFactors_concyclic (a b c d : ℝ) :
    Concyclic (ProductModel.toPoint (linearFactor a)⁻¹)
      (ProductModel.toPoint (linearFactor b)⁻¹)
      (ProductModel.toPoint (linearFactor c)⁻¹)
      (ProductModel.toPoint (linearFactor d)⁻¹) := by
  have ha : 1 + a ^ 2 ≠ 0 := by positivity
  have hb : 1 + b ^ 2 ≠ 0 := by positivity
  have hc : 1 + c ^ 2 ≠ 0 := by positivity
  have hd : 1 + d ^ 2 ≠ 0 := by positivity
  simp only [Concyclic, ConcyclicDet, xCoord, yCoord, ProductModel.toPoint,
    Complex.inv_re, Complex.inv_im, Complex.normSq_apply, linearFactor,
    Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im]
  field_simp [ha, hb, hc, hd]
  ring

/-- Every combinatorial star quadruple is identically generalized-concyclic
(in fact, identically collinear). -/
theorem star4_identicallyConcyclic {ι : Type*} [DecidableEq ι]
    {S T U V : Finset ι} (h : IsStar4 S T U V) :
    IdenticallyConcyclic S T U V := by
  rcases h with ⟨R, a, b, c, d, ha, hb, hc, hd,
    hab, hac, had, hbc, hbd, hcd, rfl, rfl, rfl, rfl⟩
  intro u
  rw [monomialPoint, monomialPoint, monomialPoint, monomialPoint,
    monomial_insert u R a ha, monomial_insert u R b hb,
    monomial_insert u R c hc, monomial_insert u R d hd]
  exact concyclic_mul_left (monomial u R)
    (linearFactor (u a)) (linearFactor (u b))
    (linearFactor (u c)) (linearFactor (u d))
    (linearFactors_concyclic (u a) (u b) (u c) (u d))

/-- Every combinatorial top quadruple is identically generalized-concyclic. -/
theorem top4_identicallyConcyclic {ι : Type*} [DecidableEq ι]
    {S T U V : Finset ι} (h : IsTop4 S T U V) :
    IdenticallyConcyclic S T U V := by
  rcases h with ⟨Q, a, b, c, d, ha, hb, hc, hd,
    hab, hac, had, hbc, hbd, hcd, rfl, rfl, rfl, rfl⟩
  intro u
  rw [monomialPoint, monomialPoint, monomialPoint, monomialPoint,
    monomial_erase_eq_mul_inv u Q a ha,
    monomial_erase_eq_mul_inv u Q b hb,
    monomial_erase_eq_mul_inv u Q c hc,
    monomial_erase_eq_mul_inv u Q d hd]
  exact concyclic_mul_left (monomial u Q)
    (linearFactor (u a))⁻¹ (linearFactor (u b))⁻¹
    (linearFactor (u c))⁻¹ (linearFactor (u d))⁻¹
    (inverseLinearFactors_concyclic (u a) (u b) (u c) (u d))

set_option maxRecDepth 10000 in
private theorem monomial_specialize4 {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (i k j l : ι)
    (hik : i ≠ k) (hij : i ≠ j) (hil : i ≠ l)
    (hkj : k ≠ j) (hkl : k ≠ l) (hjl : j ≠ l) :
    monomial (fun x => if x = i then 1 else if x = k then 2 else
      if x = j then 3 else if x = l then 4 else 0) S =
      (if i ∈ S then linearFactor 1 else 1) *
      (if k ∈ S then linearFactor 2 else 1) *
      (if j ∈ S then linearFactor 3 else 1) *
      (if l ∈ S then linearFactor 4 else 1) := by
  induction S using Finset.induction_on with
  | empty => simp [monomial]
  | @insert x S hx ih =>
      rw [monomial_insert _ S x hx, ih]
      by_cases hxi : x = i
      · subst x
        simp [hik, hik.symm, hij, hij.symm, hil, hil.symm, hx] <;>
          (by_cases hiS : i ∈ S <;> by_cases hkS : k ∈ S <;>
            by_cases hjS : j ∈ S <;> by_cases hlS : l ∈ S <;>
            simp_all <;> ring)
      by_cases hxk : x = k
      · subst x
        simp [hik, hik.symm, hkj, hkj.symm, hkl, hkl.symm, hx] <;>
          (by_cases hiS : i ∈ S <;> by_cases hkS : k ∈ S <;>
            by_cases hjS : j ∈ S <;> by_cases hlS : l ∈ S <;>
            simp_all <;> ring)
      by_cases hxj : x = j
      · subst x
        simp [hij, hij.symm, hkj, hkj.symm, hjl, hjl.symm, hx] <;>
          (by_cases hiS : i ∈ S <;> by_cases hkS : k ∈ S <;>
            by_cases hjS : j ∈ S <;> by_cases hlS : l ∈ S <;>
            simp_all <;> ring)
      by_cases hxl : x = l
      · subst x
        simp [hil, hil.symm, hkl, hkl.symm, hjl, hjl.symm, hx] <;>
          (by_cases hiS : i ∈ S <;> by_cases hkS : k ∈ S <;>
            by_cases hjS : j ∈ S <;> by_cases hlS : l ∈ S <;>
            simp_all <;> ring)
      simp [hxi, Ne.symm hxi, hxk, Ne.symm hxk, hxj, Ne.symm hxj,
        hxl, Ne.symm hxl, linearFactor, hx] <;>
        (by_cases hiS : i ∈ S <;> by_cases hkS : k ∈ S <;>
          by_cases hjS : j ∈ S <;> by_cases hlS : l ∈ S <;>
          simp_all <;> ring)

set_option maxRecDepth 10000 in
private theorem monomial_specialize5 {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (i k j l m : ι)
    (hik : i ≠ k) (hij : i ≠ j) (hil : i ≠ l) (him : i ≠ m)
    (hkj : k ≠ j) (hkl : k ≠ l) (hkm : k ≠ m)
    (hjl : j ≠ l) (hjm : j ≠ m) (hlm : l ≠ m) :
    monomial (fun x => if x = i then 1 else if x = k then 2 else
      if x = j then 3 else if x = l then 4 else if x = m then 5 else 0) S =
      (if i ∈ S then linearFactor 1 else 1) *
      (if k ∈ S then linearFactor 2 else 1) *
      (if j ∈ S then linearFactor 3 else 1) *
      (if l ∈ S then linearFactor 4 else 1) *
      (if m ∈ S then linearFactor 5 else 1) := by
  induction S using Finset.induction_on with
  | empty => simp [monomial]
  | @insert x S hx ih =>
      rw [monomial_insert _ S x hx, ih]
      by_cases hxi : x = i
      · subst x
        simp [hik, hik.symm, hij, hij.symm, hil, hil.symm, him, him.symm, hx] <;>
          (by_cases hiS : i ∈ S <;> by_cases hkS : k ∈ S <;>
            by_cases hjS : j ∈ S <;> by_cases hlS : l ∈ S <;>
            by_cases hmS : m ∈ S <;> simp_all <;> ring)
      by_cases hxk : x = k
      · subst x
        simp [hik, hik.symm, hkj, hkj.symm, hkl, hkl.symm, hkm, hkm.symm, hx] <;>
          (by_cases hiS : i ∈ S <;> by_cases hkS : k ∈ S <;>
            by_cases hjS : j ∈ S <;> by_cases hlS : l ∈ S <;>
            by_cases hmS : m ∈ S <;> simp_all <;> ring)
      by_cases hxj : x = j
      · subst x
        simp [hij, hij.symm, hkj, hkj.symm, hjl, hjl.symm, hjm, hjm.symm, hx] <;>
          (by_cases hiS : i ∈ S <;> by_cases hkS : k ∈ S <;>
            by_cases hjS : j ∈ S <;> by_cases hlS : l ∈ S <;>
            by_cases hmS : m ∈ S <;> simp_all <;> ring)
      by_cases hxl : x = l
      · subst x
        simp [hil, hil.symm, hkl, hkl.symm, hjl, hjl.symm, hlm, hlm.symm, hx] <;>
          (by_cases hiS : i ∈ S <;> by_cases hkS : k ∈ S <;>
            by_cases hjS : j ∈ S <;> by_cases hlS : l ∈ S <;>
            by_cases hmS : m ∈ S <;> simp_all <;> ring)
      by_cases hxm : x = m
      · subst x
        simp [him, him.symm, hkm, hkm.symm, hjm, hjm.symm, hlm, hlm.symm, hx] <;>
          (by_cases hiS : i ∈ S <;> by_cases hkS : k ∈ S <;>
            by_cases hjS : j ∈ S <;> by_cases hlS : l ∈ S <;>
            by_cases hmS : m ∈ S <;> simp_all <;> ring)
      simp [hxi, Ne.symm hxi, hxk, Ne.symm hxk, hxj, Ne.symm hxj,
        hxl, Ne.symm hxl, hxm, Ne.symm hxm, linearFactor, hx] <;>
        (by_cases hiS : i ∈ S <;> by_cases hkS : k ∈ S <;>
          by_cases hjS : j ∈ S <;> by_cases hlS : l ∈ S <;>
          by_cases hmS : m ∈ S <;> simp_all <;> ring)

private theorem core_subset_of_second_of_exclusive
    {ι : Type*} [DecidableEq ι]
    {S T U : Finset ι} {i : ι}
    (hiS : i ∈ S) (hiT : i ∉ T) (hiU : i ∉ U)
    (hcard : S.card = T.card) (hTU : T ≠ U)
    (hcol : IdenticallyCollinear S T U) :
    S.erase i ⊆ T := by
  intro k hkR
  by_contra hkT
  have hki : k ≠ i := by
    intro h
    subst k
    simpa using hkR
  have hkS : k ∈ S := (Finset.mem_erase.mp hkR).2
  have hkRT : k ∈ S.erase i \ T := by simp [hkR, hkT]
  have hRTcard : 1 ≤ (S.erase i \ T).card :=
    Finset.one_le_card.mpr ⟨k, hkRT⟩
  have hRcard := Finset.card_erase_add_one hiS
  have hdiffR := Finset.card_sdiff_add_card_inter (S.erase i) T
  have hdiffT := Finset.card_sdiff_add_card_inter T (S.erase i)
  rw [Finset.inter_comm T (S.erase i)] at hdiffT
  have hTRcard : 1 < (T \ S.erase i).card := by omega
  rcases Finset.one_lt_card.mp hTRcard with ⟨j, hj, l, hl, hjl⟩
  have hjT : j ∈ T := (Finset.mem_sdiff.mp hj).1
  have hjR : j ∉ S.erase i := (Finset.mem_sdiff.mp hj).2
  have hlT : l ∈ T := (Finset.mem_sdiff.mp hl).1
  have hlR : l ∉ S.erase i := (Finset.mem_sdiff.mp hl).2
  have hji : j ≠ i := by
    intro h
    subst j
    exact hiT hjT
  have hli : l ≠ i := by
    intro h
    subst l
    exact hiT hlT
  have hkj : k ≠ j := by
    intro h
    subst j
    exact hkT hjT
  have hkl : k ≠ l := by
    intro h
    subst l
    exact hkT hlT
  have hjS : j ∉ S := by
    intro h
    exact hjR (Finset.mem_erase.mpr ⟨hji, h⟩)
  have hlS : l ∉ S := by
    intro h
    exact hlR (Finset.mem_erase.mpr ⟨hli, h⟩)
  by_cases hkU : k ∈ U <;> by_cases hjU : j ∈ U <;> by_cases hlU : l ∈ U
  all_goals try
    let u : ι → ℝ := fun x =>
      if x = i then 1 else if x = k then 2 else
      if x = j then 3 else if x = l then 4 else 0
    have hz := hcol u
    simp only [monomialPoint] at hz
    rw [monomial_specialize4 S i k j l hki.symm hji.symm hli.symm hkj hkl hjl,
      monomial_specialize4 T i k j l hki.symm hji.symm hli.symm hkj hkl hjl,
      monomial_specialize4 U i k j l hki.symm hji.symm hli.symm hkj hkl hjl] at hz
    norm_num [Collinear, CollinearDet, ProductModel.toPoint, linearFactor,
      hiS, hiT, hiU, hkS, hkT, hkU, hjS, hjT, hjU, hlS, hlT, hlU] at hz
  · -- The one four-variable collision pattern: on the selected indices,
    -- `U` agrees with `T`.  A fifth index from their symmetric difference
    -- separates the last two monomials.
    have hex : (T \ U).Nonempty ∨ (U \ T).Nonempty := by
      by_contra h
      rw [not_or] at h
      have hTUsub : T ⊆ U := Finset.sdiff_eq_empty_iff_subset.mp
        (Finset.not_nonempty_iff_eq_empty.mp h.1)
      have hUTsub : U ⊆ T := Finset.sdiff_eq_empty_iff_subset.mp
        (Finset.not_nonempty_iff_eq_empty.mp h.2)
      exact hTU (Finset.Subset.antisymm hTUsub hUTsub)
    rcases hex with hdiff | hdiff
    · rcases hdiff with ⟨m, hm⟩
      have hmT : m ∈ T := (Finset.mem_sdiff.mp hm).1
      have hmU : m ∉ U := (Finset.mem_sdiff.mp hm).2
      have hmi : m ≠ i := by intro e; subst m; exact hiT hmT
      have hmk : m ≠ k := by intro e; subst m; exact hkT hmT
      have hmj : m ≠ j := by intro e; subst m; exact hmU hjU
      have hml : m ≠ l := by intro e; subst m; exact hmU hlU
      by_cases hmS : m ∈ S
      all_goals
        let u : ι → ℝ := fun x =>
          if x = i then 1 else if x = k then 2 else if x = j then 3 else
          if x = l then 4 else if x = m then 5 else 0
        have hz := hcol u
        simp only [monomialPoint] at hz
        rw [monomial_specialize5 S i k j l m hki.symm hji.symm hli.symm hmi.symm
            hkj hkl hmk.symm hjl hmj.symm hml.symm,
          monomial_specialize5 T i k j l m hki.symm hji.symm hli.symm hmi.symm
            hkj hkl hmk.symm hjl hmj.symm hml.symm,
          monomial_specialize5 U i k j l m hki.symm hji.symm hli.symm hmi.symm
            hkj hkl hmk.symm hjl hmj.symm hml.symm] at hz
        norm_num [Collinear, CollinearDet, ProductModel.toPoint, linearFactor,
          hiS, hiT, hiU, hkS, hkT, hkU,
          hjS, hjT, hjU, hlS, hlT, hlU, hmS, hmT, hmU] at hz
    · rcases hdiff with ⟨m, hm⟩
      have hmU : m ∈ U := (Finset.mem_sdiff.mp hm).1
      have hmT : m ∉ T := (Finset.mem_sdiff.mp hm).2
      have hmi : m ≠ i := by intro e; subst m; exact hiU hmU
      have hmk : m ≠ k := by intro e; subst m; exact hkU hmU
      have hmj : m ≠ j := by intro e; subst m; exact hmT hjT
      have hml : m ≠ l := by intro e; subst m; exact hmT hlT
      by_cases hmS : m ∈ S
      all_goals
        let u : ι → ℝ := fun x =>
          if x = i then 1 else if x = k then 2 else if x = j then 3 else
          if x = l then 4 else if x = m then 5 else 0
        have hz := hcol u
        simp only [monomialPoint] at hz
        rw [monomial_specialize5 S i k j l m hki.symm hji.symm hli.symm hmi.symm
            hkj hkl hmk.symm hjl hmj.symm hml.symm,
          monomial_specialize5 T i k j l m hki.symm hji.symm hli.symm hmi.symm
            hkj hkl hmk.symm hjl hmj.symm hml.symm,
          monomial_specialize5 U i k j l m hki.symm hji.symm hli.symm hmi.symm
            hkj hkl hmk.symm hjl hmj.symm hml.symm] at hz
        norm_num [Collinear, CollinearDet, ProductModel.toPoint, linearFactor,
          hiS, hiT, hiU, hkS, hkT, hkU,
          hjS, hjT, hjU, hlS, hlT, hlU, hmS, hmT, hmU] at hz

theorem collinear_swap_right (p q r : Point) :
    Collinear p q r ↔ Collinear p r q := by
  rcases p with ⟨px, py⟩
  rcases q with ⟨qx, qy⟩
  rcases r with ⟨rx, ry⟩
  simp only [Collinear, CollinearDet, xCoord, yCoord]
  constructor <;> intro h <;> linear_combination -h

theorem identicallyCollinear_swap_right {ι : Type*}
    {S T U : Finset ι} (h : IdenticallyCollinear S T U) :
    IdenticallyCollinear S U T := by
  intro u
  exact (collinear_swap_right _ _ _).mp (h u)

private theorem insert_core_eq_of_subset_and_card
    {ι : Type*} [DecidableEq ι]
    {R T : Finset ι} (hsub : R ⊆ T) (hcard : R.card + 1 = T.card) :
    ∃ j ∉ R, T = insert j R := by
  have hnsub : ¬T ⊆ R := by
    intro hTR
    have hc := Finset.card_le_card hTR
    omega
  rcases Finset.not_subset.mp hnsub with ⟨j, hjT, hjR⟩
  have hins : insert j R ⊆ T := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxR
    · exact hjT
    · exact hsub hxR
  have hcardInsert : (insert j R).card = T.card := by
    rw [Finset.card_insert_of_notMem hjR]
    omega
  have heq : insert j R = T :=
    Finset.eq_of_subset_of_card_le hins (by omega)
  exact ⟨j, hjR, heq.symm⟩

/-- The exclusive-index case of the reverse collinearity classification. -/
theorem identicallyCollinear_isStar3_of_exclusive_first
    {ι : Type*} [DecidableEq ι]
    {S T U : Finset ι} {i : ι}
    (hiS : i ∈ S) (hiT : i ∉ T) (hiU : i ∉ U)
    (hSTcard : S.card = T.card) (hSUcard : S.card = U.card)
    (hTU : T ≠ U) (hcol : IdenticallyCollinear S T U) :
    IsStar3 S T U := by
  let R := S.erase i
  have hRcard : R.card + 1 = S.card := Finset.card_erase_add_one hiS
  have hRT : R ⊆ T :=
    core_subset_of_second_of_exclusive hiS hiT hiU hSTcard hTU hcol
  have hRU : R ⊆ U :=
    core_subset_of_second_of_exclusive hiS hiU hiT hSUcard hTU.symm
      (identicallyCollinear_swap_right hcol)
  obtain ⟨j, hjR, hT⟩ := insert_core_eq_of_subset_and_card hRT (by omega)
  obtain ⟨k, hkR, hU⟩ := insert_core_eq_of_subset_and_card hRU (by omega)
  have hiR : i ∉ R := by simp [R]
  have hij : i ≠ j := by
    intro e
    subst j
    exact hiT (hT.symm ▸ Finset.mem_insert_self i R)
  have hik : i ≠ k := by
    intro e
    subst k
    exact hiU (hU.symm ▸ Finset.mem_insert_self i R)
  have hjk : j ≠ k := by
    intro e
    subst k
    apply hTU
    rw [hT, hU]
  exact ⟨R, i, j, k, hiR, hjR, hkR, hij, hik, hjk,
    (Finset.insert_erase hiS).symm, hT, hU⟩

theorem collinear_rotate (p q r : Point) :
    Collinear p q r ↔ Collinear q r p := by
  rcases p with ⟨px, py⟩
  rcases q with ⟨qx, qy⟩
  rcases r with ⟨rx, ry⟩
  simp only [Collinear, CollinearDet, xCoord, yCoord]
  constructor <;> intro h <;> linear_combination h

theorem identicallyCollinear_rotate {ι : Type*}
    {S T U : Finset ι} (h : IdenticallyCollinear S T U) :
    IdenticallyCollinear T U S := by
  intro u
  exact (collinear_rotate _ _ _).mp (h u)

theorem star3_rotate {ι : Type*} [DecidableEq ι]
    {S T U : Finset ι} (h : IsStar3 S T U) : IsStar3 T U S := by
  rcases h with ⟨R, a, b, c, ha, hb, hc, hab, hac, hbc, hS, hT, hU⟩
  exact ⟨R, b, c, a, hb, hc, ha, hbc, hab.symm, hac.symm, hT, hU, hS⟩

set_option maxRecDepth 10000 in
private theorem monomial_specialize3 {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (a b c : ι)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    monomial (fun x => if x = a then 1 else if x = b then 2 else
      if x = c then 3 else 0) S =
      (if a ∈ S then linearFactor 1 else 1) *
      (if b ∈ S then linearFactor 2 else 1) *
      (if c ∈ S then linearFactor 3 else 1) := by
  induction S using Finset.induction_on with
  | empty => simp [monomial]
  | @insert x S hx ih =>
      rw [monomial_insert _ S x hx, ih]
      by_cases hxa : x = a
      · subst x
        simp [hab, hab.symm, hac, hac.symm, hx] <;>
          (by_cases haS : a ∈ S <;> by_cases hbS : b ∈ S <;>
            by_cases hcS : c ∈ S <;> simp_all <;> ring)
      by_cases hxb : x = b
      · subst x
        simp [hab, hab.symm, hbc, hbc.symm, hx] <;>
          (by_cases haS : a ∈ S <;> by_cases hbS : b ∈ S <;>
            by_cases hcS : c ∈ S <;> simp_all <;> ring)
      by_cases hxc : x = c
      · subst x
        simp [hac, hac.symm, hbc, hbc.symm, hx] <;>
          (by_cases haS : a ∈ S <;> by_cases hbS : b ∈ S <;>
            by_cases hcS : c ∈ S <;> simp_all <;> ring)
      simp [hxa, Ne.symm hxa, hxb, Ne.symm hxb, hxc, Ne.symm hxc,
        linearFactor, hx]

/-- Full reverse classification for identically collinear triples of distinct,
equal-cardinality finite sets. -/
theorem identicallyCollinear_isStar3
    {ι : Type*} [DecidableEq ι]
    {S T U : Finset ι}
    (hSTcard : S.card = T.card) (hSUcard : S.card = U.card)
    (hST : S ≠ T) (hSU : S ≠ U) (hTU : T ≠ U)
    (hcol : IdenticallyCollinear S T U) :
    IsStar3 S T U := by
  by_cases hex : ∃ x : ι,
      (x ∈ S ∧ x ∉ T ∧ x ∉ U) ∨
      (x ∈ T ∧ x ∉ S ∧ x ∉ U) ∨
      (x ∈ U ∧ x ∉ S ∧ x ∉ T)
  · rcases hex with ⟨x, hx | hx | hx⟩
    · exact identicallyCollinear_isStar3_of_exclusive_first
        hx.1 hx.2.1 hx.2.2 hSTcard hSUcard hTU hcol
    · have hTcardU : T.card = U.card := hSTcard.symm.trans hSUcard
      have hs := identicallyCollinear_isStar3_of_exclusive_first
        hx.1 hx.2.2 hx.2.1 hTcardU hSTcard.symm hSU.symm
        (identicallyCollinear_rotate hcol)
      exact star3_rotate (star3_rotate hs)
    · have hUcardS : U.card = S.card := hSUcard.symm
      have hUcardT : U.card = T.card := hSUcard.symm.trans hSTcard
      have hs := identicallyCollinear_isStar3_of_exclusive_first
        hx.1 hx.2.1 hx.2.2 hUcardS hUcardT hST
        (identicallyCollinear_rotate (identicallyCollinear_rotate hcol))
      exact star3_rotate hs
  · let D := S ∩ T ∩ U
    let A := (S ∩ T) \ U
    let B := (S ∩ U) \ T
    let C := (T ∩ U) \ S
    have hnoS : ∀ x, x ∈ S → x ∉ T → x ∉ U → False := by
      intro x hxS hxT hxU
      exact hex ⟨x, Or.inl ⟨hxS, hxT, hxU⟩⟩
    have hnoT : ∀ x, x ∈ T → x ∉ S → x ∉ U → False := by
      intro x hxT hxS hxU
      exact hex ⟨x, Or.inr (Or.inl ⟨hxT, hxS, hxU⟩)⟩
    have hnoU : ∀ x, x ∈ U → x ∉ S → x ∉ T → False := by
      intro x hxU hxS hxT
      exact hex ⟨x, Or.inr (Or.inr ⟨hxU, hxS, hxT⟩)⟩
    have hSdec : S = (D ∪ A) ∪ B := by
      ext x
      simp only [D, A, B, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      constructor
      · intro hxS
        by_cases hxT : x ∈ T
        · by_cases hxU : x ∈ U
          · exact Or.inl (Or.inl ⟨⟨hxS, hxT⟩, hxU⟩)
          · exact Or.inl (Or.inr ⟨⟨hxS, hxT⟩, hxU⟩)
        · by_cases hxU : x ∈ U
          · exact Or.inr ⟨⟨hxS, hxU⟩, hxT⟩
          · exact (hnoS x hxS hxT hxU).elim
      · intro h
        rcases h with h | h
        · rcases h with ⟨⟨hxS, hxT⟩, hxU⟩ | ⟨⟨hxS, hxT⟩, hxU⟩
          · exact hxS
          · exact hxS
        · exact h.1.1
    have hTdec : T = (D ∪ A) ∪ C := by
      ext x
      simp only [D, A, C, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      constructor
      · intro hxT
        by_cases hxS : x ∈ S
        · by_cases hxU : x ∈ U
          · exact Or.inl (Or.inl ⟨⟨hxS, hxT⟩, hxU⟩)
          · exact Or.inl (Or.inr ⟨⟨hxS, hxT⟩, hxU⟩)
        · by_cases hxU : x ∈ U
          · exact Or.inr ⟨⟨hxT, hxU⟩, hxS⟩
          · exact (hnoT x hxT hxS hxU).elim
      · intro h
        rcases h with h | h
        · rcases h with ⟨⟨hxS, hxT⟩, hxU⟩ | ⟨⟨hxS, hxT⟩, hxU⟩
          · exact hxT
          · exact hxT
        · exact h.1.1
    have hUdec : U = (D ∪ B) ∪ C := by
      ext x
      simp only [D, B, C, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      constructor
      · intro hxU
        by_cases hxS : x ∈ S
        · by_cases hxT : x ∈ T
          · exact Or.inl (Or.inl ⟨⟨hxS, hxT⟩, hxU⟩)
          · exact Or.inl (Or.inr ⟨⟨hxS, hxU⟩, hxT⟩)
        · by_cases hxT : x ∈ T
          · exact Or.inr ⟨⟨hxT, hxU⟩, hxS⟩
          · exact (hnoU x hxU hxS hxT).elim
      · intro h
        rcases h with h | h
        · rcases h with ⟨⟨hxS, hxT⟩, hxU⟩ | ⟨⟨hxS, hxU⟩, hxT⟩
          · exact hxU
          · exact hxU
        · exact h.1.2
    have hDA : Disjoint D A := by
      rw [Finset.disjoint_left]
      intro x hxD hxA
      have hxD' : x ∈ S ∧ x ∈ T ∧ x ∈ U := by simpa [D] using hxD
      have hxA' : (x ∈ S ∧ x ∈ T) ∧ x ∉ U := by simpa [A] using hxA
      exact hxA'.2 hxD'.2.2
    have hDAB : Disjoint (D ∪ A) B := by
      rw [Finset.disjoint_left]
      intro x hxDA hxB
      have hxB' : (x ∈ S ∧ x ∈ U) ∧ x ∉ T := by simpa [B] using hxB
      rcases Finset.mem_union.mp hxDA with hxD | hxA
      · have hxD' : x ∈ S ∧ x ∈ T ∧ x ∈ U := by simpa [D] using hxD
        exact hxB'.2 hxD'.2.1
      · have hxA' : (x ∈ S ∧ x ∈ T) ∧ x ∉ U := by simpa [A] using hxA
        exact hxB'.2 hxA'.1.2
    have hDB : Disjoint D B := by
      rw [Finset.disjoint_left]
      intro x hxD hxB
      have hxD' : x ∈ S ∧ x ∈ T ∧ x ∈ U := by simpa [D] using hxD
      have hxB' : (x ∈ S ∧ x ∈ U) ∧ x ∉ T := by simpa [B] using hxB
      exact hxB'.2 hxD'.2.1
    have hDAC : Disjoint (D ∪ A) C := by
      rw [Finset.disjoint_left]
      intro x hxDA hxC
      have hxC' : (x ∈ T ∧ x ∈ U) ∧ x ∉ S := by simpa [C] using hxC
      rcases Finset.mem_union.mp hxDA with hxD | hxA
      · have hxD' : x ∈ S ∧ x ∈ T ∧ x ∈ U := by simpa [D] using hxD
        exact hxC'.2 hxD'.1
      · have hxA' : (x ∈ S ∧ x ∈ T) ∧ x ∉ U := by simpa [A] using hxA
        exact hxC'.2 hxA'.1.1
    have hDBC : Disjoint (D ∪ B) C := by
      rw [Finset.disjoint_left]
      intro x hxDB hxC
      have hxC' : (x ∈ T ∧ x ∈ U) ∧ x ∉ S := by simpa [C] using hxC
      rcases Finset.mem_union.mp hxDB with hxD | hxB
      · have hxD' : x ∈ S ∧ x ∈ T ∧ x ∈ U := by simpa [D] using hxD
        exact hxC'.2 hxD'.1
      · have hxB' : (x ∈ S ∧ x ∈ U) ∧ x ∉ T := by simpa [B] using hxB
        exact hxC'.2 hxB'.1.1
    have hScard : S.card = D.card + A.card + B.card := by
      rw [hSdec, Finset.card_union_of_disjoint hDAB,
        Finset.card_union_of_disjoint hDA]
    have hTcard : T.card = D.card + A.card + C.card := by
      rw [hTdec, Finset.card_union_of_disjoint hDAC,
        Finset.card_union_of_disjoint hDA]
    have hUcard : U.card = D.card + B.card + C.card := by
      rw [hUdec, Finset.card_union_of_disjoint hDBC,
        Finset.card_union_of_disjoint hDB]
    have hABC : A.card = B.card ∧ B.card = C.card := by omega
    have hApos : 0 < A.card := by
      by_contra hA
      have hAz : A = ∅ := Finset.card_eq_zero.mp (by omega)
      have hBz : B = ∅ := Finset.card_eq_zero.mp (by omega)
      have hCz : C = ∅ := Finset.card_eq_zero.mp (by omega)
      apply hST
      rw [hSdec, hTdec, hAz, hBz, hCz]
    have hBpos : 0 < B.card := by omega
    have hCpos : 0 < C.card := by omega
    rcases Finset.card_pos.mp hApos with ⟨a, haA⟩
    rcases Finset.card_pos.mp hBpos with ⟨b, hbB⟩
    rcases Finset.card_pos.mp hCpos with ⟨c, hcC⟩
    have haA' : (a ∈ S ∧ a ∈ T) ∧ a ∉ U := by simpa [A] using haA
    have hbB' : (b ∈ S ∧ b ∈ U) ∧ b ∉ T := by simpa [B] using hbB
    have hcC' : (c ∈ T ∧ c ∈ U) ∧ c ∉ S := by simpa [C] using hcC
    have haS : a ∈ S := haA'.1.1
    have haT : a ∈ T := haA'.1.2
    have haU : a ∉ U := haA'.2
    have hbS : b ∈ S := hbB'.1.1
    have hbU : b ∈ U := hbB'.1.2
    have hbT : b ∉ T := hbB'.2
    have hcT : c ∈ T := hcC'.1.1
    have hcU : c ∈ U := hcC'.1.2
    have hcS : c ∉ S := hcC'.2
    have hab : a ≠ b := by intro e; subst b; exact hbT haT
    have hac : a ≠ c := by intro e; subst c; exact hcS haS
    have hbc : b ≠ c := by intro e; subst c; exact hcS hbS
    let u : ι → ℝ := fun x =>
      if x = a then 1 else if x = b then 2 else if x = c then 3 else 0
    have hz := hcol u
    simp only [monomialPoint] at hz
    rw [monomial_specialize3 S a b c hab hac hbc,
      monomial_specialize3 T a b c hab hac hbc,
      monomial_specialize3 U a b c hab hac hbc] at hz
    norm_num [Collinear, CollinearDet, ProductModel.toPoint, linearFactor,
      haS, haT, haU, hbS, hbT, hbU, hcS, hcT, hcU] at hz

theorem identicallyCollinear_iff_star3
    {ι : Type*} [DecidableEq ι]
    {S T U : Finset ι}
    (hSTcard : S.card = T.card) (hSUcard : S.card = U.card)
    (hST : S ≠ T) (hSU : S ≠ U) (hTU : T ≠ U) :
    IdenticallyCollinear S T U ↔ IsStar3 S T U := by
  constructor
  · exact identicallyCollinear_isStar3 hSTcard hSUcard hST hSU hTU
  · exact star3_identicallyCollinear

theorem monomial_ne_zero {ι : Type*} [DecidableEq ι]
    (u : ι → ℝ) (S : Finset ι) : monomial u S ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [monomial]
  | @insert x S hx ih =>
      rw [monomial_insert u S x hx]
      exact mul_ne_zero ih (linearFactor_ne_zero (u x))

theorem monomial_update_of_notMem {ι : Type*} [DecidableEq ι]
    (u : ι → ℝ) (i : ι) (v : ℝ) (S : Finset ι) (hi : i ∉ S) :
    monomial (Function.update u i v) S = monomial u S := by
  apply Finset.prod_congr rfl
  intro x hx
  have hxi : x ≠ i := by
    intro e
    subst x
    exact hi hx
  simp [monomial, Function.update, hxi]

theorem monomial_update_of_mem {ι : Type*} [DecidableEq ι]
    (u : ι → ℝ) (i : ι) (v : ℝ) (S : Finset ι) (hi : i ∈ S) :
    monomial (Function.update u i v) S =
      monomial u (S.erase i) * linearFactor v := by
  rw [← Finset.insert_erase hi,
    monomial_insert (Function.update u i v) (S.erase i) i (by simp),
    monomial_update_of_notMem u i v (S.erase i) (by simp)]
  simp

/-- Three distinct points cannot lie with three distinct points of a fixed line
on a generalized circle for three different positions of the moving point.
This is the exact degree-two intersection calculation used in the
exclusive-index circle case. -/
theorem collinear_of_three_concyclic_on_scaled_line
    (c q r s : ℂ) (hc : c ≠ 0)
    (h0 : Concyclic (ProductModel.toPoint (c * linearFactor 0))
      (ProductModel.toPoint q) (ProductModel.toPoint r) (ProductModel.toPoint s))
    (h1 : Concyclic (ProductModel.toPoint (c * linearFactor 1))
      (ProductModel.toPoint q) (ProductModel.toPoint r) (ProductModel.toPoint s))
    (h2 : Concyclic (ProductModel.toPoint (c * linearFactor 2))
      (ProductModel.toPoint q) (ProductModel.toPoint r) (ProductModel.toPoint s)) :
    Collinear (ProductModel.toPoint q) (ProductModel.toPoint r)
      (ProductModel.toPoint s) := by
  simp only [Concyclic, ConcyclicDet, xCoord, yCoord, ProductModel.toPoint,
    linearFactor, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.one_re, Complex.one_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im] at h0 h1 h2
  norm_num at h0 h1 h2
  simp only [Collinear, CollinearDet, xCoord, yCoord, ProductModel.toPoint]
  have hcns : c.re ^ 2 + c.im ^ 2 ≠ 0 := by
    simpa [Complex.ext_iff, Complex.normSq_apply, pow_two] using
      (mt Complex.normSq_eq_zero.mp hc)
  have hlead2 :
      2 * (c.re ^ 2 + c.im ^ 2) *
        ((r.re - q.re) * (s.im - q.im) -
          (r.im - q.im) * (s.re - q.re)) = 0 := by
    linear_combination -h2 + 2 * h1 - h0
  have hlead :
      (c.re ^ 2 + c.im ^ 2) *
        ((r.re - q.re) * (s.im - q.im) -
          (r.im - q.im) * (s.re - q.re)) = 0 := by
    linarith
  exact (mul_eq_zero.mp hlead).resolve_left hcns

/-- If one parameter occurs in only the first of four product monomials, an
identical generalized-circle relation forces the other three monomials to be
identically collinear. -/
theorem identicallyConcyclic_other_three_collinear_of_exclusive_first
    {ι : Type*} [DecidableEq ι]
    {S T U V : Finset ι} {i : ι}
    (hiS : i ∈ S) (hiT : i ∉ T) (hiU : i ∉ U) (hiV : i ∉ V)
    (hcircle : IdenticallyConcyclic S T U V) :
    IdenticallyCollinear T U V := by
  intro u
  have h0 := hcircle (Function.update u i 0)
  have h1 := hcircle (Function.update u i 1)
  have h2 := hcircle (Function.update u i 2)
  simp only [monomialPoint] at h0 h1 h2
  rw [monomial_update_of_mem u i 0 S hiS,
    monomial_update_of_notMem u i 0 T hiT,
    monomial_update_of_notMem u i 0 U hiU,
    monomial_update_of_notMem u i 0 V hiV] at h0
  rw [monomial_update_of_mem u i 1 S hiS,
    monomial_update_of_notMem u i 1 T hiT,
    monomial_update_of_notMem u i 1 U hiU,
    monomial_update_of_notMem u i 1 V hiV] at h1
  rw [monomial_update_of_mem u i 2 S hiS,
    monomial_update_of_notMem u i 2 T hiT,
    monomial_update_of_notMem u i 2 U hiU,
    monomial_update_of_notMem u i 2 V hiV] at h2
  exact collinear_of_three_concyclic_on_scaled_line
    (monomial u (S.erase i)) (monomial u T) (monomial u U) (monomial u V)
    (monomial_ne_zero u (S.erase i)) h0 h1 h2

/-- The occurrence-one case of the reverse generalized-circle
classification. -/
theorem identicallyConcyclic_isStar4_of_exclusive_first
    {ι : Type*} [DecidableEq ι]
    {S T U V : Finset ι} {i : ι}
    (hiS : i ∈ S) (hiT : i ∉ T) (hiU : i ∉ U) (hiV : i ∉ V)
    (hSTcard : S.card = T.card) (hSUcard : S.card = U.card)
    (hSVcard : S.card = V.card)
    (hST : S ≠ T) (hSU : S ≠ U) (hSV : S ≠ V)
    (hTU : T ≠ U) (hTV : T ≠ V) (hUV : U ≠ V)
    (hcircle : IdenticallyConcyclic S T U V) :
    IsStar4 S T U V := by
  have hTcardU : T.card = U.card := hSTcard.symm.trans hSUcard
  have hTcardV : T.card = V.card := hSTcard.symm.trans hSVcard
  have hcol : IdenticallyCollinear T U V :=
    identicallyConcyclic_other_three_collinear_of_exclusive_first
      hiS hiT hiU hiV hcircle
  rcases identicallyCollinear_isStar3 hTcardU hTcardV hTU hTV hUV hcol with
    ⟨R, b, c, d, hbR, hcR, hdR, hbc, hbd, hcd, hT, hU, hV⟩
  have hiR : i ∉ R := by
    intro hiR
    exact hiT (hT.symm ▸ Finset.mem_insert_of_mem hiR)
  have hib : i ≠ b := by
    intro e
    subst b
    exact hiT (hT.symm ▸ Finset.mem_insert_self i R)
  have hic : i ≠ c := by
    intro e
    subst c
    exact hiU (hU.symm ▸ Finset.mem_insert_self i R)
  have hid : i ≠ d := by
    intro e
    subst d
    exact hiV (hV.symm ▸ Finset.mem_insert_self i R)
  have hRS : R ⊆ S := by
    intro k hkR
    by_contra hkS
    have hki : k ≠ i := by intro e; subst k; exact hiR hkR
    have hkb : k ≠ b := by intro e; subst k; exact hbR hkR
    have hkc : k ≠ c := by intro e; subst k; exact hcR hkR
    have hkd : k ≠ d := by intro e; subst k; exact hdR hkR
    have hkT : k ∈ T := hT.symm ▸ Finset.mem_insert_of_mem hkR
    have hkU : k ∈ U := hU.symm ▸ Finset.mem_insert_of_mem hkR
    have hkV : k ∈ V := hV.symm ▸ Finset.mem_insert_of_mem hkR
    have hbT : b ∈ T := hT.symm ▸ Finset.mem_insert_self b R
    have hbU : b ∉ U := by
      rw [hU]
      simp [hbR, hbc]
    have hbV : b ∉ V := by
      rw [hV]
      simp [hbR, hbd]
    have hcT : c ∉ T := by
      rw [hT]
      simp [hcR, hbc.symm]
    have hcU : c ∈ U := hU.symm ▸ Finset.mem_insert_self c R
    have hcV : c ∉ V := by
      rw [hV]
      simp [hcR, hcd]
    have hdT : d ∉ T := by
      rw [hT]
      simp [hdR, hbd.symm]
    have hdU : d ∉ U := by
      rw [hU]
      simp [hdR, hcd.symm]
    have hdV : d ∈ V := hV.symm ▸ Finset.mem_insert_self d R
    by_cases hbS : b ∈ S <;> by_cases hcS : c ∈ S <;> by_cases hdS : d ∈ S
    all_goals
      let u : ι → ℝ := fun x =>
        if x = i then 1 else if x = k then 2 else if x = b then 3 else
        if x = c then 4 else if x = d then 5 else 0
      have hz := hcircle u
      simp only [monomialPoint] at hz
      rw [monomial_specialize5 S i k b c d hki.symm hib hic hid
          hkb hkc hkd hbc hbd hcd,
        monomial_specialize5 T i k b c d hki.symm hib hic hid
          hkb hkc hkd hbc hbd hcd,
        monomial_specialize5 U i k b c d hki.symm hib hic hid
          hkb hkc hkd hbc hbd hcd,
        monomial_specialize5 V i k b c d hki.symm hib hic hid
          hkb hkc hkd hbc hbd hcd] at hz
      norm_num [Concyclic, ConcyclicDet, ProductModel.toPoint, linearFactor,
        hiS, hiT, hiU, hiV, hkS, hkT, hkU, hkV,
        hbS, hbT, hbU, hbV, hcS, hcT, hcU, hcV, hdS, hdT, hdU, hdV] at hz
  have hRcard : R.card + 1 = S.card := by
    have := Finset.card_insert_of_notMem hbR
    rw [← hT] at this
    omega
  have hins : insert i R ⊆ S := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxR
    · exact hiS
    · exact hRS hxR
  have hSeq : S = insert i R := by
    symm
    exact Finset.eq_of_subset_of_card_le hins (by
      rw [Finset.card_insert_of_notMem hiR]
      omega)
  exact ⟨R, i, b, c, d, hiR, hbR, hcR, hdR,
    hib, hic, hid, hbc, hbd, hcd, hSeq, hT, hU, hV⟩



private def raw3 (p q r : ℂ) : ℝ :=
  p.re * (q.im * Complex.normSq r - Complex.normSq q * r.im) -
  p.im * (q.re * Complex.normSq r - Complex.normSq q * r.re) +
  Complex.normSq p * (q.re * r.im - q.im * r.re)

private def raw4 (p q r s : ℂ) : ℝ :=
  raw3 q r s - raw3 p r s + raw3 p q s - raw3 p q r

private theorem raw4_eq (p q r s : ℂ) :
    raw4 p q r s = ConcyclicDet (ProductModel.toPoint p)
      (ProductModel.toPoint q) (ProductModel.toPoint r)
      (ProductModel.toPoint s) := by
  simp only [raw4, raw3, ConcyclicDet, xCoord, yCoord,
    ProductModel.toPoint, Complex.normSq_apply]
  ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem concyclic_inv (p q r s : ℂ)
    (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0)
    (h : Concyclic (ProductModel.toPoint p) (ProductModel.toPoint q)
      (ProductModel.toPoint r) (ProductModel.toPoint s)) :
    Concyclic (ProductModel.toPoint p⁻¹) (ProductModel.toPoint q⁻¹)
      (ProductModel.toPoint r⁻¹) (ProductModel.toPoint s⁻¹) := by
  have hp' : p.re ^ 2 + p.im ^ 2 ≠ 0 := by
    simpa [Complex.ext_iff, Complex.normSq_apply, pow_two] using
      (mt Complex.normSq_eq_zero.mp hp)
  have hq' : q.re ^ 2 + q.im ^ 2 ≠ 0 := by
    simpa [Complex.ext_iff, Complex.normSq_apply, pow_two] using
      (mt Complex.normSq_eq_zero.mp hq)
  have hr' : r.re ^ 2 + r.im ^ 2 ≠ 0 := by
    simpa [Complex.ext_iff, Complex.normSq_apply, pow_two] using
      (mt Complex.normSq_eq_zero.mp hr)
  have hs' : s.re ^ 2 + s.im ^ 2 ≠ 0 := by
    simpa [Complex.ext_iff, Complex.normSq_apply, pow_two] using
      (mt Complex.normSq_eq_zero.mp hs)
  simp only [Concyclic] at h ⊢
  rw [← raw4_eq] at h ⊢
  simp only [raw4, raw3, Complex.inv_re, Complex.inv_im,
    Complex.normSq_apply] at h ⊢
  field_simp [hp', hq', hr', hs']
  ring_nf at h ⊢
  linear_combination h

theorem monomial_sdiff_eq_mul_inv {i : Type*} [DecidableEq i]
    (u : i → ℝ) (S Q : Finset i) (hSQ : S ⊆ Q) :
    monomial u (Q \ S) = monomial u Q * (monomial u S)⁻¹ := by
  have hp : monomial u (Q \ S) * monomial u S = monomial u Q := by
    simpa only [monomial] using
      (Finset.prod_sdiff
        (f := fun j => 1 + Complex.I * (u j : ℂ)) hSQ)
  rw [← hp, mul_assoc, mul_inv_cancel₀ (monomial_ne_zero u S), mul_one]

theorem identicallyConcyclic_complements {i : Type*} [DecidableEq i]
    {S T U V Q : Finset i}
    (hSQ : S ⊆ Q) (hTQ : T ⊆ Q) (hUQ : U ⊆ Q) (hVQ : V ⊆ Q)
    (h : IdenticallyConcyclic S T U V) :
    IdenticallyConcyclic (Q \ S) (Q \ T) (Q \ U) (Q \ V) := by
  intro u
  have hi := concyclic_inv (monomial u S) (monomial u T)
    (monomial u U) (monomial u V)
    (monomial_ne_zero u S) (monomial_ne_zero u T)
    (monomial_ne_zero u U) (monomial_ne_zero u V) (h u)
  have hm := concyclic_mul_left (monomial u Q)
    (monomial u S)⁻¹ (monomial u T)⁻¹
    (monomial u U)⁻¹ (monomial u V)⁻¹ hi
  simpa only [monomialPoint, monomial_sdiff_eq_mul_inv u S Q hSQ,
    monomial_sdiff_eq_mul_inv u T Q hTQ, monomial_sdiff_eq_mul_inv u U Q hUQ,
    monomial_sdiff_eq_mul_inv u V Q hVQ] using hm

theorem star4_complements_isTop4 {i : Type*} [DecidableEq i]
    {S T U V Q : Finset i}
    (hSQ : S ⊆ Q) (hTQ : T ⊆ Q) (hUQ : U ⊆ Q) (hVQ : V ⊆ Q)
    (hstar : IsStar4 (Q \ S) (Q \ T) (Q \ U) (Q \ V)) :
    IsTop4 S T U V := by
  rcases hstar with ⟨R, a, b, c, d, haR, hbR, hcR, hdR,
    hab, hac, had, hbc, hbd, hcd, hSc, hTc, hUc, hVc⟩
  let P := Q \ R
  have haQ : a ∈ Q := by
    have : a ∈ Q \ S := hSc.symm ▸ Finset.mem_insert_self a R
    exact (Finset.mem_sdiff.mp this).1
  have hbQ : b ∈ Q := by
    have : b ∈ Q \ T := hTc.symm ▸ Finset.mem_insert_self b R
    exact (Finset.mem_sdiff.mp this).1
  have hcQ : c ∈ Q := by
    have : c ∈ Q \ U := hUc.symm ▸ Finset.mem_insert_self c R
    exact (Finset.mem_sdiff.mp this).1
  have hdQ : d ∈ Q := by
    have : d ∈ Q \ V := hVc.symm ▸ Finset.mem_insert_self d R
    exact (Finset.mem_sdiff.mp this).1
  have haP : a ∈ P := by simp [P, haQ, haR]
  have hbP : b ∈ P := by simp [P, hbQ, hbR]
  have hcP : c ∈ P := by simp [P, hcQ, hcR]
  have hdP : d ∈ P := by simp [P, hdQ, hdR]
  have recover (X : Finset i) (z : i) (hzR : z ∉ R)
      (hXQ : X ⊆ Q) (hc : Q \ X = insert z R) : X = P.erase z := by
    ext x
    have hmem : (x ∈ Q ∧ x ∉ X) ↔ x = z ∨ x ∈ R := by
      simpa only [Finset.mem_sdiff, Finset.mem_insert] using
        (Finset.ext_iff.mp hc x)
    simp only [P, Finset.mem_erase, Finset.mem_sdiff]
    constructor
    · intro hxX
      refine ⟨?_, hXQ hxX, ?_⟩
      · intro hxz
        subst x
        exact (hmem.mpr (Or.inl rfl)).2 hxX
      · intro hxR
        exact (hmem.mpr (Or.inr hxR)).2 hxX
    · rintro ⟨hxz, hxQ, hxR⟩
      by_contra hxX
      rcases hmem.mp ⟨hxQ, hxX⟩ with h | h
      · exact hxz h
      · exact hxR h
  have hS : S = P.erase a := recover S a haR hSQ hSc
  have hT : T = P.erase b := recover T b hbR hTQ hTc
  have hU : U = P.erase c := recover U c hcR hUQ hUc
  have hV : V = P.erase d := recover V d hdR hVQ hVc
  exact ⟨P, a, b, c, d, haP, hbP, hcP, hdP,
    hab, hac, had, hbc, hbd, hcd, hS, hT, hU, hV⟩

theorem concyclic_rotate (p q r s : Point) :
    Concyclic p q r s ↔ Concyclic q r s p := by
  rcases p with ⟨px, py⟩
  rcases q with ⟨qx, qy⟩
  rcases r with ⟨rx, ry⟩
  rcases s with ⟨sx, sy⟩
  simp only [Concyclic, ConcyclicDet, xCoord, yCoord]
  constructor <;> intro h <;> linear_combination -h

theorem identicallyConcyclic_rotate {i : Type*} {S T U V : Finset i}
    (h : IdenticallyConcyclic S T U V) :
    IdenticallyConcyclic T U V S := by
  intro u
  exact (concyclic_rotate _ _ _ _).mp (h u)

theorem star4_rotate {i : Type*} [DecidableEq i] {S T U V : Finset i}
    (h : IsStar4 S T U V) : IsStar4 T U V S := by
  rcases h with ⟨R, a, b, c, d, ha, hb, hc, hd,
    hab, hac, had, hbc, hbd, hcd, hS, hT, hU, hV⟩
  exact ⟨R, b, c, d, a, hb, hc, hd, ha,
    hbc, hbd, hab.symm, hcd, hac.symm, had.symm, hT, hU, hV, hS⟩

theorem identicallyConcyclic_isStar4_of_occursOnce {i : Type*} [DecidableEq i]
    {S T U V : Finset i}
    (hSTcard : S.card = T.card) (hSUcard : S.card = U.card)
    (hSVcard : S.card = V.card)
    (hST : S ≠ T) (hSU : S ≠ U) (hSV : S ≠ V)
    (hTU : T ≠ U) (hTV : T ≠ V) (hUV : U ≠ V)
    (hcircle : IdenticallyConcyclic S T U V)
    (hex : ∃ x : i,
      (x ∈ S ∧ x ∉ T ∧ x ∉ U ∧ x ∉ V) ∨
      (x ∈ T ∧ x ∉ S ∧ x ∉ U ∧ x ∉ V) ∨
      (x ∈ U ∧ x ∉ S ∧ x ∉ T ∧ x ∉ V) ∨
      (x ∈ V ∧ x ∉ S ∧ x ∉ T ∧ x ∉ U)) :
    IsStar4 S T U V := by
  have hTUcard : T.card = U.card := hSTcard.symm.trans hSUcard
  have hTVcard : T.card = V.card := hSTcard.symm.trans hSVcard
  have hUVcard : U.card = V.card := hSUcard.symm.trans hSVcard
  rcases hex with ⟨x, hx | hx | hx | hx⟩
  · exact identicallyConcyclic_isStar4_of_exclusive_first
      hx.1 hx.2.1 hx.2.2.1 hx.2.2.2 hSTcard hSUcard hSVcard
      hST hSU hSV hTU hTV hUV hcircle
  · have hs := identicallyConcyclic_isStar4_of_exclusive_first
      hx.1 hx.2.2.1 hx.2.2.2 hx.2.1 hTUcard hTVcard hSTcard.symm
      hTU hTV hST.symm hUV hSU.symm hSV.symm
      (identicallyConcyclic_rotate hcircle)
    exact star4_rotate (star4_rotate (star4_rotate hs))
  · have hs := identicallyConcyclic_isStar4_of_exclusive_first
      hx.1 hx.2.2.2 hx.2.1 hx.2.2.1 hUVcard hSUcard.symm
      (hSUcard.symm.trans hSTcard)
      hUV hSU.symm hTU.symm hSV.symm hTV.symm hST
      (identicallyConcyclic_rotate (identicallyConcyclic_rotate hcircle))
    exact star4_rotate (star4_rotate hs)
  · have hs := identicallyConcyclic_isStar4_of_exclusive_first
      hx.1 hx.2.1 hx.2.2.1 hx.2.2.2 hSVcard.symm
      (hSVcard.symm.trans hSTcard) (hSVcard.symm.trans hSUcard)
      hSV.symm hTV.symm hUV.symm hST hSU hTU
      (identicallyConcyclic_rotate
        (identicallyConcyclic_rotate (identicallyConcyclic_rotate hcircle)))
    exact star4_rotate hs

private def occursOnce4 {i : Type*} [DecidableEq i]
    (S T U V : Finset i) (x : i) : Prop :=
  (x ∈ S ∧ x ∉ T ∧ x ∉ U ∧ x ∉ V) ∨
  (x ∈ T ∧ x ∉ S ∧ x ∉ U ∧ x ∉ V) ∨
  (x ∈ U ∧ x ∉ S ∧ x ∉ T ∧ x ∉ V) ∨
  (x ∈ V ∧ x ∉ S ∧ x ∉ T ∧ x ∉ U)

private def occursThree4 {i : Type*} [DecidableEq i]
    (S T U V : Finset i) (x : i) : Prop :=
  (x ∉ S ∧ x ∈ T ∧ x ∈ U ∧ x ∈ V) ∨
  (x ∉ T ∧ x ∈ S ∧ x ∈ U ∧ x ∈ V) ∨
  (x ∉ U ∧ x ∈ S ∧ x ∈ T ∧ x ∈ V) ∨
  (x ∉ V ∧ x ∈ S ∧ x ∈ T ∧ x ∈ U)

private theorem membership_patterns_of_no_one_or_three {i : Type*} [DecidableEq i]
    (S T U V : Finset i)
    (hno1 : ¬ ∃ x, occursOnce4 S T U V x)
    (hno3 : ¬ ∃ x, occursThree4 S T U V x)
    (x : i) (hx : x ∈ S ∨ x ∈ T ∨ x ∈ U ∨ x ∈ V) :
    (x ∈ S ∧ x ∈ T ∧ x ∈ U ∧ x ∈ V) ∨
    (x ∈ S ∧ x ∈ T ∧ x ∉ U ∧ x ∉ V) ∨
    (x ∈ S ∧ x ∈ U ∧ x ∉ T ∧ x ∉ V) ∨
    (x ∈ S ∧ x ∈ V ∧ x ∉ T ∧ x ∉ U) ∨
    (x ∈ T ∧ x ∈ U ∧ x ∉ S ∧ x ∉ V) ∨
    (x ∈ T ∧ x ∈ V ∧ x ∉ S ∧ x ∉ U) ∨
    (x ∈ U ∧ x ∈ V ∧ x ∉ S ∧ x ∉ T) := by
  have hn1 : ¬ occursOnce4 S T U V x := by
    intro h; exact hno1 ⟨x, h⟩
  have hn3 : ¬ occursThree4 S T U V x := by
    intro h; exact hno3 ⟨x, h⟩
  by_cases hs : x ∈ S <;> by_cases ht : x ∈ T <;>
    by_cases hu : x ∈ U <;> by_cases hv : x ∈ V <;>
    simp_all [occursOnce4, occursThree4]

set_option maxRecDepth 10000 in
private theorem monomial_specialize2 {i : Type*} [DecidableEq i]
    (S : Finset i) (a b : i) (hab : a ≠ b) :
    monomial (fun x => if x = a then 1 else if x = b then 2 else 0) S =
      (if a ∈ S then linearFactor 1 else 1) *
      (if b ∈ S then linearFactor 2 else 1) := by
  induction S using Finset.induction_on with
  | empty => simp [monomial]
  | @insert x S hx ih =>
      rw [monomial_insert _ S x hx, ih]
      by_cases hxa : x = a
      · subst x
        simp [hab, hab.symm, hx] <;>
          (by_cases haS : a ∈ S <;> by_cases hbS : b ∈ S <;>
            simp_all <;> ring)
      by_cases hxb : x = b
      · subst x
        simp [hab, hab.symm, hx] <;>
          (by_cases haS : a ∈ S <;> by_cases hbS : b ∈ S <;>
            simp_all <;> ring)
      simp [hxa, Ne.symm hxa, hxb, Ne.symm hxb, linearFactor, hx]

private theorem identity_false_of_pair_patterns {i : Type*} [DecidableEq i]
    {S T U V : Finset i} {a b : i}
    (haS : a ∈ S) (haT : a ∈ T) (haU : a ∉ U) (haV : a ∉ V)
    (hbS : b ∈ S) (hbT : b ∉ T) (hbU : b ∈ U) (hbV : b ∉ V)
    (hcircle : IdenticallyConcyclic S T U V) : False := by
  have hab : a ≠ b := by intro e; subst b; exact hbT haT
  let u : i → ℝ := fun x => if x = a then 1 else if x = b then 2 else 0
  have hz := hcircle u
  simp only [monomialPoint] at hz
  rw [monomial_specialize2 S a b hab,
    monomial_specialize2 T a b hab,
    monomial_specialize2 U a b hab,
    monomial_specialize2 V a b hab] at hz
  norm_num [Concyclic, ConcyclicDet, ProductModel.toPoint, linearFactor,
    haS, haT, haU, haV, hbS, hbT, hbU, hbV] at hz

theorem concyclic_swap_middle (p q r s : Point) :
    Concyclic p q r s ↔ Concyclic p r q s := by
  rcases p with ⟨px, py⟩
  rcases q with ⟨qx, qy⟩
  rcases r with ⟨rx, ry⟩
  rcases s with ⟨sx, sy⟩
  simp only [Concyclic, ConcyclicDet, xCoord, yCoord]
  constructor <;> intro h <;> linear_combination -h

theorem concyclic_swap_last (p q r s : Point) :
    Concyclic p q r s ↔ Concyclic p q s r := by
  rcases p with ⟨px, py⟩
  rcases q with ⟨qx, qy⟩
  rcases r with ⟨rx, ry⟩
  rcases s with ⟨sx, sy⟩
  simp only [Concyclic, ConcyclicDet, xCoord, yCoord]
  constructor <;> intro h <;> linear_combination -h

theorem identicallyConcyclic_swap_middle {i : Type*} {S T U V : Finset i}
    (h : IdenticallyConcyclic S T U V) : IdenticallyConcyclic S U T V := by
  intro u
  exact (concyclic_swap_middle _ _ _ _).mp (h u)

theorem identicallyConcyclic_swap_last {i : Type*} {S T U V : Finset i}
    (h : IdenticallyConcyclic S T U V) : IdenticallyConcyclic S T V U := by
  intro u
  exact (concyclic_swap_last _ _ _ _).mp (h u)

private def blockG {i : Type*} [DecidableEq i]
    (S T U V : Finset i) := S ∩ T ∩ U ∩ V
private def blockA {i : Type*} [DecidableEq i]
    (S T U V : Finset i) := (S ∩ T) \ (U ∪ V)
private def blockB {i : Type*} [DecidableEq i]
    (S T U V : Finset i) := (S ∩ U) \ (T ∪ V)
private def blockC {i : Type*} [DecidableEq i]
    (S T U V : Finset i) := (S ∩ V) \ (T ∪ U)
private def blockD {i : Type*} [DecidableEq i]
    (S T U V : Finset i) := (T ∩ U) \ (S ∪ V)
private def blockE {i : Type*} [DecidableEq i]
    (S T U V : Finset i) := (T ∩ V) \ (S ∪ U)
private def blockF {i : Type*} [DecidableEq i]
    (S T U V : Finset i) := (U ∩ V) \ (S ∪ T)

set_option maxRecDepth 10000 in
private theorem pairBlocks_decompose {i : Type*} [DecidableEq i]
    (S T U V : Finset i)
    (hno1 : ¬ ∃ x, occursOnce4 S T U V x)
    (hno3 : ¬ ∃ x, occursThree4 S T U V x) :
    S = ((blockG S T U V ∪ blockA S T U V) ∪ blockB S T U V) ∪ blockC S T U V ∧
    T = ((blockG S T U V ∪ blockA S T U V) ∪ blockD S T U V) ∪ blockE S T U V ∧
    U = ((blockG S T U V ∪ blockB S T U V) ∪ blockD S T U V) ∪ blockF S T U V ∧
    V = ((blockG S T U V ∪ blockC S T U V) ∪ blockE S T U V) ∪ blockF S T U V := by
  have patt (x : i) (hx : x ∈ S ∨ x ∈ T ∨ x ∈ U ∨ x ∈ V) :=
    membership_patterns_of_no_one_or_three S T U V hno1 hno3 x hx
  repeat' apply And.intro
  all_goals
    ext x
    constructor
  · intro hxS
    rcases patt x (Or.inl hxS) with h | h | h | h | h | h | h <;>
      simp_all [blockG, blockA, blockB, blockC]
  · intro hx
    simp only [blockG, blockA, blockB, blockC, Finset.mem_union,
      Finset.mem_inter, Finset.mem_sdiff] at hx
    aesop
  · intro hxT
    rcases patt x (Or.inr (Or.inl hxT)) with h | h | h | h | h | h | h <;>
      simp_all [blockG, blockA, blockD, blockE]
  · intro hx
    simp only [blockG, blockA, blockD, blockE, Finset.mem_union,
      Finset.mem_inter, Finset.mem_sdiff] at hx
    aesop
  · intro hxU
    rcases patt x (Or.inr (Or.inr (Or.inl hxU))) with h | h | h | h | h | h | h <;>
      simp_all [blockG, blockB, blockD, blockF]
  · intro hx
    simp only [blockG, blockB, blockD, blockF, Finset.mem_union,
      Finset.mem_inter, Finset.mem_sdiff] at hx
    aesop
  · intro hxV
    rcases patt x (Or.inr (Or.inr (Or.inr hxV))) with h | h | h | h | h | h | h <;>
      simp_all [blockG, blockC, blockE, blockF]
  · intro hx
    simp only [blockG, blockC, blockE, blockF, Finset.mem_union,
      Finset.mem_inter, Finset.mem_sdiff] at hx
    aesop

set_option maxRecDepth 10000 in
private theorem pairBlocks_disjoint {i : Type*} [DecidableEq i]
    (S T U V : Finset i) :
    Disjoint (blockG S T U V) (blockA S T U V) ∧
    Disjoint (blockG S T U V ∪ blockA S T U V) (blockB S T U V) ∧
    Disjoint ((blockG S T U V ∪ blockA S T U V) ∪ blockB S T U V)
      (blockC S T U V) ∧
    Disjoint (blockG S T U V ∪ blockA S T U V) (blockD S T U V) ∧
    Disjoint ((blockG S T U V ∪ blockA S T U V) ∪ blockD S T U V)
      (blockE S T U V) ∧
    Disjoint (blockG S T U V) (blockB S T U V) ∧
    Disjoint (blockG S T U V ∪ blockB S T U V) (blockD S T U V) ∧
    Disjoint ((blockG S T U V ∪ blockB S T U V) ∪ blockD S T U V)
      (blockF S T U V) ∧
    Disjoint (blockG S T U V) (blockC S T U V) ∧
    Disjoint (blockG S T U V ∪ blockC S T U V) (blockE S T U V) ∧
    Disjoint ((blockG S T U V ∪ blockC S T U V) ∪ blockE S T U V)
      (blockF S T U V) := by
  repeat' apply And.intro
  all_goals
    rw [Finset.disjoint_left]
    simp only [blockG, blockA, blockB, blockC, blockD, blockE, blockF,
      Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    aesop

set_option maxRecDepth 100000 in
private theorem no_circle_identity_without_one_or_three {i : Type*} [DecidableEq i]
    {S T U V : Finset i}
    (hSTcard : S.card = T.card) (hSUcard : S.card = U.card)
    (hSVcard : S.card = V.card)
    (hST : S ≠ T) (hSU : S ≠ U) (hSV : S ≠ V)
    (hTU : T ≠ U) (hTV : T ≠ V) (hUV : U ≠ V)
    (hcircle : IdenticallyConcyclic S T U V)
    (hno1 : ¬ ∃ x, occursOnce4 S T U V x)
    (hno3 : ¬ ∃ x, occursThree4 S T U V x) : False := by
  let G := S ∩ T ∩ U ∩ V
  let A := (S ∩ T) \ (U ∪ V)
  let B := (S ∩ U) \ (T ∪ V)
  let C := (S ∩ V) \ (T ∪ U)
  let D := (T ∩ U) \ (S ∪ V)
  let E := (T ∩ V) \ (S ∪ U)
  let F := (U ∩ V) \ (S ∪ T)
  rcases pairBlocks_decompose S T U V hno1 hno3 with
    ⟨hS0, hT0, hU0, hV0⟩
  have hSdec : S = ((G ∪ A) ∪ B) ∪ C := by
    simpa only [G, A, B, C, blockG, blockA, blockB, blockC] using hS0
  have hTdec : T = ((G ∪ A) ∪ D) ∪ E := by
    simpa only [G, A, D, E, blockG, blockA, blockD, blockE] using hT0
  have hUdec : U = ((G ∪ B) ∪ D) ∪ F := by
    simpa only [G, B, D, F, blockG, blockB, blockD, blockF] using hU0
  have hVdec : V = ((G ∪ C) ∪ E) ∪ F := by
    simpa only [G, C, E, F, blockG, blockC, blockE, blockF] using hV0
  rcases pairBlocks_disjoint S T U V with
    ⟨hGA0, hGAB0, hGABC0, hGAD0, hGADE0, hGB0, hGBD0,
      hGBDF0, hGC0, hGCE0, hGCEF0⟩
  have hGA : Disjoint G A := by simpa only [G, A, blockG, blockA] using hGA0
  have hGAB : Disjoint (G ∪ A) B := by
    simpa only [G, A, B, blockG, blockA, blockB] using hGAB0
  have hGABC : Disjoint ((G ∪ A) ∪ B) C := by
    simpa only [G, A, B, C, blockG, blockA, blockB, blockC] using hGABC0
  have hGAD : Disjoint (G ∪ A) D := by
    simpa only [G, A, D, blockG, blockA, blockD] using hGAD0
  have hGADE : Disjoint ((G ∪ A) ∪ D) E := by
    simpa only [G, A, D, E, blockG, blockA, blockD, blockE] using hGADE0
  have hGB : Disjoint G B := by simpa only [G, B, blockG, blockB] using hGB0
  have hGBD : Disjoint (G ∪ B) D := by
    simpa only [G, B, D, blockG, blockB, blockD] using hGBD0
  have hGBDF : Disjoint ((G ∪ B) ∪ D) F := by
    simpa only [G, B, D, F, blockG, blockB, blockD, blockF] using hGBDF0
  have hGC : Disjoint G C := by simpa only [G, C, blockG, blockC] using hGC0
  have hGCE : Disjoint (G ∪ C) E := by
    simpa only [G, C, E, blockG, blockC, blockE] using hGCE0
  have hGCEF : Disjoint ((G ∪ C) ∪ E) F := by
    simpa only [G, C, E, F, blockG, blockC, blockE, blockF] using hGCEF0
  have hScard : S.card = G.card + A.card + B.card + C.card := by
    rw [hSdec, Finset.card_union_of_disjoint hGABC,
      Finset.card_union_of_disjoint hGAB,
      Finset.card_union_of_disjoint hGA]
  have hTcard : T.card = G.card + A.card + D.card + E.card := by
    rw [hTdec, Finset.card_union_of_disjoint hGADE,
      Finset.card_union_of_disjoint hGAD,
      Finset.card_union_of_disjoint hGA]
  have hUcard : U.card = G.card + B.card + D.card + F.card := by
    rw [hUdec, Finset.card_union_of_disjoint hGBDF,
      Finset.card_union_of_disjoint hGBD,
      Finset.card_union_of_disjoint hGB]
  have hVcard : V.card = G.card + C.card + E.card + F.card := by
    rw [hVdec, Finset.card_union_of_disjoint hGCEF,
      Finset.card_union_of_disjoint hGCE,
      Finset.card_union_of_disjoint hGC]
  have hAF : A.card = F.card := by omega
  have hBE : B.card = E.card := by omega
  have hCD : C.card = D.card := by omega
  have contraAB (ha : 0 < A.card) (hb : 0 < B.card) : False := by
    rcases Finset.card_pos.mp ha with ⟨a, haA⟩
    rcases Finset.card_pos.mp hb with ⟨b, hbB⟩
    have ha' : (a ∈ S ∧ a ∈ T) ∧ a ∉ U ∪ V := by simpa [A] using haA
    have hb' : (b ∈ S ∧ b ∈ U) ∧ b ∉ T ∪ V := by simpa [B] using hbB
    have hna : a ∉ U ∧ a ∉ V := by
      simpa only [Finset.mem_union, not_or] using ha'.2
    have hnb : b ∉ T ∧ b ∉ V := by
      simpa only [Finset.mem_union, not_or] using hb'.2
    exact identity_false_of_pair_patterns ha'.1.1 ha'.1.2
      hna.1 hna.2 hb'.1.1 hnb.1 hb'.1.2 hnb.2 hcircle
  have contraAC (ha : 0 < A.card) (hc : 0 < C.card) : False := by
    rcases Finset.card_pos.mp ha with ⟨a, haA⟩
    rcases Finset.card_pos.mp hc with ⟨c, hcC⟩
    have ha' : (a ∈ S ∧ a ∈ T) ∧ a ∉ U ∪ V := by simpa [A] using haA
    have hc' : (c ∈ S ∧ c ∈ V) ∧ c ∉ T ∪ U := by simpa [C] using hcC
    have hna : a ∉ U ∧ a ∉ V := by
      simpa only [Finset.mem_union, not_or] using ha'.2
    have hnc : c ∉ T ∧ c ∉ U := by
      simpa only [Finset.mem_union, not_or] using hc'.2
    exact identity_false_of_pair_patterns ha'.1.1 ha'.1.2
      hna.2 hna.1 hc'.1.1 hnc.1 hc'.1.2 hnc.2
      (identicallyConcyclic_swap_last hcircle)
  have contraBC (hb : 0 < B.card) (hc : 0 < C.card) : False := by
    rcases Finset.card_pos.mp hb with ⟨b, hbB⟩
    rcases Finset.card_pos.mp hc with ⟨c, hcC⟩
    have hb' : (b ∈ S ∧ b ∈ U) ∧ b ∉ T ∪ V := by simpa [B] using hbB
    have hc' : (c ∈ S ∧ c ∈ V) ∧ c ∉ T ∪ U := by simpa [C] using hcC
    have hnb : b ∉ T ∧ b ∉ V := by
      simpa only [Finset.mem_union, not_or] using hb'.2
    have hnc : c ∉ T ∧ c ∉ U := by
      simpa only [Finset.mem_union, not_or] using hc'.2
    exact identity_false_of_pair_patterns hb'.1.1 hb'.1.2
      hnb.2 hnb.1 hc'.1.1 hnc.2 hc'.1.2 hnc.1
      (identicallyConcyclic_swap_last (identicallyConcyclic_swap_middle hcircle))
  by_cases ha : 0 < A.card
  · by_cases hb : 0 < B.card
    · exact contraAB ha hb
    · by_cases hc : 0 < C.card
      · exact contraAC ha hc
      · have hB0 : B = ∅ := Finset.card_eq_zero.mp (by omega)
        have hC0 : C = ∅ := Finset.card_eq_zero.mp (by omega)
        have hE0 : E = ∅ := Finset.card_eq_zero.mp (by omega)
        have hD0 : D = ∅ := Finset.card_eq_zero.mp (by omega)
        apply hST
        rw [hSdec, hTdec, hB0, hC0, hD0, hE0]
  · by_cases hb : 0 < B.card
    · by_cases hc : 0 < C.card
      · exact contraBC hb hc
      · have hA0 : A = ∅ := Finset.card_eq_zero.mp (by omega)
        have hC0 : C = ∅ := Finset.card_eq_zero.mp (by omega)
        have hF0 : F = ∅ := Finset.card_eq_zero.mp (by omega)
        have hD0 : D = ∅ := Finset.card_eq_zero.mp (by omega)
        apply hSU
        rw [hSdec, hUdec, hA0, hC0, hD0, hF0]
        simp [Finset.union_assoc]
    · have hA0 : A = ∅ := Finset.card_eq_zero.mp (by omega)
      have hB0 : B = ∅ := Finset.card_eq_zero.mp (by omega)
      have hF0 : F = ∅ := Finset.card_eq_zero.mp (by omega)
      have hE0 : E = ∅ := Finset.card_eq_zero.mp (by omega)
      apply hSV
      rw [hSdec, hVdec, hA0, hB0, hE0, hF0]
      simp [Finset.union_assoc]

theorem identicallyConcyclic_isStar4_or_isTop4 {i : Type*} [DecidableEq i]
    {S T U V : Finset i}
    (hSTcard : S.card = T.card) (hSUcard : S.card = U.card)
    (hSVcard : S.card = V.card)
    (hST : S ≠ T) (hSU : S ≠ U) (hSV : S ≠ V)
    (hTU : T ≠ U) (hTV : T ≠ V) (hUV : U ≠ V)
    (hcircle : IdenticallyConcyclic S T U V) :
    IsStar4 S T U V ∨ IsTop4 S T U V := by
  by_cases hocc1 : ∃ x, occursOnce4 S T U V x
  · left
    apply identicallyConcyclic_isStar4_of_occursOnce hSTcard hSUcard hSVcard hST hSU hSV
      hTU hTV hUV hcircle
    simpa only [occursOnce4] using hocc1
  by_cases hocc3 : ∃ x, occursThree4 S T U V x
  · right
    let Q := ((S ∪ T) ∪ U) ∪ V
    have hSQ : S ⊆ Q := by intro x hx; simp [Q, hx]
    have hTQ : T ⊆ Q := by intro x hx; simp [Q, hx]
    have hUQ : U ⊆ Q := by intro x hx; simp [Q, hx]
    have hVQ : V ⊆ Q := by intro x hx; simp [Q, hx]
    have hcompcircle : IdenticallyConcyclic (Q \ S) (Q \ T) (Q \ U) (Q \ V) :=
      identicallyConcyclic_complements hSQ hTQ hUQ hVQ hcircle
    have hcST : (Q \ S).card = (Q \ T).card := by
      rw [Finset.card_sdiff, Finset.card_sdiff,
        Finset.inter_eq_left.mpr hSQ, Finset.inter_eq_left.mpr hTQ, hSTcard]
    have hcSU : (Q \ S).card = (Q \ U).card := by
      rw [Finset.card_sdiff, Finset.card_sdiff,
        Finset.inter_eq_left.mpr hSQ, Finset.inter_eq_left.mpr hUQ, hSUcard]
    have hcSV : (Q \ S).card = (Q \ V).card := by
      rw [Finset.card_sdiff, Finset.card_sdiff,
        Finset.inter_eq_left.mpr hSQ, Finset.inter_eq_left.mpr hVQ, hSVcard]
    have diff_ne (X Y : Finset i) (hXQ : X ⊆ Q) (hYQ : Y ⊆ Q)
        (hXY : X ≠ Y) : Q \ X ≠ Q \ Y := by
      intro h
      apply hXY
      rw [← Finset.sdiff_sdiff_eq_self hXQ,
        ← Finset.sdiff_sdiff_eq_self hYQ, h]
    have hcSTne := diff_ne S T hSQ hTQ hST
    have hcSUne := diff_ne S U hSQ hUQ hSU
    have hcSVne := diff_ne S V hSQ hVQ hSV
    have hcTUne := diff_ne T U hTQ hUQ hTU
    have hcTVne := diff_ne T V hTQ hVQ hTV
    have hcUVne := diff_ne U V hUQ hVQ hUV
    have hocc1c : ∃ x, occursOnce4 (Q \ S) (Q \ T) (Q \ U) (Q \ V) x := by
      rcases hocc3 with ⟨x, hx⟩
      refine ⟨x, ?_⟩
      rcases hx with hx | hx | hx | hx <;>
        simp_all [occursThree4, occursOnce4, Q]
    have hstarc : IsStar4 (Q \ S) (Q \ T) (Q \ U) (Q \ V) := by
      apply identicallyConcyclic_isStar4_of_occursOnce hcST hcSU hcSV hcSTne hcSUne hcSVne
        hcTUne hcTVne hcUVne hcompcircle
      simpa only [occursOnce4] using hocc1c
    exact star4_complements_isTop4 hSQ hTQ hUQ hVQ hstarc
  · exact (no_circle_identity_without_one_or_three hSTcard hSUcard hSVcard
      hST hSU hSV hTU hTV hUV hcircle hocc1 hocc3).elim

theorem identicallyConcyclic_iff_star4_or_top4 {i : Type*} [DecidableEq i]
    {S T U V : Finset i}
    (hSTcard : S.card = T.card) (hSUcard : S.card = U.card)
    (hSVcard : S.card = V.card)
    (hST : S ≠ T) (hSU : S ≠ U) (hSV : S ≠ V)
    (hTU : T ≠ U) (hTV : T ≠ V) (hUV : U ≠ V) :
    IdenticallyConcyclic S T U V ↔ IsStar4 S T U V ∨ IsTop4 S T U V := by
  constructor
  · exact identicallyConcyclic_isStar4_or_isTop4 hSTcard hSUcard hSVcard
      hST hSU hSV hTU hTV hUV
  · rintro (h | h)
    · exact star4_identicallyConcyclic h
    · exact top4_identicallyConcyclic h


end

end Erdos130.ForcedDegeneracies
