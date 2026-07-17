import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Generic placement of finite planar configurations

This file proves the countable-avoidance lemma used to assemble the finite
blocks.  We translate the new block along the fixed cubic path
`curve s = (s, s ^ 3)`.  Every forbidden condition restricts to the zero set
of a nonzero real polynomial; hence only countably many parameters are bad.
-/

open Set
open scoped Polynomial

namespace Erdos130.Placement

noncomputable section

abbrev Point := ℝ × ℝ

def add (p q : Point) : Point := (p.1 + q.1, p.2 + q.2)

def sub (p q : Point) : Point := (p.1 - q.1, p.2 - q.2)

def translate (t p : Point) : Point := add p t

def translateSet (t : Point) (S : Set Point) : Set Point := translate t '' S

def normSq (p : Point) : ℝ := p.1 ^ 2 + p.2 ^ 2

def sqDist (p q : Point) : ℝ := normSq (sub p q)

lemma sqDist_comm (p q : Point) : sqDist p q = sqDist q p := by
  simp [sqDist, normSq, sub]
  ring

def cross (p q : Point) : ℝ := p.1 * q.2 - p.2 * q.1

def colDet (p q r : Point) : ℝ := cross (sub q p) (sub r p)

lemma colDet_swap12 (p q r : Point) : colDet q p r = -colDet p q r := by
  simp [colDet, cross, sub]
  ring

lemma colDet_swap23 (p q r : Point) : colDet p r q = -colDet p q r := by
  simp [colDet, cross, sub]
  ring

lemma colDet_rotate (p q r : Point) : colDet q r p = colDet p q r := by
  simp [colDet, cross, sub]
  ring

/-- The usual four-point circle determinant, written after translating the
fourth point to the origin.  Its zero set is the set of generalized circles
(ordinary circles or lines). -/
def circleDet (p q r s : Point) : ℝ :=
  normSq (sub p s) * cross (sub q s) (sub r s) -
    normSq (sub q s) * cross (sub p s) (sub r s) +
      normSq (sub r s) * cross (sub p s) (sub q s)

lemma circleDet_swap12 (p q r s : Point) :
    circleDet q p r s = -circleDet p q r s := by
  simp [circleDet, normSq, cross, sub]
  ring

lemma circleDet_swap23 (p q r s : Point) :
    circleDet p r q s = -circleDet p q r s := by
  simp [circleDet, normSq, cross, sub]
  ring

lemma circleDet_swap34 (p q r s : Point) :
    circleDet p q s r = -circleDet p q r s := by
  simp [circleDet, normSq, cross, sub]
  ring

lemma circleDet_rotate1 (p q r s : Point) :
    circleDet q r s p = -circleDet p q r s := by
  simp [circleDet, normSq, cross, sub]
  ring

lemma circleDet_rotate2 (p q r s : Point) :
    circleDet r s p q = circleDet p q r s := by
  simp [circleDet, normSq, cross, sub]
  ring

lemma circleDet_rotate3 (p q r s : Point) :
    circleDet s p q r = -circleDet p q r s := by
  simp [circleDet, normSq, cross, sub]
  ring

lemma circleDet_ne_swap12 {p q r s : Point} (h : circleDet p q r s ≠ 0) :
    circleDet q p r s ≠ 0 := by
  rw [circleDet_swap12]
  exact neg_ne_zero.mpr h

lemma circleDet_ne_swap23 {p q r s : Point} (h : circleDet p q r s ≠ 0) :
    circleDet p r q s ≠ 0 := by
  rw [circleDet_swap23]
  exact neg_ne_zero.mpr h

lemma circleDet_ne_swap34 {p q r s : Point} (h : circleDet p q r s ≠ 0) :
    circleDet p q s r ≠ 0 := by
  rw [circleDet_swap34]
  exact neg_ne_zero.mpr h

lemma circleDet_ne_rotate1 {p q r s : Point} (h : circleDet p q r s ≠ 0) :
    circleDet q r s p ≠ 0 := by
  rw [circleDet_rotate1]
  exact neg_ne_zero.mpr h

lemma circleDet_ne_rotate2 {p q r s : Point} (h : circleDet p q r s ≠ 0) :
    circleDet r s p q ≠ 0 := by
  rwa [circleDet_rotate2]

lemma circleDet_ne_rotate3 {p q r s : Point} (h : circleDet p q r s ≠ 0) :
    circleDet s p q r ≠ 0 := by
  rw [circleDet_rotate3]
  exact neg_ne_zero.mpr h

def FullGeneralPosition (S : Set Point) : Prop :=
  (∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S,
      p ≠ q → p ≠ r → q ≠ r → colDet p q r ≠ 0) ∧
  (∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, ∀ s ∈ S,
      p ≠ q → p ≠ r → p ≠ s → q ≠ r → q ≠ s → r ≠ s →
        circleDet p q r s ≠ 0)

def PositiveIntegerDistance (p q : Point) : Prop :=
  ∃ n : ℕ, 0 < n ∧ sqDist p q = (n : ℝ) ^ 2

def curve (s : ℝ) : Point := (s, s ^ 3)

lemma translate_injective (t : Point) : Function.Injective (translate t) := by
  intro p q h
  apply Prod.ext
  · dsimp [translate, add] at h ⊢
    exact add_right_cancel (congrArg Prod.fst h)
  · dsimp [translate, add] at h ⊢
    exact add_right_cancel (congrArg Prod.snd h)

@[simp] lemma colDet_translate (t p q r : Point) :
    colDet (translate t p) (translate t q) (translate t r) = colDet p q r := by
  simp [colDet, cross, sub, translate, add]

@[simp] lemma circleDet_translate (t p q r s : Point) :
    circleDet (translate t p) (translate t q) (translate t r) (translate t s) =
      circleDet p q r s := by
  simp [circleDet, normSq, cross, sub, translate, add]

lemma fullGeneralPosition_translate {S : Set Point} (hS : FullGeneralPosition S) (t : Point) :
    FullGeneralPosition (translateSet t S) := by
  constructor
  · rintro p ⟨p0, hp0, rfl⟩ q ⟨q0, hq0, rfl⟩ r ⟨r0, hr0, rfl⟩ hpq hpr hqr
    rw [colDet_translate]
    exact hS.1 p0 hp0 q0 hq0 r0 hr0
      (fun h ↦ hpq (congrArg (translate t) h))
      (fun h ↦ hpr (congrArg (translate t) h))
      (fun h ↦ hqr (congrArg (translate t) h))
  · rintro p ⟨p0, hp0, rfl⟩ q ⟨q0, hq0, rfl⟩ r ⟨r0, hr0, rfl⟩
      s ⟨s0, hs0, rfl⟩ hpq hpr hps hqr hqs hrs
    rw [circleDet_translate]
    exact hS.2 p0 hp0 q0 hq0 r0 hr0 s0 hs0
      (fun h ↦ hpq (congrArg (translate t) h))
      (fun h ↦ hpr (congrArg (translate t) h))
      (fun h ↦ hps (congrArg (translate t) h))
      (fun h ↦ hqr (congrArg (translate t) h))
      (fun h ↦ hqs (congrArg (translate t) h))
      (fun h ↦ hrs (congrArg (translate t) h))

section PolynomialEncoding

abbrev RPoly := Polynomial ℝ

def pPoint (p : Point) : RPoly × RPoly := (Polynomial.C p.1, Polynomial.C p.2)

def curvePoly : RPoly × RPoly := (Polynomial.X, Polynomial.X ^ 3)

def pAdd (p q : RPoly × RPoly) : RPoly × RPoly := (p.1 + q.1, p.2 + q.2)

def pSub (p q : RPoly × RPoly) : RPoly × RPoly := (p.1 - q.1, p.2 - q.2)

def pNormSq (p : RPoly × RPoly) : RPoly := p.1 ^ 2 + p.2 ^ 2

def pCross (p q : RPoly × RPoly) : RPoly := p.1 * q.2 - p.2 * q.1

def pColDet (p q r : RPoly × RPoly) : RPoly := pCross (pSub q p) (pSub r p)

def pCircleDet (p q r s : RPoly × RPoly) : RPoly :=
  pNormSq (pSub p s) * pCross (pSub q s) (pSub r s) -
    pNormSq (pSub q s) * pCross (pSub p s) (pSub r s) +
      pNormSq (pSub r s) * pCross (pSub p s) (pSub q s)

def movingPoint (p : Point) : RPoly × RPoly := pAdd (pPoint p) curvePoly

def evalPoint (p : RPoly × RPoly) (s : ℝ) : Point := (p.1.eval s, p.2.eval s)

@[simp] lemma evalPoint_pAdd (p q : RPoly × RPoly) (s : ℝ) :
    evalPoint (pAdd p q) s = add (evalPoint p s) (evalPoint q s) := by
  simp [evalPoint, pAdd, add]

@[simp] lemma evalPoint_pSub (p q : RPoly × RPoly) (s : ℝ) :
    evalPoint (pSub p q) s = sub (evalPoint p s) (evalPoint q s) := by
  simp [evalPoint, pSub, sub]

@[simp] lemma eval_pNormSq (p : RPoly × RPoly) (s : ℝ) :
    (pNormSq p).eval s = normSq (evalPoint p s) := by
  simp [pNormSq, normSq, evalPoint]

@[simp] lemma eval_pCross (p q : RPoly × RPoly) (s : ℝ) :
    (pCross p q).eval s = cross (evalPoint p s) (evalPoint q s) := by
  simp [pCross, cross, evalPoint]

@[simp] lemma eval_pColDet (p q r : RPoly × RPoly) (s : ℝ) :
    (pColDet p q r).eval s = colDet (evalPoint p s) (evalPoint q s) (evalPoint r s) := by
  simp [pColDet, colDet]

@[simp] lemma eval_pCircleDet (p q r u : RPoly × RPoly) (s : ℝ) :
    (pCircleDet p q r u).eval s =
      circleDet (evalPoint p s) (evalPoint q s) (evalPoint r s) (evalPoint u s) := by
  simp [pCircleDet, circleDet]

@[simp] lemma eval_pPoint (p : Point) (s : ℝ) :
    evalPoint (pPoint p) s = p := by
  simp [evalPoint, pPoint]

@[simp] lemma eval_curvePoly (s : ℝ) :
    evalPoint curvePoly s = curve s := by
  simp [evalPoint, curvePoly, curve]

@[simp] lemma eval_movingPoint (p : Point) (s : ℝ) :
    evalPoint (movingPoint p) s = translate (curve s) p := by
  simp [movingPoint, translate]

lemma finite_eval_zero {f : RPoly} (hf : f ≠ 0) :
    {s : ℝ | f.eval s = 0}.Finite := by
  refine f.roots.toFinset.finite_toSet.subset ?_
  intro s hs
  exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hf).mpr hs)

def collisionPoly (p c : Point) : RPoly := (movingPoint c).1 - Polynomial.C p.1

def distancePoly (p c : Point) (n : ℕ) : RPoly :=
  pNormSq (pSub (movingPoint c) (pPoint p)) - Polynomial.C ((n : ℝ) ^ 2)

def colOONPoly (p q c : Point) : RPoly :=
  pColDet (pPoint p) (pPoint q) (movingPoint c)

def colONNPoly (p c d : Point) : RPoly :=
  pColDet (pPoint p) (movingPoint c) (movingPoint d)

def circleOOONPoly (p q r c : Point) : RPoly :=
  pCircleDet (pPoint p) (pPoint q) (pPoint r) (movingPoint c)

def circleONNNPoly (p c d e : Point) : RPoly :=
  pCircleDet (pPoint p) (movingPoint c) (movingPoint d) (movingPoint e)

def circleOONNPoly (p q c d : Point) : RPoly :=
  pCircleDet (pPoint p) (pPoint q) (movingPoint c) (movingPoint d)

@[simp] lemma eval_collisionPoly (p c : Point) (s : ℝ) :
    (collisionPoly p c).eval s = (translate (curve s) c).1 - p.1 := by
  simp [collisionPoly, movingPoint, pAdd, pPoint, curvePoly, translate, add, curve]

@[simp] lemma eval_distancePoly (p c : Point) (n : ℕ) (s : ℝ) :
    (distancePoly p c n).eval s = sqDist (translate (curve s) c) p - (n : ℝ) ^ 2 := by
  simp [distancePoly, sqDist]

@[simp] lemma eval_colOONPoly (p q c : Point) (s : ℝ) :
    (colOONPoly p q c).eval s = colDet p q (translate (curve s) c) := by
  simp [colOONPoly]

@[simp] lemma eval_colONNPoly (p c d : Point) (s : ℝ) :
    (colONNPoly p c d).eval s =
      colDet p (translate (curve s) c) (translate (curve s) d) := by
  simp [colONNPoly]

@[simp] lemma eval_circleOOONPoly (p q r c : Point) (s : ℝ) :
    (circleOOONPoly p q r c).eval s =
      circleDet p q r (translate (curve s) c) := by
  simp [circleOOONPoly]

@[simp] lemma eval_circleONNNPoly (p c d e : Point) (s : ℝ) :
    (circleONNNPoly p c d e).eval s =
      circleDet p (translate (curve s) c) (translate (curve s) d)
        (translate (curve s) e) := by
  simp [circleONNNPoly]

@[simp] lemma eval_circleOONNPoly (p q c d : Point) (s : ℝ) :
    (circleOONNPoly p q c d).eval s =
      circleDet p q (translate (curve s) c) (translate (curve s) d) := by
  simp [circleOONNPoly]

lemma collisionPoly_ne (p c : Point) : collisionPoly p c ≠ 0 := by
  intro h
  have hc := congrArg (fun f : RPoly ↦ f.coeff 1) h
  simp [collisionPoly, movingPoint, pAdd, pPoint, curvePoly] at hc

lemma distancePoly_ne (p c : Point) (n : ℕ) : distancePoly p c n ≠ 0 := by
  intro h
  have hc := congrArg (fun f : RPoly ↦ f.coeff 6) h
  have hC (x : ℝ) : (Polynomial.C x ^ 2 : RPoly).coeff 6 = 0 := by
    rw [← Polynomial.C_pow]
    exact Polynomial.coeff_C_ne_zero (by norm_num)
  have hNat (m : ℕ) : ((m : RPoly) ^ 2).coeff 6 = 0 := by
    rw [show (m : RPoly) = Polynomial.C (m : ℝ) by norm_num]
    exact hC m
  have hcoeff : (distancePoly p c n).coeff 6 = 1 := by
    simp only [distancePoly, pNormSq, pSub, movingPoint, pAdd, pPoint, curvePoly]
    ring_nf
    simp [hC, hNat, Polynomial.coeff_C, Polynomial.coeff_X]
  change (distancePoly p c n).coeff 6 = (0 : RPoly).coeff 6 at hc
  rw [hcoeff] at hc
  norm_num at hc

lemma colOONPoly_ne {p q c : Point} (hpq : p ≠ q) : colOONPoly p q c ≠ 0 := by
  intro h
  have hz (s : ℝ) : colDet p q (translate (curve s) c) = 0 := by
    have he := congrArg (fun f : RPoly ↦ f.eval s) h
    simpa using he
  have hx0 : 6 * (q.1 - p.1) = 0 := by
    calc
      6 * (q.1 - p.1) =
          colDet p q (translate (curve 3) c) -
            3 * colDet p q (translate (curve 2) c) +
            3 * colDet p q (translate (curve 1) c) -
            colDet p q (translate (curve 0) c) := by
              simp [colDet, cross, sub, translate, add, curve]
              ring
      _ = 0 := by rw [hz 3, hz 2, hz 1, hz 0]; ring
  have hx : q.1 = p.1 := by
    have : q.1 - p.1 = 0 := (mul_eq_zero.mp hx0).resolve_left (by norm_num)
    exact sub_eq_zero.mp this
  have hdiag : (q.1 - p.1) - (q.2 - p.2) = 0 := by
    calc
      (q.1 - p.1) - (q.2 - p.2) =
          colDet p q (translate (curve 1) c) -
            colDet p q (translate (curve 0) c) := by
              simp [colDet, cross, sub, translate, add, curve]
              ring
      _ = 0 := by rw [hz 1, hz 0]; ring
  have hy : q.2 = p.2 := by
    rw [hx] at hdiag
    have : p.2 = q.2 := sub_eq_zero.mp (by simpa using hdiag)
    exact this.symm
  apply hpq
  exact Prod.ext hx.symm hy.symm

lemma colONNPoly_ne {p c d : Point} (hcd : c ≠ d) : colONNPoly p c d ≠ 0 := by
  intro h
  have hz (s : ℝ) :
      colDet p (translate (curve s) c) (translate (curve s) d) = 0 := by
    have he := congrArg (fun f : RPoly ↦ f.eval s) h
    simpa using he
  have hx0 : 6 * (c.1 - d.1) = 0 := by
    calc
      6 * (c.1 - d.1) =
          colDet p (translate (curve 3) c) (translate (curve 3) d) -
            3 * colDet p (translate (curve 2) c) (translate (curve 2) d) +
            3 * colDet p (translate (curve 1) c) (translate (curve 1) d) -
            colDet p (translate (curve 0) c) (translate (curve 0) d) := by
              simp [colDet, cross, sub, translate, add, curve]
              ring
      _ = 0 := by rw [hz 3, hz 2, hz 1, hz 0]; ring
  have hx : c.1 = d.1 := by
    have : c.1 - d.1 = 0 := (mul_eq_zero.mp hx0).resolve_left (by norm_num)
    exact sub_eq_zero.mp this
  have hdiag : (d.2 - c.2) - (d.1 - c.1) = 0 := by
    calc
      (d.2 - c.2) - (d.1 - c.1) =
          colDet p (translate (curve 1) c) (translate (curve 1) d) -
            colDet p (translate (curve 0) c) (translate (curve 0) d) := by
              simp [colDet, cross, sub, translate, add, curve]
              ring
      _ = 0 := by rw [hz 1, hz 0]; ring
  have hy : c.2 = d.2 := by
    rw [hx] at hdiag
    have : d.2 = c.2 := sub_eq_zero.mp (by simpa using hdiag)
    exact this.symm
  apply hcd
  exact Prod.ext hx hy

lemma circleOOONPoly_ne {p q r c : Point} (hcol : colDet p q r ≠ 0) :
    circleOOONPoly p q r c ≠ 0 := by
  intro h
  have hz (s : ℝ) : circleDet p q r (translate (curve s) c) = 0 := by
    have he := congrArg (fun f : RPoly ↦ f.eval s) h
    simpa using he
  have hdiff : -720 * colDet p q r = 0 := by
    calc
      -720 * colDet p q r =
          circleDet p q r (translate (curve 6) c) -
            6 * circleDet p q r (translate (curve 5) c) +
            15 * circleDet p q r (translate (curve 4) c) -
            20 * circleDet p q r (translate (curve 3) c) +
            15 * circleDet p q r (translate (curve 2) c) -
            6 * circleDet p q r (translate (curve 1) c) +
            circleDet p q r (translate (curve 0) c) := by
              simp [circleDet, normSq, cross, sub, colDet, translate, add, curve]
              ring
      _ = 0 := by rw [hz 6, hz 5, hz 4, hz 3, hz 2, hz 1, hz 0]; ring
  exact hcol ((mul_eq_zero.mp hdiff).resolve_left (by norm_num))

lemma circleONNNPoly_ne {p c d e : Point} (hcol : colDet c d e ≠ 0) :
    circleONNNPoly p c d e ≠ 0 := by
  intro h
  have hz (s : ℝ) :
      circleDet p (translate (curve s) c) (translate (curve s) d)
        (translate (curve s) e) = 0 := by
    have he := congrArg (fun f : RPoly ↦ f.eval s) h
    simpa using he
  have hdiff : 720 * colDet c d e = 0 := by
    calc
      720 * colDet c d e =
          circleDet p (translate (curve 6) c) (translate (curve 6) d)
              (translate (curve 6) e) -
            6 * circleDet p (translate (curve 5) c) (translate (curve 5) d)
              (translate (curve 5) e) +
            15 * circleDet p (translate (curve 4) c) (translate (curve 4) d)
              (translate (curve 4) e) -
            20 * circleDet p (translate (curve 3) c) (translate (curve 3) d)
              (translate (curve 3) e) +
            15 * circleDet p (translate (curve 2) c) (translate (curve 2) d)
              (translate (curve 2) e) -
            6 * circleDet p (translate (curve 1) c) (translate (curve 1) d)
              (translate (curve 1) e) +
            circleDet p (translate (curve 0) c) (translate (curve 0) d)
              (translate (curve 0) e) := by
                simp [circleDet, normSq, cross, sub, colDet, translate, add, curve]
                ring
      _ = 0 := by rw [hz 6, hz 5, hz 4, hz 3, hz 2, hz 1, hz 0]; ring
  exact hcol ((mul_eq_zero.mp hdiff).resolve_left (by norm_num))

lemma circleOONNPoly_ne {p q c d : Point} (hpq : p ≠ q) (hcd : c ≠ d) :
    circleOONNPoly p q c d ≠ 0 := by
  intro h
  let F : ℝ → ℝ := fun s ↦
    circleDet p q (translate (curve s) c) (translate (curve s) d)
  have hz (s : ℝ) : F s = 0 := by
    have he := congrArg (fun f : RPoly ↦ f.eval s) h
    simpa [F] using he
  let A : ℝ := (q.1 - p.1) * (c.2 - d.2) + (q.2 - p.2) * (c.1 - d.1)
  let B : ℝ := (q.1 - p.1) * (c.1 - d.1) - (q.2 - p.2) * (c.2 - d.2)
  have hA0 : 720 * A = 0 := by
    calc
      720 * A = F 6 - 6 * F 5 + 15 * F 4 - 20 * F 3 + 15 * F 2 - 6 * F 1 + F 0 := by
        simp [A, F, circleDet, normSq, cross, sub, translate, add, curve]
        ring
      _ = 0 := by rw [hz 6, hz 5, hz 4, hz 3, hz 2, hz 1, hz 0]; ring
  have hA : A = 0 := (mul_eq_zero.mp hA0).resolve_left (by norm_num)
  have hB0 : 1560 * A + 48 * B = 0 := by
    calc
      1560 * A + 48 * B = F 4 - 4 * F 3 + 6 * F 2 - 4 * F 1 + F 0 := by
        simp [A, B, F, circleDet, normSq, cross, sub, translate, add, curve]
        ring
      _ = 0 := by rw [hz 4, hz 3, hz 2, hz 1, hz 0]; ring
  have hB : B = 0 := by
    rw [hA] at hB0
    norm_num at hB0 ⊢
    exact hB0
  have hprod :
      ((q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2) *
          ((c.1 - d.1) ^ 2 + (c.2 - d.2) ^ 2) = 0 := by
    calc
      ((q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2) *
          ((c.1 - d.1) ^ 2 + (c.2 - d.2) ^ 2) = A ^ 2 + B ^ 2 := by
            simp [A, B]
            ring
      _ = 0 := by rw [hA, hB]; norm_num
  rcases mul_eq_zero.mp hprod with hold | hnew
  · have hcoords : q.1 - p.1 = 0 ∧ q.2 - p.2 = 0 := by
      apply mul_self_add_mul_self_eq_zero.mp
      simpa [pow_two] using hold
    apply hpq
    exact Prod.ext (sub_eq_zero.mp hcoords.1).symm (sub_eq_zero.mp hcoords.2).symm
  · have hcoords : c.1 - d.1 = 0 ∧ c.2 - d.2 = 0 := by
      apply mul_self_add_mul_self_eq_zero.mp
      simpa [pow_two] using hnew
    apply hcd
    exact Prod.ext (sub_eq_zero.mp hcoords.1) (sub_eq_zero.mp hcoords.2)

end PolynomialEncoding

section ForbiddenSets

def collisionBad (P C : Set Point) : Set ℝ :=
  {s | ∃ p ∈ P, ∃ c ∈ C, translate (curve s) c = p}

def distanceBad (P C : Set Point) : Set ℝ :=
  {s | ∃ p ∈ P, ∃ c ∈ C, ∃ n : ℕ,
    sqDist (translate (curve s) c) p = (n : ℝ) ^ 2}

def colOONBad (P C : Set Point) : Set ℝ :=
  {s | ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ ∃ c ∈ C,
    colDet p q (translate (curve s) c) = 0}

def colONNBad (P C : Set Point) : Set ℝ :=
  {s | ∃ p ∈ P, ∃ c ∈ C, ∃ d ∈ C, c ≠ d ∧
    colDet p (translate (curve s) c) (translate (curve s) d) = 0}

def circleOOONBad (P C : Set Point) : Set ℝ :=
  {s | ∃ p ∈ P, ∃ q ∈ P, ∃ r ∈ P,
    p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ ∃ c ∈ C,
      circleDet p q r (translate (curve s) c) = 0}

def circleONNNBad (P C : Set Point) : Set ℝ :=
  {s | ∃ p ∈ P, ∃ c ∈ C, ∃ d ∈ C, ∃ e ∈ C,
    c ≠ d ∧ c ≠ e ∧ d ≠ e ∧
      circleDet p (translate (curve s) c) (translate (curve s) d)
        (translate (curve s) e) = 0}

def circleOONNBad (P C : Set Point) : Set ℝ :=
  {s | ∃ p ∈ P, ∃ q ∈ P, ∃ c ∈ C, ∃ d ∈ C,
    p ≠ q ∧ c ≠ d ∧
      circleDet p q (translate (curve s) c) (translate (curve s) d) = 0}

def allBad (P C : Set Point) : Set ℝ :=
  collisionBad P C ∪ distanceBad P C ∪ colOONBad P C ∪ colONNBad P C ∪
    circleOOONBad P C ∪ circleONNNBad P C ∪ circleOONNBad P C

lemma collisionFiber_countable (p c : Point) :
    {s : ℝ | translate (curve s) c = p}.Countable := by
  apply (finite_eval_zero (collisionPoly_ne p c)).countable.mono
  intro s hs
  simp only [mem_setOf_eq] at hs ⊢
  rw [eval_collisionPoly, hs]
  simp

lemma distanceFiber_countable (p c : Point) (n : ℕ) :
    {s : ℝ | sqDist (translate (curve s) c) p = (n : ℝ) ^ 2}.Countable := by
  apply (finite_eval_zero (distancePoly_ne p c n)).countable.mono
  intro s hs
  simp only [mem_setOf_eq] at hs ⊢
  rw [eval_distancePoly, hs]
  ring

lemma colOONFiber_countable {p q c : Point} (hpq : p ≠ q) :
    {s : ℝ | colDet p q (translate (curve s) c) = 0}.Countable := by
  simpa only [eval_colOONPoly] using
    (finite_eval_zero (colOONPoly_ne (c := c) hpq)).countable

lemma colONNFiber_countable {p c d : Point} (hcd : c ≠ d) :
    {s : ℝ | colDet p (translate (curve s) c) (translate (curve s) d) = 0}.Countable := by
  simpa only [eval_colONNPoly] using
    (finite_eval_zero (colONNPoly_ne (p := p) hcd)).countable

lemma circleOOONFiber_countable {p q r c : Point} (hcol : colDet p q r ≠ 0) :
    {s : ℝ | circleDet p q r (translate (curve s) c) = 0}.Countable := by
  simpa only [eval_circleOOONPoly] using
    (finite_eval_zero (circleOOONPoly_ne (c := c) hcol)).countable

lemma circleONNNFiber_countable {p c d e : Point} (hcol : colDet c d e ≠ 0) :
    {s : ℝ | circleDet p (translate (curve s) c) (translate (curve s) d)
      (translate (curve s) e) = 0}.Countable := by
  simpa only [eval_circleONNNPoly] using
    (finite_eval_zero (circleONNNPoly_ne (p := p) hcol)).countable

lemma circleOONNFiber_countable {p q c d : Point} (hpq : p ≠ q) (hcd : c ≠ d) :
    {s : ℝ | circleDet p q (translate (curve s) c) (translate (curve s) d) = 0}.Countable := by
  simpa only [eval_circleOONNPoly] using
    (finite_eval_zero (circleOONNPoly_ne hpq hcd)).countable

lemma collisionBad_countable {P C : Set Point} (hP : P.Finite) (hC : C.Finite) :
    (collisionBad P C).Countable := by
  rw [show collisionBad P C =
      ⋃ p ∈ P, ⋃ c ∈ C, {s : ℝ | translate (curve s) c = p} by
        ext s
        simp only [collisionBad, mem_setOf_eq, mem_iUnion]
        constructor <;> rintro ⟨p, hp, c, hc, h⟩ <;> exact ⟨p, hp, c, hc, h⟩]
  exact hP.countable.biUnion fun p _ ↦
    hC.countable.biUnion fun c _ ↦ collisionFiber_countable p c

lemma distanceBad_countable {P C : Set Point} (hP : P.Finite) (hC : C.Finite) :
    (distanceBad P C).Countable := by
  rw [show distanceBad P C =
      ⋃ p ∈ P, ⋃ c ∈ C, ⋃ n : ℕ,
        {s : ℝ | sqDist (translate (curve s) c) p = (n : ℝ) ^ 2} by
        ext s
        simp [distanceBad]]
  exact hP.countable.biUnion fun p _ ↦
    hC.countable.biUnion fun c _ ↦
      Set.countable_iUnion fun n ↦ distanceFiber_countable p c n

lemma colOONBad_countable {P C : Set Point} (hP : P.Finite) (hC : C.Finite) :
    (colOONBad P C).Countable := by
  rw [show colOONBad P C =
      ⋃ p ∈ P, ⋃ q ∈ P, ⋃ c ∈ C,
        {s : ℝ | p ≠ q ∧ colDet p q (translate (curve s) c) = 0} by
        ext s
        simp [colOONBad, and_assoc, and_left_comm, and_comm]]
  exact hP.countable.biUnion fun p _ ↦
    hP.countable.biUnion fun q _ ↦
      hC.countable.biUnion fun c _ ↦ by
        by_cases hpq : p ≠ q
        · simpa [hpq] using colOONFiber_countable (c := c) hpq
        · simp [hpq]

lemma colONNBad_countable {P C : Set Point} (hP : P.Finite) (hC : C.Finite) :
    (colONNBad P C).Countable := by
  rw [show colONNBad P C =
      ⋃ p ∈ P, ⋃ c ∈ C, ⋃ d ∈ C,
        {s : ℝ | c ≠ d ∧
          colDet p (translate (curve s) c) (translate (curve s) d) = 0} by
        ext s
        simp [colONNBad, and_assoc, and_left_comm, and_comm]]
  exact hP.countable.biUnion fun p _ ↦
    hC.countable.biUnion fun c _ ↦
      hC.countable.biUnion fun d _ ↦ by
        by_cases hcd : c ≠ d
        · simpa [hcd] using colONNFiber_countable (p := p) hcd
        · simp [hcd]

lemma circleOOONBad_countable {P C : Set Point} (hP : P.Finite) (hC : C.Finite)
    (hgp : FullGeneralPosition P) : (circleOOONBad P C).Countable := by
  rw [show circleOOONBad P C =
      ⋃ p ∈ P, ⋃ q ∈ P, ⋃ r ∈ P, ⋃ c ∈ C,
        {s : ℝ | (p ≠ q ∧ p ≠ r ∧ q ≠ r) ∧
          circleDet p q r (translate (curve s) c) = 0} by
        ext s
        simp [circleOOONBad, and_assoc, and_left_comm, and_comm]]
  exact hP.countable.biUnion fun p hp ↦
    hP.countable.biUnion fun q hq ↦
      hP.countable.biUnion fun r hr ↦
        hC.countable.biUnion fun c _ ↦ by
          by_cases hne : p ≠ q ∧ p ≠ r ∧ q ≠ r
          · simpa [hne] using circleOOONFiber_countable (c := c)
              (hgp.1 p hp q hq r hr hne.1 hne.2.1 hne.2.2)
          · simp [hne]

lemma circleONNNBad_countable {P C : Set Point} (hP : P.Finite) (hC : C.Finite)
    (hgp : FullGeneralPosition C) : (circleONNNBad P C).Countable := by
  rw [show circleONNNBad P C =
      ⋃ p ∈ P, ⋃ c ∈ C, ⋃ d ∈ C, ⋃ e ∈ C,
        {s : ℝ | (c ≠ d ∧ c ≠ e ∧ d ≠ e) ∧
          circleDet p (translate (curve s) c) (translate (curve s) d)
            (translate (curve s) e) = 0} by
        ext s
        simp [circleONNNBad, and_assoc, and_left_comm, and_comm]]
  exact hP.countable.biUnion fun p _ ↦
    hC.countable.biUnion fun c hc ↦
      hC.countable.biUnion fun d hd ↦
        hC.countable.biUnion fun e he ↦ by
          by_cases hne : c ≠ d ∧ c ≠ e ∧ d ≠ e
          · simpa [hne] using circleONNNFiber_countable (p := p)
              (hgp.1 c hc d hd e he hne.1 hne.2.1 hne.2.2)
          · simp [hne]

lemma circleOONNBad_countable {P C : Set Point} (hP : P.Finite) (hC : C.Finite) :
    (circleOONNBad P C).Countable := by
  rw [show circleOONNBad P C =
      ⋃ p ∈ P, ⋃ q ∈ P, ⋃ c ∈ C, ⋃ d ∈ C,
        {s : ℝ | (p ≠ q ∧ c ≠ d) ∧
          circleDet p q (translate (curve s) c) (translate (curve s) d) = 0} by
        ext s
        simp [circleOONNBad, and_assoc, and_left_comm, and_comm]]
  exact hP.countable.biUnion fun p _ ↦
    hP.countable.biUnion fun q _ ↦
      hC.countable.biUnion fun c _ ↦
        hC.countable.biUnion fun d _ ↦ by
          by_cases hne : p ≠ q ∧ c ≠ d
          · simpa [hne] using circleOONNFiber_countable hne.1 hne.2
          · simp [hne]

lemma allBad_countable {P C : Set Point} (hP : P.Finite) (hC : C.Finite)
    (hgpP : FullGeneralPosition P) (hgpC : FullGeneralPosition C) :
    (allBad P C).Countable := by
  simp only [allBad, Set.countable_union]
  exact ⟨⟨⟨⟨⟨⟨collisionBad_countable hP hC, distanceBad_countable hP hC⟩,
    colOONBad_countable hP hC⟩, colONNBad_countable hP hC⟩,
    circleOOONBad_countable hP hC hgpP⟩,
    circleONNNBad_countable hP hC hgpC⟩, circleOONNBad_countable hP hC⟩

lemma exists_scalar_not_bad {P C : Set Point} (hP : P.Finite) (hC : C.Finite)
    (hgpP : FullGeneralPosition P) (hgpC : FullGeneralPosition C) :
    ∃ s : ℝ, s ∉ allBad P C := by
  have hc := allBad_countable hP hC hgpP hgpC
  have hne : allBad P C ≠ (Set.univ : Set ℝ) := by
    intro h
    exact Set.not_countable_univ (by rwa [← h])
  rcases Set.nonempty_compl.mpr hne with ⟨s, hs⟩
  exact ⟨s, hs⟩

end ForbiddenSets

structure MixedGeneralPosition (P C : Set Point) (t : Point) : Prop where
  colOON : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → ∀ c ∈ C,
    colDet p q (translate t c) ≠ 0
  colONN : ∀ p ∈ P, ∀ c ∈ C, ∀ d ∈ C, c ≠ d →
    colDet p (translate t c) (translate t d) ≠ 0
  circleOOON : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P,
    p ≠ q → p ≠ r → q ≠ r → ∀ c ∈ C,
      circleDet p q r (translate t c) ≠ 0
  circleONNN : ∀ p ∈ P, ∀ c ∈ C, ∀ d ∈ C, ∀ e ∈ C,
    c ≠ d → c ≠ e → d ≠ e →
      circleDet p (translate t c) (translate t d) (translate t e) ≠ 0
  circleOONN : ∀ p ∈ P, ∀ q ∈ P, ∀ c ∈ C, ∀ d ∈ C,
    p ≠ q → c ≠ d →
      circleDet p q (translate t c) (translate t d) ≠ 0

def CrossNonintegral (P C : Set Point) (t : Point) : Prop :=
  ∀ p ∈ P, ∀ c ∈ C, ∀ n : ℕ, sqDist p (translate t c) ≠ (n : ℝ) ^ 2

lemma exists_detailed_placement {P C : Set Point} (hP : P.Finite) (hC : C.Finite)
    (hgpP : FullGeneralPosition P) (hgpC : FullGeneralPosition C) :
    ∃ t : Point, Disjoint P (translateSet t C) ∧
      CrossNonintegral P C t ∧ MixedGeneralPosition P C t := by
  rcases exists_scalar_not_bad hP hC hgpP hgpC with ⟨s, hs⟩
  simp only [allBad, mem_union, not_or] at hs
  rcases hs with ⟨⟨⟨⟨⟨⟨hcollision, hdistance⟩, hcolOON⟩, hcolONN⟩,
    hcircleOOON⟩, hcircleONNN⟩, hcircleOONN⟩
  refine ⟨curve s, ?_, ?_, ?_⟩
  · apply Set.disjoint_left.2
    intro p hp hx
    rcases hx with ⟨c, hc, hcp⟩
    exact hcollision ⟨p, hp, c, hc, hcp⟩
  · intro p hp c hc n heq
    apply hdistance
    refine ⟨p, hp, c, hc, n, ?_⟩
    rw [sqDist_comm]
    exact heq
  · constructor
    · intro p hp q hq hpq c hc hzero
      exact hcolOON ⟨p, hp, q, hq, hpq, c, hc, hzero⟩
    · intro p hp c hc d hd hcd hzero
      exact hcolONN ⟨p, hp, c, hc, d, hd, hcd, hzero⟩
    · intro p hp q hq r hr hpq hpr hqr c hc hzero
      exact hcircleOOON ⟨p, hp, q, hq, r, hr, hpq, hpr, hqr, c, hc, hzero⟩
    · intro p hp c hc d hd e he hcd hce hde hzero
      exact hcircleONNN ⟨p, hp, c, hc, d, hd, e, he, hcd, hce, hde, hzero⟩
    · intro p hp q hq c hc d hd hpq hcd hzero
      exact hcircleOONN ⟨p, hp, q, hq, c, hc, d, hd, hpq, hcd, hzero⟩

lemma noThree_union {P C : Set Point} {t : Point}
    (hgpP : FullGeneralPosition P) (hgpC : FullGeneralPosition C)
    (hmix : MixedGeneralPosition P C t) :
    ∀ p ∈ P ∪ translateSet t C, ∀ q ∈ P ∪ translateSet t C,
      ∀ r ∈ P ∪ translateSet t C,
        p ≠ q → p ≠ r → q ≠ r → colDet p q r ≠ 0 := by
  have hgpT := fullGeneralPosition_translate hgpC t
  intro p hp q hq r hr hpq hpr hqr
  rcases hp with hp | hp
  · rcases hq with hq | hq
    · rcases hr with hr | hr
      · exact hgpP.1 p hp q hq r hr hpq hpr hqr
      · rcases hr with ⟨c, hc, rfl⟩
        exact hmix.colOON p hp q hq hpq c hc
    · rcases hq with ⟨c, hc, rfl⟩
      rcases hr with hr | hr
      · rw [colDet_swap23]
        exact neg_ne_zero.mpr (hmix.colOON p hp r hr hpr c hc)
      · rcases hr with ⟨d, hd, rfl⟩
        exact hmix.colONN p hp c hc d hd
          (fun h ↦ hqr (congrArg (translate t) h))
  · rcases hp with ⟨c, hc, rfl⟩
    rcases hq with hq | hq
    · rcases hr with hr | hr
      · rw [← colDet_rotate]
        exact hmix.colOON q hq r hr hqr c hc
      · rcases hr with ⟨d, hd, rfl⟩
        rw [← colDet_rotate]
        exact hmix.colONN q hq d hd c hc
          (fun h ↦ hpr (congrArg (translate t) h.symm))
    · rcases hq with ⟨d, hd, rfl⟩
      rcases hr with hr | hr
      · rw [colDet_rotate]
        exact hmix.colONN r hr c hc d hd
          (fun h ↦ hpq (congrArg (translate t) h))
      · exact hgpT.1 (translate t c) ⟨c, hc, rfl⟩
          (translate t d) ⟨d, hd, rfl⟩ r hr hpq hpr hqr

lemma noFour_union {P C : Set Point} {t : Point}
    (hgpP : FullGeneralPosition P) (hgpC : FullGeneralPosition C)
    (hmix : MixedGeneralPosition P C t) :
    ∀ p ∈ P ∪ translateSet t C, ∀ q ∈ P ∪ translateSet t C,
      ∀ r ∈ P ∪ translateSet t C, ∀ s ∈ P ∪ translateSet t C,
        p ≠ q → p ≠ r → p ≠ s → q ≠ r → q ≠ s → r ≠ s →
          circleDet p q r s ≠ 0 := by
  have hgpT := fullGeneralPosition_translate hgpC t
  intro p hp q hq r hr s hs hpq hpr hps hqr hqs hrs
  rcases hp with hp | hp
  · rcases hq with hq | hq
    · rcases hr with hr | hr
      · rcases hs with hs | hs
        · exact hgpP.2 p hp q hq r hr s hs hpq hpr hps hqr hqs hrs
        · rcases hs with ⟨d, hd, rfl⟩
          exact hmix.circleOOON p hp q hq r hr hpq hpr hqr d hd
      · rcases hr with ⟨c, hc, rfl⟩
        rcases hs with hs | hs
        · exact circleDet_ne_swap34
            (hmix.circleOOON p hp q hq s hs hpq hps hqs c hc)
        · rcases hs with ⟨d, hd, rfl⟩
          exact hmix.circleOONN p hp q hq c hc d hd hpq
            (fun h ↦ hrs (congrArg (translate t) h))
    · rcases hq with ⟨c, hc, rfl⟩
      rcases hr with hr | hr
      · rcases hs with hs | hs
        · exact circleDet_ne_swap23 (circleDet_ne_swap34
            (hmix.circleOOON p hp r hr s hs hpr hps hrs c hc))
        · rcases hs with ⟨d, hd, rfl⟩
          exact circleDet_ne_swap23
            (hmix.circleOONN p hp r hr c hc d hd hpr
              (fun h ↦ hqs (congrArg (translate t) h)))
      · rcases hr with ⟨d, hd, rfl⟩
        rcases hs with hs | hs
        · exact circleDet_ne_swap34 (circleDet_ne_swap23
            (hmix.circleOONN p hp s hs c hc d hd hps
              (fun h ↦ hqr (congrArg (translate t) h))))
        · rcases hs with ⟨e, he, rfl⟩
          exact hmix.circleONNN p hp c hc d hd e he
            (fun h ↦ hqr (congrArg (translate t) h))
            (fun h ↦ hqs (congrArg (translate t) h))
            (fun h ↦ hrs (congrArg (translate t) h))
  · rcases hp with ⟨c, hc, rfl⟩
    rcases hq with hq | hq
    · rcases hr with hr | hr
      · rcases hs with hs | hs
        · exact circleDet_ne_rotate3
            (hmix.circleOOON q hq r hr s hs hqr hqs hrs c hc)
        · rcases hs with ⟨d, hd, rfl⟩
          exact circleDet_ne_rotate3
            (hmix.circleOONN q hq r hr d hd c hc hqr
              (fun h ↦ hps (congrArg (translate t) h.symm)))
      · rcases hr with ⟨d, hd, rfl⟩
        rcases hs with hs | hs
        · exact circleDet_ne_rotate3 (circleDet_ne_swap23
            (hmix.circleOONN q hq s hs d hd c hc hqs
              (fun h ↦ hpr (congrArg (translate t) h.symm))))
        · rcases hs with ⟨e, he, rfl⟩
          exact circleDet_ne_swap12
            (hmix.circleONNN q hq c hc d hd e he
              (fun h ↦ hpr (congrArg (translate t) h))
              (fun h ↦ hps (congrArg (translate t) h))
              (fun h ↦ hrs (congrArg (translate t) h)))
    · rcases hq with ⟨d, hd, rfl⟩
      rcases hr with hr | hr
      · rcases hs with hs | hs
        · exact circleDet_ne_rotate2
            (hmix.circleOONN r hr s hs c hc d hd hrs
              (fun h ↦ hpq (congrArg (translate t) h)))
        · rcases hs with ⟨e, he, rfl⟩
          exact circleDet_ne_swap23 (circleDet_ne_swap12
            (hmix.circleONNN r hr c hc d hd e he
              (fun h ↦ hpq (congrArg (translate t) h))
              (fun h ↦ hps (congrArg (translate t) h))
              (fun h ↦ hqs (congrArg (translate t) h))))
      · rcases hr with ⟨e, he, rfl⟩
        rcases hs with hs | hs
        · exact circleDet_ne_rotate1
            (hmix.circleONNN s hs c hc d hd e he
              (fun h ↦ hpq (congrArg (translate t) h))
              (fun h ↦ hpr (congrArg (translate t) h))
              (fun h ↦ hqr (congrArg (translate t) h)))
        · exact hgpT.2 (translate t c) ⟨c, hc, rfl⟩
            (translate t d) ⟨d, hd, rfl⟩ (translate t e) ⟨e, he, rfl⟩
            s hs hpq hpr hps hqr hqs hrs

/-- A finite new configuration can be translated so that it is disjoint from
the old one, creates no cross integer-distance edge, and the union remains in
full general position. -/
theorem genericPlacement {P C : Set Point} (hP : P.Finite) (hC : C.Finite)
    (hgpP : FullGeneralPosition P) (hgpC : FullGeneralPosition C) :
    ∃ t : Point,
      FullGeneralPosition (P ∪ translateSet t C) ∧
      Disjoint P (translateSet t C) ∧
      ∀ p ∈ P, ∀ c ∈ C, ¬ PositiveIntegerDistance p (translate t c) := by
  rcases exists_detailed_placement hP hC hgpP hgpC with ⟨t, hdis, hcross, hmix⟩
  refine ⟨t, ⟨noThree_union hgpP hgpC hmix, noFour_union hgpP hgpC hmix⟩, hdis, ?_⟩
  intro p hp c hc hint
  rcases hint with ⟨n, _, hn⟩
  exact hcross p hp c hc n hn

end

end Erdos130.Placement
