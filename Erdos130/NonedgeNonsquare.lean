import Erdos130.ProductModel
import Erdos130.Johnson
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.Separable
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Nonsquare Johnson nonedges

This file contains the algebraic core of the nonsquare argument.  We work in
iterated one-variable rational-function fields.  This is the form in which the
odd-prime-divisor argument is most transparent: a square-free polynomial cannot
become a square in its fraction field, and the quadratic factor belonging to a
chosen element of `S \ T` occurs to odd order.
-/

namespace Erdos130.NonedgeNonsquare

open scoped Polynomial RatFunc ComplexConjugate

noncomputable section

open Polynomial

/-- A nonconstant square-free polynomial does not become a square in the
rational-function field.  This is the elementary odd-valuation argument,
proved directly from the coprime numerator and denominator supplied by
`RatFunc`. -/
theorem not_isSquare_algebraMap_ratFunc_of_squarefree
    {K : Type*} [Field K] {p : K[X]}
    (hp0 : p ≠ 0) (hpnu : ¬ IsUnit p) (hpsf : Squarefree p) :
    ¬ IsSquare (algebraMap K[X] (RatFunc K) p) := by
  intro hs
  rcases hs with ⟨w, hw⟩
  obtain ⟨f, hf, hfp⟩ := WfDvdMonoid.exists_irreducible_factor hpnu hp0
  have hfprime : Prime f := hf.prime
  obtain ⟨g, hpg⟩ := hfp
  have hffg : ¬ f ∣ g := by
    intro hfg
    apply hf.not_isUnit
    apply hpsf f
    obtain ⟨u, rfl⟩ := hfg
    rw [hpg]
    exact ⟨u, by ring⟩
  have hden0 : w.denom ≠ 0 := RatFunc.denom_ne_zero w
  have hdenMap : algebraMap K[X] (RatFunc K) w.denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero hden0
  have hnum_eq :
      algebraMap K[X] (RatFunc K) w.num =
        w * algebraMap K[X] (RatFunc K) w.denom := by
    apply (div_eq_iff hdenMap).mp
    exact RatFunc.num_div_denom w
  have hcross : p * w.denom * w.denom = w.num * w.num := by
    apply (RatFunc.algebraMap_injective K)
    calc
      algebraMap K[X] (RatFunc K) (p * w.denom * w.denom) =
          algebraMap K[X] (RatFunc K) p *
            algebraMap K[X] (RatFunc K) w.denom *
              algebraMap K[X] (RatFunc K) w.denom := by simp
      _ = (w * w) * algebraMap K[X] (RatFunc K) w.denom *
              algebraMap K[X] (RatFunc K) w.denom := by rw [hw]
      _ = algebraMap K[X] (RatFunc K) w.num *
              algebraMap K[X] (RatFunc K) w.num := by
            rw [hnum_eq]
            ring
      _ = algebraMap K[X] (RatFunc K) (w.num * w.num) := by simp
  have hf_num_sq : f ∣ w.num * w.num := by
    rw [← hcross, hpg]
    exact ⟨g * w.denom * w.denom, by ring⟩
  have hf_num : f ∣ w.num := by
    rcases hfprime.dvd_mul.mp hf_num_sq with h | h <;> exact h
  obtain ⟨n, hn⟩ := hf_num
  have hcancel : g * w.denom * w.denom = f * n * n := by
    apply mul_left_cancel₀ hf.ne_zero
    calc
      f * (g * w.denom * w.denom) = p * w.denom * w.denom := by rw [hpg]; ring
      _ = w.num * w.num := hcross
      _ = f * (f * n * n) := by rw [hn]; ring
  have hf_rhs : f ∣ g * (w.denom * w.denom) := by
    exact ⟨n * n, by simpa [mul_assoc] using hcancel⟩
  have hf_den_sq : f ∣ w.denom * w.denom :=
    (hfprime.dvd_mul.mp hf_rhs).resolve_left hffg
  have hf_den : f ∣ w.denom := by
    rcases hfprime.dvd_mul.mp hf_den_sq with h | h <;> exact h
  have hf_num' : f ∣ w.num := ⟨n, hn⟩
  exact hf.not_isUnit (w.isCoprime_num_denom.isUnit_of_dvd' hf_num' hf_den)

/-- The quadratic `cY² + (c-1)` has no repeated prime factor when
`c ≠ 0,1`.  The displayed Bézout identity is the algebraic version of the
paper's observation that the quadratic has two simple zeros. -/
theorem cayleyQuadratic_squarefree
    {K : Type*} [Field K] [CharZero K] (c : K)
    (hc0 : c ≠ 0) (hc1 : c ≠ 1) :
    Squarefree (C c * X ^ 2 + C (c - 1) : K[X]) := by
  let d : K := (1 - c) / c
  have hd0 : d ≠ 0 := div_ne_zero (sub_ne_zero.mpr (Ne.symm hc1)) hc0
  let u : Kˣ := Units.mk0 d hd0
  have h2unit : IsUnit (2 : K) := isUnit_iff_ne_zero.mpr (by norm_num)
  have hsep : Separable (X ^ 2 - C (u : K) : K[X]) :=
    separable_X_pow_sub_C_unit u h2unit
  have hCu : IsUnit (C c : K[X]) := by
    rw [Polynomial.isUnit_C, isUnit_iff_ne_zero]
    exact hc0
  have hsf : Squarefree (C c * (X ^ 2 - C d) : K[X]) := by
    rw [squarefree_mul_iff]
    exact ⟨IsUnit.isRelPrime_left hCu, hCu.squarefree, hsep.squarefree⟩
  have hfactor :
      (C c * X ^ 2 + C (c - 1) : K[X]) = C c * (X ^ 2 - C d) := by
    have hscalar : c * d = 1 - c := by
      dsimp [d]
      field_simp [hc0]
    rw [mul_sub, ← C_mul, hscalar]
    rw [show c - 1 = -(1 - c) by ring, map_neg]
    ring
  rwa [hfactor]

/-- The same quadratic is genuinely nonconstant. -/
theorem cayleyQuadratic_not_isUnit
    {K : Type*} [Field K] (c : K) (hc0 : c ≠ 0) :
    ¬ IsUnit (C c * X ^ 2 + C (c - 1) : K[X]) := by
  intro hu
  have hdeg : (C c * X ^ 2 + C (c - 1) : K[X]).degree = 2 := by
    calc
      _ = (C c * X ^ 2 : K[X]).degree :=
        degree_add_eq_left_of_degree_lt
          (degree_C_le.trans_lt (by simpa [degree_C_mul_X_pow 2 hc0]))
      _ = 2 := degree_C_mul_X_pow 2 hc0
  rw [degree_eq_zero_of_isUnit hu] at hdeg
  norm_num at hdeg

theorem cayleyQuadratic_ne_zero
    {K : Type*} [Field K] (c : K) (hc0 : c ≠ 0) :
    (C c * X ^ 2 + C (c - 1) : K[X]) ≠ 0 := by
  intro h
  have hdeg : (C c * X ^ 2 + C (c - 1) : K[X]).degree = 2 := by
    calc
      _ = (C c * X ^ 2 : K[X]).degree :=
        degree_add_eq_left_of_degree_lt
          (degree_C_le.trans_lt (by simpa [degree_C_mul_X_pow 2 hc0]))
      _ = 2 := degree_C_mul_X_pow 2 hc0
  rw [h] at hdeg
  norm_num at hdeg

/-- The inner quadratic appearing in the paper is a nonsquare in `K(Y)`. -/
theorem cayleyQuadratic_not_isSquare
    {K : Type*} [Field K] [CharZero K] (c : K)
    (hc0 : c ≠ 0) (hc1 : c ≠ 1) :
    ¬ IsSquare
      (algebraMap K[X] (RatFunc K) (C c * X ^ 2 + C (c - 1))) := by
  apply not_isSquare_algebraMap_ratFunc_of_squarefree
  · exact cayleyQuadratic_ne_zero c hc0
  · exact cayleyQuadratic_not_isUnit c hc0
  · exact cayleyQuadratic_squarefree c hc0 hc1

/-- A monic quadratic `X²-d` is irreducible when `d` is not a square. -/
theorem X_sq_sub_C_irreducible_of_not_isSquare
    {K : Type*} [Field K] {d : K} (hd : ¬ IsSquare d) :
    Irreducible (X ^ 2 - C d : K[X]) := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · simp
  · intro u hu
    apply hd
    refine ⟨u, ?_⟩
    have heval := hu
    simp only [Polynomial.IsRoot, eval_sub, eval_pow, eval_X, eval_C] at heval
    exact (sub_eq_zero.mp heval).symm.trans (pow_two u)

/-- If a prime polynomial occurs in a polynomial to exactly the first power,
that polynomial cannot become a square in the rational-function field. -/
theorem not_isSquare_algebraMap_mul_of_prime_not_dvd
    {K : Type*} [Field K] {f g : K[X]}
    (hf : Prime f) (hfg : ¬ f ∣ g) :
    ¬ IsSquare (algebraMap K[X] (RatFunc K) (f * g)) := by
  intro hs
  rcases hs with ⟨w, hw⟩
  have hden0 : w.denom ≠ 0 := RatFunc.denom_ne_zero w
  have hdenMap : algebraMap K[X] (RatFunc K) w.denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero hden0
  have hnum_eq :
      algebraMap K[X] (RatFunc K) w.num =
        w * algebraMap K[X] (RatFunc K) w.denom := by
    apply (div_eq_iff hdenMap).mp
    exact RatFunc.num_div_denom w
  have hcross : (f * g) * w.denom * w.denom = w.num * w.num := by
    apply (RatFunc.algebraMap_injective K)
    calc
      algebraMap K[X] (RatFunc K) ((f * g) * w.denom * w.denom) =
          algebraMap K[X] (RatFunc K) (f * g) *
            algebraMap K[X] (RatFunc K) w.denom *
              algebraMap K[X] (RatFunc K) w.denom := by simp
      _ = (w * w) * algebraMap K[X] (RatFunc K) w.denom *
              algebraMap K[X] (RatFunc K) w.denom := by rw [hw]
      _ = algebraMap K[X] (RatFunc K) w.num *
              algebraMap K[X] (RatFunc K) w.num := by
            rw [hnum_eq]
            ring
      _ = algebraMap K[X] (RatFunc K) (w.num * w.num) := by simp
  have hf_num_sq : f ∣ w.num * w.num := by
    rw [← hcross]
    exact ⟨g * w.denom * w.denom, by ring⟩
  have hf_num : f ∣ w.num := by
    rcases hf.dvd_mul.mp hf_num_sq with h | h <;> exact h
  obtain ⟨n, hn⟩ := hf_num
  have hcancel : g * w.denom * w.denom = f * n * n := by
    apply mul_left_cancel₀ hf.ne_zero
    calc
      f * (g * w.denom * w.denom) = (f * g) * w.denom * w.denom := by ring
      _ = w.num * w.num := hcross
      _ = f * (f * n * n) := by rw [hn]; ring
  have hf_rhs : f ∣ g * (w.denom * w.denom) := by
    exact ⟨n * n, by simpa [mul_assoc] using hcancel⟩
  have hf_den_sq : f ∣ w.denom * w.denom :=
    (hf.dvd_mul.mp hf_rhs).resolve_left hfg
  have hf_den : f ∣ w.denom := by
    rcases hf.dvd_mul.mp hf_den_sq with h | h <;> exact h
  have hf_num' : f ∣ w.num := ⟨n, hn⟩
  exact hf.not_unit (w.isCoprime_num_denom.isUnit_of_dvd' hf_num' hf_den)

/-- The exact two-quadratic odd-factor calculation used after isolating the
variables `v_x` and `v_y` in the paper. -/
theorem twoQuadratics_not_isSquare
    {K : Type*} [Field K] {d e : K}
    (hd : ¬ IsSquare d) (hde : d * e ≠ 1) :
    ¬ IsSquare
      (algebraMap K[X] (RatFunc K)
        ((X ^ 2 - C d) * (1 - C e * X ^ 2))) := by
  have hirr : Irreducible (X ^ 2 - C d : K[X]) :=
    X_sq_sub_C_irreducible_of_not_isSquare hd
  have hprime : Prime (X ^ 2 - C d : K[X]) := hirr.prime
  apply not_isSquare_algebraMap_mul_of_prime_not_dvd hprime
  intro hdiv
  have hconst : (X ^ 2 - C d : K[X]) ∣ C (1 - e * d) := by
    have hid : C (1 - e * d) =
        (1 - C e * X ^ 2 : K[X]) - C (-e) * (X ^ 2 - C d) := by
      simp only [map_sub, map_one, map_mul, map_neg]
      ring
    rw [hid]
    exact dvd_sub hdiv (dvd_mul_left _ _)
  have hunitConst : IsUnit (C (1 - e * d) : K[X]) := by
    rw [Polynomial.isUnit_C]
    rw [isUnit_iff_ne_zero]
    exact sub_ne_zero.mpr (by simpa [mul_comm] using Ne.symm hde)
  exact hprime.not_unit (isUnit_of_dvd_unit hconst hunitConst)

/-- The first factor after choosing `x ∈ S \ T` and `y ∈ T \ S`. -/
def innerD {K : Type*} [Field K] (c : K) : RatFunc K :=
  algebraMap K[X] (RatFunc K) (C c * X ^ 2 + C (c - 1))

/-- The conjugate factor, written with denominator `Y²` after the
involution `Y ↦ Y⁻¹`. -/
def innerE {K : Type*} [Field K] (cbar : K) : RatFunc K :=
  algebraMap K[X] (RatFunc K) (C cbar + C (cbar - 1) * X ^ 2) /
    RatFunc.X ^ 2

theorem innerD_not_isSquare
    {K : Type*} [Field K] [CharZero K] (c : K)
    (hc0 : c ≠ 0) (hc1 : c ≠ 1) :
    ¬ IsSquare (innerD c) := by
  exact cayleyQuadratic_not_isSquare c hc0 hc1

/-- Coefficient comparison in `Y`: `(cY²+c-1)
(c̄Y⁻²+c̄-1)` cannot be one when `c ≠ 0,1`. -/
theorem innerD_mul_innerE_ne_one
    {K : Type*} [Field K] (c cbar : K)
    (hc0 : c ≠ 0) (hc1 : c ≠ 1) :
    innerD c * innerE cbar ≠ 1 := by
  intro h
  let dp : K[X] := C c * X ^ 2 + C (c - 1)
  let ep : K[X] := C cbar + C (cbar - 1) * X ^ 2
  have hx2 : (RatFunc.X ^ 2 : RatFunc K) ≠ 0 :=
    pow_ne_zero _ RatFunc.X_ne_zero
  have hpolyMap :
      algebraMap K[X] (RatFunc K) (dp * ep) =
        algebraMap K[X] (RatFunc K) (X ^ 2) := by
    dsimp [innerD, innerE, dp, ep] at h ⊢
    rw [map_mul, map_pow]
    rw [← mul_div_assoc] at h
    have hh := (div_eq_iff hx2).mp h
    change _ = RatFunc.X ^ 2
    exact hh.trans (one_mul _)
  have hpoly : dp * ep = X ^ 2 :=
    (RatFunc.algebraMap_injective K) hpolyMap
  by_cases hb : cbar = 1
  · subst cbar
    have h0 := congrArg (Polynomial.eval 0) hpoly
    dsimp [dp, ep] at h0
    norm_num at h0
    exact hc1 (sub_eq_zero.mp h0)
  · have hdp : dp.degree = 2 := by
      dsimp [dp]
      calc
        _ = (C c * X ^ 2 : K[X]).degree :=
          degree_add_eq_left_of_degree_lt
            (degree_C_le.trans_lt (by simpa [degree_C_mul_X_pow 2 hc0]))
        _ = 2 := degree_C_mul_X_pow 2 hc0
    have hcb : cbar - 1 ≠ 0 := sub_ne_zero.mpr hb
    have hep : ep.degree = 2 := by
      dsimp [ep]
      rw [add_comm]
      calc
        _ = (C (cbar - 1) * X ^ 2 : K[X]).degree :=
          degree_add_eq_left_of_degree_lt
            (degree_C_le.trans_lt (by
              rw [degree_C_mul_X_pow 2 hcb]
              norm_num))
        _ = 2 := degree_C_mul_X_pow 2 hcb
    have hd := congrArg Polynomial.degree hpoly
    rw [degree_mul, hdp, hep] at hd
    norm_num at hd

/-- The paper's distinguished irreducible factor occurs to odd order in the
outer rational-function field. -/
theorem cayleyOddFactor_not_isSquare
    {K : Type*} [Field K] [CharZero K] (c cbar : K)
    (hc0 : c ≠ 0) (hc1 : c ≠ 1) :
    ¬ IsSquare
      (algebraMap (RatFunc K)[X] (RatFunc (RatFunc K))
        ((X ^ 2 - C (innerD c)) *
          (1 - C (innerE cbar) * X ^ 2))) := by
  exact twoQuadratics_not_isSquare
    (innerD_not_isSquare c hc0 hc1)
    (innerD_mul_innerE_ne_one c cbar hc0 hc1)

/-- Multiplication by a nonzero square neither creates nor removes the
nonsquare obstruction. -/
theorem not_isSquare_mul_sq
    {K : Type*} [Field K] {d u : K}
    (hd : ¬ IsSquare d) (hu : u ≠ 0) :
    ¬ IsSquare (u * u * d) := by
  intro h
  apply hd
  rcases h with ⟨w, hw⟩
  refine ⟨w / u, ?_⟩
  field_simp [hu]
  calc
    d * u ^ 2 = u * u * d := by ring
    _ = w * w := hw
    _ = w ^ 2 := by ring

/-! ## The birational bridge to the original product model

The odd-factor calculation below is written in the Cayley variables `v`.
The following definitions and identities verify, inside Lean, that this is
not a different distance model.  If

`v = (1 - i t) / (1 + i t)`,

then the paper's original factor

`q(t) = (1 + i (2t/(1-t²)))⁻¹`

is exactly `(1+v²)/2`, while its formal conjugate is
`(1+v⁻²)/2`.  The inverse map is `t=i(v-1)/(v+1)`.
-/

/-- The rational function `a(t)=2t/(1-t²)`, over an arbitrary field. -/
def symbolicA {K : Type*} [Field K] (t : K) : K :=
  2 * t / (1 - t ^ 2)

/-- The original reciprocal factor `q(t)=(1+i a(t))⁻¹`. -/
def symbolicQ {K : Type*} [Field K] (ii t : K) : K :=
  (1 + ii * symbolicA t)⁻¹

/-- Cayley variable associated with an original parameter. -/
def cayleyVOfT {K : Type*} [Field K] (ii t : K) : K :=
  (1 - ii * t) / (1 + ii * t)

/-- Inverse Cayley parameter. -/
def cayleyTOfV {K : Type*} [Field K] (ii v : K) : K :=
  ii * (v - 1) / (v + 1)

theorem cayleyVOfT_cayleyTOfV
    {K : Type*} [Field K] [CharZero K] {ii v : K}
    (hii : ii ^ 2 = -1) (hv1 : v + 1 ≠ 0) :
    cayleyVOfT ii (cayleyTOfV ii v) = v := by
  let t := cayleyTOfV ii v
  have htden : 1 + ii * t = 2 / (v + 1) := by
    dsimp [t, cayleyTOfV]
    field_simp [hv1]
    rw [hii]
    ring
  have htden0 : 1 + ii * t ≠ 0 := by
    rw [htden]
    exact div_ne_zero (by norm_num) hv1
  dsimp [cayleyVOfT]
  change (1 - ii * t) / (1 + ii * t) = v
  rw [htden]
  dsimp [t, cayleyTOfV]
  field_simp [hv1, htden0]
  rw [hii]
  ring

theorem cayleyTOfV_cayleyVOfT
    {K : Type*} [Field K] [CharZero K] {ii t : K}
    (hii : ii ^ 2 = -1) (ht : 1 + ii * t ≠ 0) :
    cayleyTOfV ii (cayleyVOfT ii t) = t := by
  let v := cayleyVOfT ii t
  have hvden : v + 1 = 2 / (1 + ii * t) := by
    dsimp [v, cayleyVOfT]
    field_simp [ht]
    ring
  have hvden0 : v + 1 ≠ 0 := by
    rw [hvden]
    exact div_ne_zero (by norm_num) ht
  dsimp [cayleyTOfV]
  change ii * (v - 1) / (v + 1) = t
  rw [hvden]
  dsimp [v, cayleyVOfT]
  field_simp [ht, hvden0]
  calc
    ii * (1 - ii * t - (1 + ii * t)) = -2 * (ii * ii) * t := by ring
    _ = t * 2 := by
      rw [show ii * ii = -1 by simpa [pow_two] using hii]
      ring

/-- Exact first half of the Cayley change of variables. -/
theorem symbolicQ_cayleyTOfV
    {K : Type*} [Field K] [CharZero K] {ii v : K}
    (hii : ii ^ 2 = -1) (hv1 : v + 1 ≠ 0)
    (hvq : 1 + v ^ 2 ≠ 0) :
    symbolicQ ii (cayleyTOfV ii v) = (1 + v ^ 2) / 2 := by
  let t := cayleyTOfV ii v
  have hsub : 1 - t ^ 2 = 2 * (1 + v ^ 2) / (v + 1) ^ 2 := by
    dsimp [t, cayleyTOfV]
    field_simp [hv1]
    rw [hii]
    ring
  have hsub0 : 1 - t ^ 2 ≠ 0 := by
    rw [hsub]
    exact div_ne_zero (mul_ne_zero (by norm_num) hvq) (pow_ne_zero _ hv1)
  have ha : symbolicA t = ii * (v ^ 2 - 1) / (1 + v ^ 2) := by
    dsimp [symbolicA]
    rw [hsub]
    dsimp [t, cayleyTOfV]
    field_simp [hv1, hvq, hsub0]
    ring
  have hden : 1 + ii * symbolicA t = 2 / (1 + v ^ 2) := by
    rw [ha]
    field_simp [hvq]
    rw [hii]
    ring
  dsimp [symbolicQ]
  rw [hden]
  field_simp [hvq]

/-- Exact conjugate half of the Cayley change of variables. -/
theorem symbolicQ_neg_cayleyTOfV
    {K : Type*} [Field K] [CharZero K] {ii v : K}
    (hii : ii ^ 2 = -1) (hv0 : v ≠ 0) (hv1 : v + 1 ≠ 0)
    (hvq : 1 + v ^ 2 ≠ 0) :
    symbolicQ (-ii) (cayleyTOfV ii v) = (1 + v⁻¹ ^ 2) / 2 := by
  let t := cayleyTOfV ii v
  have hsub : 1 - t ^ 2 = 2 * (1 + v ^ 2) / (v + 1) ^ 2 := by
    dsimp [t, cayleyTOfV]
    field_simp [hv1]
    rw [hii]
    ring
  have hsub0 : 1 - t ^ 2 ≠ 0 := by
    rw [hsub]
    exact div_ne_zero (mul_ne_zero (by norm_num) hvq) (pow_ne_zero _ hv1)
  have ha : symbolicA t = ii * (v ^ 2 - 1) / (1 + v ^ 2) := by
    dsimp [symbolicA]
    rw [hsub]
    dsimp [t, cayleyTOfV]
    field_simp [hv1, hvq, hsub0]
    ring
  have hden : 1 + (-ii) * symbolicA t = 2 * v ^ 2 / (1 + v ^ 2) := by
    rw [ha]
    field_simp [hvq]
    rw [hii]
    ring
  dsimp [symbolicQ]
  rw [hden]
  field_simp [hv0, hvq]
  ring

/-- The original finite product over a general coefficient field. -/
def symbolicZ {K I : Type*} [Field K]
    (ii : K) (t : I → K) (S : Finset I) : K :=
  ∏ j ∈ S, symbolicQ ii (t j)

/-- Algebraic squared distance: original difference times formal conjugate. -/
def symbolicSquaredDistance {K I : Type*} [Field K]
    (ii : K) (t : I → K) (S T : Finset I) : K :=
  (symbolicZ ii t S - symbolicZ ii t T) *
    (symbolicZ (-ii) t S - symbolicZ (-ii) t T)

def cayleyValue {K : Type*} [Field K] (v : K) : K :=
  (1 + v ^ 2) / 2

def cayleyBarValue {K : Type*} [Field K] (v : K) : K :=
  (1 + v⁻¹ ^ 2) / 2

def cayleyProduct {K I : Type*} [Field K]
    (v : I → K) (S : Finset I) : K :=
  ∏ j ∈ S, cayleyValue (v j)

def cayleyBarProduct {K I : Type*} [Field K]
    (v : I → K) (S : Finset I) : K :=
  ∏ j ∈ S, cayleyBarValue (v j)

def cayleySquaredDistance {K I : Type*} [Field K]
    (v : I → K) (S T : Finset I) : K :=
  (cayleyProduct v S - cayleyProduct v T) *
    (cayleyBarProduct v S - cayleyBarProduct v T)

/-- The original and Cayley squared-distance functions agree exactly after
the birational substitution, not merely up to numerical approximation. -/
theorem symbolicSquaredDistance_cayleyTOfV
    {K I : Type*} [Field K] [CharZero K] [DecidableEq I]
    {ii : K} (v : I → K) (S T : Finset I)
    (hii : ii ^ 2 = -1)
    (hgood : ∀ j ∈ S ∪ T, v j ≠ 0 ∧ v j + 1 ≠ 0 ∧ 1 + v j ^ 2 ≠ 0) :
    symbolicSquaredDistance ii (fun j ↦ cayleyTOfV ii (v j)) S T =
      cayleySquaredDistance v S T := by
  have hq (U : Finset I) (hU : U ⊆ S ∪ T) :
      symbolicZ ii (fun j ↦ cayleyTOfV ii (v j)) U = cayleyProduct v U := by
    apply Finset.prod_congr rfl
    intro j hj
    exact symbolicQ_cayleyTOfV hii (hgood j (hU hj)).2.1
      (hgood j (hU hj)).2.2
  have hqb (U : Finset I) (hU : U ⊆ S ∪ T) :
      symbolicZ (-ii) (fun j ↦ cayleyTOfV ii (v j)) U =
        cayleyBarProduct v U := by
    apply Finset.prod_congr rfl
    intro j hj
    exact symbolicQ_neg_cayleyTOfV hii (hgood j (hU hj)).1
      (hgood j (hU hj)).2.1 (hgood j (hU hj)).2.2
  rw [symbolicSquaredDistance, cayleySquaredDistance,
    hq S Finset.subset_union_left, hq T Finset.subset_union_right,
    hqb S Finset.subset_union_left, hqb T Finset.subset_union_right]

/-- The concrete `ProductModel.q` is the symbolic factor with `i=Complex.I`. -/
theorem productModel_q_eq_symbolicQ (t : ℚ) :
    Erdos130.ProductModel.q t = symbolicQ Complex.I (t : ℂ) := by
  simp [Erdos130.ProductModel.q, Erdos130.ProductModel.x,
    Erdos130.ProductModel.a, symbolicQ, symbolicA]

theorem productModel_conj_q_eq_symbolicQ (t : ℚ) :
    conj (Erdos130.ProductModel.q t) =
      symbolicQ (-Complex.I) (t : ℂ) := by
  simp [Erdos130.ProductModel.q, Erdos130.ProductModel.x,
    Erdos130.ProductModel.a, symbolicQ, symbolicA]
  have htwo : (starRingEnd ℂ) (2 : ℂ) = 2 := map_natCast _ _
  rw [htwo]

theorem productModel_z_eq_symbolicZ
    {I : Type*} [DecidableEq I] (t : I → ℚ) (S : Finset I) :
    Erdos130.ProductModel.z t S =
      symbolicZ Complex.I (fun j ↦ (t j : ℂ)) S := by
  simp [Erdos130.ProductModel.z, symbolicZ, productModel_q_eq_symbolicQ]

theorem productModel_conj_z_eq_symbolicZ
    {I : Type*} [DecidableEq I] (t : I → ℚ) (S : Finset I) :
    conj (Erdos130.ProductModel.z t S) =
      symbolicZ (-Complex.I) (fun j ↦ (t j : ℂ)) S := by
  simp [Erdos130.ProductModel.z, symbolicZ,
    productModel_conj_q_eq_symbolicQ]

/-- The symbolic product is exactly the complex Euclidean squared distance
used by `ProductModel`, after casting the real norm-square to `ℂ`. -/
theorem productModel_normSq_eq_symbolicSquaredDistance
    {I : Type*} [DecidableEq I] (t : I → ℚ) (S T : Finset I) :
    (Complex.normSq
        (Erdos130.ProductModel.z t S - Erdos130.ProductModel.z t T) : ℂ) =
      symbolicSquaredDistance Complex.I (fun j ↦ (t j : ℂ)) S T := by
  rw [Complex.normSq_eq_conj_mul_self]
  simp only [map_sub]
  rw [productModel_conj_z_eq_symbolicZ, productModel_conj_z_eq_symbolicZ,
    productModel_z_eq_symbolicZ, productModel_z_eq_symbolicZ]
  simp [symbolicSquaredDistance, mul_comm]

/-- `q(v)=(1+v²)/2` in a one-variable rational-function field. -/
def cayleyQ {K : Type*} [Field K] [CharZero K] : RatFunc K :=
  (1 + RatFunc.X ^ 2) / 2

/-- The formal conjugate `q̄(v)=q(v⁻¹)=(1+v⁻²)/2`. -/
def cayleyQbar {K : Type*} [Field K] [CharZero K] : RatFunc K :=
  (1 + RatFunc.X⁻¹ ^ 2) / 2

/-- The normalized squared difference after isolating `x ∈ S \ T` and
`y ∈ T \ S`.  The first rational-function variable is `y`; the outer one
is `x`. -/
def normalizedCayleyDelta
    {K : Type*} [Field K] [CharZero K] (c cbar : K) : RatFunc (RatFunc K) :=
  (cayleyQ - algebraMap (RatFunc K) (RatFunc (RatFunc K))
      ((algebraMap K (RatFunc K) c) * cayleyQ)) *
    (cayleyQbar - algebraMap (RatFunc K) (RatFunc (RatFunc K))
      ((algebraMap K (RatFunc K) cbar) * cayleyQbar))

theorem cayleyFirstFactor
    {K : Type*} [Field K] [CharZero K] (c : K) :
    (cayleyQ : RatFunc (RatFunc K)) -
        algebraMap (RatFunc K) (RatFunc (RatFunc K))
          ((algebraMap K (RatFunc K) c) * cayleyQ) =
      (RatFunc.X ^ 2 -
        algebraMap (RatFunc K) (RatFunc (RatFunc K)) (innerD c)) / 2 := by
  dsimp [cayleyQ, innerD]
  simp only [map_add, map_mul, map_sub, map_pow, map_one, map_div₀, map_ofNat,
    RatFunc.algebraMap_C, RatFunc.algebraMap_X]
  ring

theorem cayleySecondFactor
    {K : Type*} [Field K] [CharZero K] (c : K) :
    (cayleyQbar : RatFunc (RatFunc K)) -
        algebraMap (RatFunc K) (RatFunc (RatFunc K))
          ((algebraMap K (RatFunc K) c) * cayleyQbar) =
      (1 - algebraMap (RatFunc K) (RatFunc (RatFunc K)) (innerE c) *
          RatFunc.X ^ 2) / (2 * RatFunc.X ^ 2) := by
  dsimp [cayleyQbar, innerE]
  simp only [map_add, map_mul, map_sub, map_pow, map_one, map_ofNat, map_div₀,
    map_inv₀, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
  have hXi : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  have hXo : (RatFunc.X : RatFunc (RatFunc K)) ≠ 0 := RatFunc.X_ne_zero
  field_simp [hXi, hXo]
  ring

/-- Exact factorization of the normalized squared difference. -/
theorem normalizedCayleyDelta_factorization
    {K : Type*} [Field K] [CharZero K] (c cbar : K) :
    normalizedCayleyDelta c cbar =
      ((2 * RatFunc.X : RatFunc (RatFunc K))⁻¹ *
        (2 * RatFunc.X)⁻¹) *
      algebraMap (RatFunc K)[X] (RatFunc (RatFunc K))
        ((X ^ 2 - C (innerD c)) *
          (1 - C (innerE cbar) * X ^ 2)) := by
  rw [normalizedCayleyDelta, cayleyFirstFactor c, cayleySecondFactor cbar]
  simp only [map_mul, map_sub, map_pow, map_one,
    RatFunc.algebraMap_eq_C, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
  have hXouter : (RatFunc.X : RatFunc (RatFunc K)) ≠ 0 := RatFunc.X_ne_zero
  field_simp [hXouter]

/-- The normalized distance square is a nonsquare.  This is Lemma 3.3's
function-field calculation stripped of factors which are themselves squares. -/
theorem normalizedCayleyDelta_not_isSquare
    {K : Type*} [Field K] [CharZero K] (c cbar : K)
    (hc0 : c ≠ 0) (hc1 : c ≠ 1) :
    ¬ IsSquare (normalizedCayleyDelta c cbar) := by
  rw [normalizedCayleyDelta_factorization]
  apply not_isSquare_mul_sq
  · exact cayleyOddFactor_not_isSquare c cbar hc0 hc1
  · exact inv_ne_zero (mul_ne_zero (by norm_num) RatFunc.X_ne_zero)

section IndependentRemainingVariables

open MvPolynomial

/-- Numerator of a product of Cayley factors in independent variables. -/
def cayleyNumerator {I : Type*} [DecidableEq I] (S : Finset I) :
    MvPolynomial I ℚ :=
  ∏ j ∈ S, ((1 : MvPolynomial I ℚ) + MvPolynomial.X j ^ 2)

/-- Isolate one multivariable by sending it to the polynomial variable and
all other variables to zero. -/
def isolateVariable {I : Type*} [DecidableEq I] (j : I) :
    MvPolynomial I ℚ →+* ℚ[X] :=
  MvPolynomial.eval₂Hom Polynomial.C (fun k ↦ if k = j then Polynomial.X else 0)

theorem isolateVariable_cayleyNumerator
    {I : Type*} [DecidableEq I] (j : I) (S : Finset I) :
    isolateVariable j (cayleyNumerator S) =
      if j ∈ S then (1 : ℚ[X]) + Polynomial.X ^ 2 else 1 := by
  classical
  rw [cayleyNumerator, map_prod]
  simp only [map_add, map_one, map_pow, isolateVariable,
    MvPolynomial.eval₂Hom_X', Finset.prod_ite_irrel, Finset.mem_filter]
  by_cases hj : j ∈ S
  · rw [if_pos hj]
    have hprod :
        (∏ x ∈ S, ((1 : ℚ[X]) +
          (if x = j then (Polynomial.X : ℚ[X]) else 0) ^ 2)) =
          (1 : ℚ[X]) + (if j = j then (Polynomial.X : ℚ[X]) else 0) ^ 2 := by
      apply Finset.prod_eq_single j
      · intro b hb hbj
        simp [hbj]
      · simp [hj]
    simpa using hprod
  · rw [if_neg hj]
    apply Finset.prod_eq_one
    intro x hx
    have hxj : x ≠ j := by
      intro h
      subst x
      exact hj hx
    simp [hxj]

/-- Products belonging to different finite sets are different polynomials.
The proof exhibits a variable that occurs on just one side. -/
theorem cayleyNumerator_ne_of_mem_not_mem
    {I : Type*} [DecidableEq I] {S T : Finset I} {j : I}
    (hjS : j ∈ S) (hjT : j ∉ T) :
    cayleyNumerator S ≠ cayleyNumerator T := by
  intro h
  have hm := congrArg (isolateVariable j) h
  rw [isolateVariable_cayleyNumerator, if_pos hjS,
    isolateVariable_cayleyNumerator, if_neg hjT] at hm
  have hc := congrArg (fun p : ℚ[X] ↦ p.coeff 2) hm
  simp at hc

theorem cayleyNumerator_ne_zero
    {I : Type*} [DecidableEq I] (S : Finset I) :
    cayleyNumerator S ≠ 0 := by
  intro h
  have hc := congrArg MvPolynomial.constantCoeff h
  simp [cayleyNumerator] at hc

/-- The pure transcendental coefficient field carried by the remaining
variables after `x` and `y` have been singled out. -/
abbrev MvField (I : Type*) :=
  FractionRing (MvPolynomial I ℚ)

/-- Product of the factors `(1+v_j²)/2` in the multivariable fraction field. -/
def mvCayleyProduct {I : Type*} [DecidableEq I]
    (S : Finset I) : MvField I :=
  algebraMap (MvPolynomial I ℚ) (MvField I) (cayleyNumerator S) /
    (2 : MvField I) ^ S.card

theorem mvCayleyProduct_ne_zero
    {I : Type*} [DecidableEq I] (S : Finset I) :
    mvCayleyProduct S ≠ 0 := by
  apply div_ne_zero
  · intro hmap
    apply cayleyNumerator_ne_zero S
    apply (IsFractionRing.injective (MvPolynomial I ℚ) (MvField I))
    simpa using hmap
  · norm_num

theorem mvCayleyProduct_ne_of_card_eq_of_mem_not_mem
    {I : Type*} [DecidableEq I] {S T : Finset I} {j : I}
    (hcard : S.card = T.card) (hjS : j ∈ S) (hjT : j ∉ T) :
    mvCayleyProduct S ≠ mvCayleyProduct T := by
  intro h
  have hden : (2 : MvField I) ^ S.card ≠ 0 := by norm_num
  have hnum :
      algebraMap (MvPolynomial I ℚ) (MvField I) (cayleyNumerator S) =
        algebraMap (MvPolynomial I ℚ) (MvField I) (cayleyNumerator T) := by
    dsimp [mvCayleyProduct] at h
    rw [← hcard] at h
    field_simp [hden] at h
    exact h
  have := (IsFractionRing.injective (MvPolynomial I ℚ) (MvField I)) hnum
  exact cayleyNumerator_ne_of_mem_not_mem hjS hjT this

/-- A remaining independent variable inside its multivariable fraction field. -/
def mvVar {I : Type*} (j : I) : MvField I :=
  algebraMap (MvPolynomial I ℚ) (MvField I) (MvPolynomial.X j)

def mvQ {I : Type*} (j : I) : MvField I :=
  (1 + mvVar j ^ 2) / 2

def mvQbar {I : Type*} (j : I) : MvField I :=
  (1 + (mvVar j)⁻¹ ^ 2) / 2

def mvCayleyBarProduct {I : Type*} [DecidableEq I]
    (S : Finset I) : MvField I :=
  ∏ j ∈ S, mvQbar j

theorem mvCayleyProduct_eq_prod
    {I : Type*} [DecidableEq I] (S : Finset I) :
    mvCayleyProduct S = ∏ j ∈ S, mvQ j := by
  classical
  simp only [mvCayleyProduct, cayleyNumerator, map_prod, map_add, map_one,
    map_pow, MvPolynomial.map_X, mvQ, mvVar]
  rw [Finset.prod_div_distrib]
  congr 1
  simp

theorem mvQ_ne_zero {I : Type*} (j : I) : mvQ j ≠ 0 := by
  intro h
  classical
  have hsingleton := mvCayleyProduct_ne_zero ({j} : Finset I)
  rw [mvCayleyProduct_eq_prod] at hsingleton
  exact hsingleton (by simpa using h)

theorem mvQbar_ne_zero {I : Type*} (j : I) : mvQbar j ≠ 0 := by
  intro h
  have hvar : mvVar j ≠ 0 := by
    intro hmap
    apply MvPolynomial.X_ne_zero (R := ℚ) j
    apply (IsFractionRing.injective (MvPolynomial I ℚ) (MvField I))
    simpa [mvVar] using hmap
  have hid : mvQbar j * mvVar j ^ 2 = mvQ j := by
    dsimp [mvQbar, mvQ]
    field_simp [hvar]
    ring
  apply mvQ_ne_zero j
  rw [← hid, h]
  simp

theorem mvQ_mul_mvQbar_isSquare {I : Type*} (j : I) :
    IsSquare (mvQ j * mvQbar j) := by
  have hvar : mvVar j ≠ 0 := by
    intro hmap
    apply MvPolynomial.X_ne_zero (R := ℚ) j
    apply (IsFractionRing.injective (MvPolynomial I ℚ) (MvField I))
    simpa [mvVar] using hmap
  refine ⟨(1 + mvVar j ^ 2) / (2 * mvVar j), ?_⟩
  dsimp [mvQ, mvQbar]
  field_simp
  ring

theorem mvCayleyProduct_mul_bar_isSquare
    {I : Type*} [DecidableEq I] (S : Finset I) :
    IsSquare (mvCayleyProduct S * mvCayleyBarProduct S) := by
  rw [mvCayleyProduct_eq_prod, mvCayleyBarProduct, ← Finset.prod_mul_distrib]
  exact Finset.isSquare_prod (fun j ↦ mvQ j * mvQbar j)
    (fun j _hj ↦ mvQ_mul_mvQbar_isSquare j)

theorem mvCayleyBarProduct_ne_zero
    {I : Type*} [DecidableEq I] (S : Finset I) :
    mvCayleyBarProduct S ≠ 0 := by
  exact Finset.prod_ne_zero_iff.mpr (fun j _hj ↦ mvQbar_ne_zero j)

/-- Coefficient ratio `B/A` after removing the two distinguished variables. -/
def coefficientC {I : Type*} [DecidableEq I]
    (E F : Finset I) : MvField I :=
  mvCayleyProduct F / mvCayleyProduct E

def coefficientCbar {I : Type*} [DecidableEq I]
    (E F : Finset I) : MvField I :=
  mvCayleyBarProduct F / mvCayleyBarProduct E

theorem coefficientC_ne_zero
    {I : Type*} [DecidableEq I] (E F : Finset I) :
    coefficientC E F ≠ 0 := by
  exact div_ne_zero (mvCayleyProduct_ne_zero F) (mvCayleyProduct_ne_zero E)

theorem coefficientC_ne_one
    {I : Type*} [DecidableEq I] {E F : Finset I}
    (hcard : E.card = F.card) (hE : E.Nonempty)
    (hdisj : Disjoint E F) :
    coefficientC E F ≠ 1 := by
  obtain ⟨j, hjE⟩ := hE
  have hjF : j ∉ F := Finset.disjoint_left.mp hdisj hjE
  have hne : mvCayleyProduct E ≠ mvCayleyProduct F :=
    mvCayleyProduct_ne_of_card_eq_of_mem_not_mem hcard hjE hjF
  intro h
  apply hne
  dsimp [coefficientC] at h
  have hE0 := mvCayleyProduct_ne_zero E
  field_simp at h
  exact h.symm

/-- The two iterated rational-function fields used for the chosen `y` and
`x` variables. -/
abbrev InnerField (I : Type*) := RatFunc (MvField I)
abbrev TowerField (I : Type*) := RatFunc (InnerField I)

def baseToTower {I : Type*} (a : MvField I) : TowerField I :=
  algebraMap (InnerField I) (TowerField I)
    (algebraMap (MvField I) (InnerField I) a)

/-- The canonical assignment of all Cayley variables to the iterated function
field: `x` is the outer variable, `y` is the inner variable, and every other
index remains an independent multivariable in the base field. -/
def towerVariable {I : Type*} [DecidableEq I]
    (x y j : I) : TowerField I :=
  if j = x then RatFunc.X
  else if j = y then
    algebraMap (InnerField I) (TowerField I) (RatFunc.X : InnerField I)
  else baseToTower (mvVar j)

theorem cayleyValue_towerVariable_left
    {I : Type*} [DecidableEq I] {x y : I} (hxy : x ≠ y) :
    cayleyValue (towerVariable x y x) = (cayleyQ : TowerField I) := by
  simp [towerVariable, cayleyValue, cayleyQ]

theorem cayleyValue_towerVariable_right
    {I : Type*} [DecidableEq I] {x y : I} (hxy : x ≠ y) :
    cayleyValue (towerVariable x y y) =
      algebraMap (InnerField I) (TowerField I) (cayleyQ : InnerField I) := by
  simp only [towerVariable, if_neg hxy.symm, if_pos, cayleyValue, cayleyQ,
    map_add, map_one, map_pow, map_div₀, map_ofNat]

theorem cayleyValue_towerVariable_base
    {I : Type*} [DecidableEq I] {x y j : I}
    (hjx : j ≠ x) (hjy : j ≠ y) :
    cayleyValue (towerVariable x y j) = baseToTower (mvQ j) := by
  simp only [towerVariable, if_neg hjx, if_neg hjy, cayleyValue,
    baseToTower, mvQ, mvVar, map_add, map_one, map_pow, map_div₀, map_ofNat]

theorem cayleyBarValue_towerVariable_left
    {I : Type*} [DecidableEq I] {x y : I} (hxy : x ≠ y) :
    cayleyBarValue (towerVariable x y x) = (cayleyQbar : TowerField I) := by
  simp [towerVariable, cayleyBarValue, cayleyQbar]

theorem cayleyBarValue_towerVariable_right
    {I : Type*} [DecidableEq I] {x y : I} (hxy : x ≠ y) :
    cayleyBarValue (towerVariable x y y) =
      algebraMap (InnerField I) (TowerField I) (cayleyQbar : InnerField I) := by
  simp only [towerVariable, if_neg hxy.symm, if_pos, cayleyBarValue,
    cayleyQbar, map_add, map_one, map_pow, map_inv₀, map_div₀, map_ofNat]

theorem cayleyBarValue_towerVariable_base
    {I : Type*} [DecidableEq I] {x y j : I}
    (hjx : j ≠ x) (hjy : j ≠ y) :
    cayleyBarValue (towerVariable x y j) = baseToTower (mvQbar j) := by
  simp only [towerVariable, if_neg hjx, if_neg hjy, cayleyBarValue,
    baseToTower, mvQbar, mvVar, map_add, map_one, map_pow, map_inv₀,
    map_div₀, map_ofNat]

theorem cayleyProduct_towerVariable_of_avoids
    {I : Type*} [DecidableEq I] (x y : I) (U : Finset I)
    (hx : x ∉ U) (hy : y ∉ U) :
    cayleyProduct (towerVariable x y) U =
      baseToTower (mvCayleyProduct U) := by
  rw [mvCayleyProduct_eq_prod]
  dsimp [cayleyProduct, baseToTower]
  simp only [map_prod]
  apply Finset.prod_congr rfl
  intro j hj
  exact cayleyValue_towerVariable_base (fun h ↦ hx (h ▸ hj))
    (fun h ↦ hy (h ▸ hj))

theorem cayleyBarProduct_towerVariable_of_avoids
    {I : Type*} [DecidableEq I] (x y : I) (U : Finset I)
    (hx : x ∉ U) (hy : y ∉ U) :
    cayleyBarProduct (towerVariable x y) U =
      baseToTower (mvCayleyBarProduct U) := by
  dsimp [cayleyBarProduct, mvCayleyBarProduct, baseToTower]
  simp only [map_prod]
  apply Finset.prod_congr rfl
  intro j hj
  exact cayleyBarValue_towerVariable_base (fun h ↦ hx (h ▸ hj))
    (fun h ↦ hy (h ▸ hj))

/-- Exact squared-difference product for the two distinguished variables.
The remaining factors on the `E` and `F` sides live in the multivariable base
field. -/
def cayleyPairDelta {I : Type*} [DecidableEq I]
    (E F : Finset I) : TowerField I :=
  let A := baseToTower (mvCayleyProduct E)
  let B := baseToTower (mvCayleyProduct F)
  let Abar := baseToTower (mvCayleyBarProduct E)
  let Bbar := baseToTower (mvCayleyBarProduct F)
  let qy := algebraMap (InnerField I) (TowerField I)
    (cayleyQ : InnerField I)
  let qby := algebraMap (InnerField I) (TowerField I)
    (cayleyQbar : InnerField I)
  (A * (cayleyQ : TowerField I) - B * qy) *
    (Abar * (cayleyQbar : TowerField I) - Bbar * qby)

theorem cayleyPairDelta_factorization
    {I : Type*} [DecidableEq I] (E F : Finset I) :
    cayleyPairDelta E F =
      baseToTower (mvCayleyProduct E * mvCayleyBarProduct E) *
        normalizedCayleyDelta (coefficientC E F) (coefficientCbar E F) := by
  have hA : mvCayleyProduct E ≠ 0 := mvCayleyProduct_ne_zero E
  have hAb : mvCayleyBarProduct E ≠ 0 := mvCayleyBarProduct_ne_zero E
  have hAt : (RatFunc.C (RatFunc.C (mvCayleyProduct E)) : TowerField I) ≠ 0 :=
    by simpa using RatFunc.C_injective.ne (RatFunc.C_injective.ne hA)
  have hAbt : (RatFunc.C (RatFunc.C (mvCayleyBarProduct E)) : TowerField I) ≠ 0 :=
    by simpa using RatFunc.C_injective.ne (RatFunc.C_injective.ne hAb)
  dsimp [cayleyPairDelta, normalizedCayleyDelta, coefficientC,
    coefficientCbar, baseToTower]
  simp only [map_mul, map_div₀, RatFunc.algebraMap_eq_C]
  field_simp [hAt, hAbt]

theorem not_isSquare_mul_of_isSquare
    {K : Type*} [Field K] {d s : K}
    (hd : ¬ IsSquare d) (hs : IsSquare s) (hs0 : s ≠ 0) :
    ¬ IsSquare (s * d) := by
  rcases hs with ⟨u, rfl⟩
  have hu : u ≠ 0 := by
    intro hu
    subst u
    exact hs0 (by simp)
  simpa [mul_assoc] using not_isSquare_mul_sq hd hu

/-- A completely quantified version of the nonedge calculation.  `E` and `F`
are the nonempty remnants of `S \ T` and `T \ S` after choosing one
distinguished variable on each side.  Equal cardinality and disjointness are
the only combinatorial facts used. -/
theorem cayleyPairDelta_not_isSquare
    {I : Type*} [DecidableEq I] {E F : Finset I}
    (hcard : E.card = F.card) (hE : E.Nonempty)
    (hdisj : Disjoint E F) :
    ¬ IsSquare (cayleyPairDelta E F) := by
  rw [cayleyPairDelta_factorization]
  apply @not_isSquare_mul_of_isSquare (TowerField I) _
  · apply normalizedCayleyDelta_not_isSquare
    · exact coefficientC_ne_zero E F
    · exact coefficientC_ne_one hcard hE hdisj
  · exact (mvCayleyProduct_mul_bar_isSquare E).map
      (algebraMap (MvField I) (TowerField I))
  · dsimp [baseToTower]
    simpa using (algebraMap (MvField I) (TowerField I)).injective.ne
      (mul_ne_zero (mvCayleyProduct_ne_zero E)
        (mvCayleyBarProduct_ne_zero E))

/-- Remove the common core and the distinguished variable on the left. -/
def leftRemnant {I : Type*} [DecidableEq I]
    (S T : Finset I) (x : I) : Finset I :=
  (S \ T).erase x

/-- Remove the common core and the distinguished variable on the right. -/
def rightRemnant {I : Type*} [DecidableEq I]
    (S T : Finset I) (y : I) : Finset I :=
  (T \ S).erase y

/-- Split a product over `S` into its common core with `T`, a chosen element
of `S \ T`, and the remaining elements of `S \ T`. -/
theorem prod_eq_core_mul_leftRemnant
    {K I : Type*} [CommMonoid K] [DecidableEq I]
    (f : I → K) (S T : Finset I) (x : I) (hx : x ∈ S \ T) :
    ∏ j ∈ S, f j =
      (∏ j ∈ S ∩ T, f j) * f x * ∏ j ∈ leftRemnant S T x, f j := by
  calc
    ∏ j ∈ S, f j = ∏ j ∈ S \ T ∪ S ∩ T, f j := by
      rw [Finset.sdiff_union_inter]
    _ = (∏ j ∈ S \ T, f j) * ∏ j ∈ S ∩ T, f j := by
      exact Finset.prod_union (Finset.disjoint_sdiff_inter S T)
    _ = (∏ j ∈ S ∩ T, f j) * f x *
        ∏ j ∈ leftRemnant S T x, f j := by
      rw [show S \ T = insert x (leftRemnant S T x) by
        simpa [leftRemnant] using (Finset.insert_erase hx).symm]
      rw [Finset.prod_insert (by simp [leftRemnant])]
      ac_rfl

/-- The symmetric product splitting on the `T` side. -/
theorem prod_eq_core_mul_rightRemnant
    {K I : Type*} [CommMonoid K] [DecidableEq I]
    (f : I → K) (S T : Finset I) (y : I) (hy : y ∈ T \ S) :
    ∏ j ∈ T, f j =
      (∏ j ∈ S ∩ T, f j) * f y * ∏ j ∈ rightRemnant S T y, f j := by
  calc
    ∏ j ∈ T, f j = ∏ j ∈ T \ S ∪ T ∩ S, f j := by
      rw [Finset.sdiff_union_inter]
    _ = (∏ j ∈ T \ S, f j) * ∏ j ∈ T ∩ S, f j := by
      exact Finset.prod_union (Finset.disjoint_sdiff_inter T S)
    _ = (∏ j ∈ S ∩ T, f j) * f y *
        ∏ j ∈ rightRemnant S T y, f j := by
      rw [show T \ S = insert y (rightRemnant S T y) by
        simpa [rightRemnant] using (Finset.insert_erase hy).symm]
      rw [Finset.prod_insert (by simp [rightRemnant]), Finset.inter_comm]
      ac_rfl

/-- Exact common-core/remnant factorization of the Cayley squared distance.
This is a finite-product identity, with no genericity assumption. -/
theorem cayleySquaredDistance_decomposition
    {K I : Type*} [Field K] [DecidableEq I]
    (v : I → K) (S T : Finset I) (x y : I)
    (hx : x ∈ S \ T) (hy : y ∈ T \ S) :
    cayleySquaredDistance v S T =
      (cayleyProduct v (S ∩ T) * cayleyBarProduct v (S ∩ T)) *
        ((cayleyValue (v x) * cayleyProduct v (leftRemnant S T x) -
            cayleyValue (v y) * cayleyProduct v (rightRemnant S T y)) *
          (cayleyBarValue (v x) * cayleyBarProduct v (leftRemnant S T x) -
            cayleyBarValue (v y) *
              cayleyBarProduct v (rightRemnant S T y))) := by
  simp only [cayleySquaredDistance, cayleyProduct, cayleyBarProduct]
  rw [prod_eq_core_mul_leftRemnant _ S T x hx,
    prod_eq_core_mul_rightRemnant _ S T y hy,
    prod_eq_core_mul_leftRemnant _ S T x hx,
    prod_eq_core_mul_rightRemnant _ S T y hy]
  ring

/-- The full squared-distance function, including the common product core.
The two distinguished variables are the two iterated `RatFunc` variables;
all other variables retain their original labels in the base field. -/
def cayleyNonedgeDelta {I : Type*} [DecidableEq I]
    (S T : Finset I) (x y : I) : TowerField I :=
  baseToTower
      (mvCayleyProduct (S ∩ T) * mvCayleyBarProduct (S ∩ T)) *
    cayleyPairDelta (leftRemnant S T x) (rightRemnant S T y)

/-- `cayleyNonedgeDelta` is not an auxiliary proxy: it is exactly the full
Cayley set-product squared distance under the canonical independent-variable
assignment. -/
theorem cayleyNonedgeDelta_eq_cayleySquaredDistance
    {I : Type*} [DecidableEq I] {S T : Finset I} {x y : I}
    (hx : x ∈ S \ T) (hy : y ∈ T \ S) :
    cayleyNonedgeDelta S T x y =
      cayleySquaredDistance (towerVariable x y) S T := by
  have hxS : x ∈ S := (Finset.mem_sdiff.mp hx).1
  have hxT : x ∉ T := (Finset.mem_sdiff.mp hx).2
  have hyT : y ∈ T := (Finset.mem_sdiff.mp hy).1
  have hyS : y ∉ S := (Finset.mem_sdiff.mp hy).2
  have hxy : x ≠ y := by
    intro h
    exact hxT (h ▸ hyT)
  have hxCore : x ∉ S ∩ T := by simp [hxT]
  have hyCore : y ∉ S ∩ T := by simp [hyS]
  have hxLeft : x ∉ leftRemnant S T x := by simp [leftRemnant]
  have hyLeft : y ∉ leftRemnant S T x := by
    intro h
    have hs := (Finset.mem_erase.mp h).2
    exact (Finset.mem_sdiff.mp hs).2 hyT
  have hxRight : x ∉ rightRemnant S T y := by
    intro h
    have hs := (Finset.mem_erase.mp h).2
    exact (Finset.mem_sdiff.mp hs).2 hxS
  have hyRight : y ∉ rightRemnant S T y := by simp [rightRemnant]
  symm
  rw [cayleySquaredDistance_decomposition (towerVariable x y) S T x y hx hy]
  rw [cayleyProduct_towerVariable_of_avoids x y (S ∩ T) hxCore hyCore,
    cayleyBarProduct_towerVariable_of_avoids x y (S ∩ T) hxCore hyCore,
    cayleyValue_towerVariable_left hxy,
    cayleyProduct_towerVariable_of_avoids x y (leftRemnant S T x)
      hxLeft hyLeft,
    cayleyValue_towerVariable_right hxy,
    cayleyProduct_towerVariable_of_avoids x y (rightRemnant S T y)
      hxRight hyRight,
    cayleyBarValue_towerVariable_left hxy,
    cayleyBarProduct_towerVariable_of_avoids x y (leftRemnant S T x)
      hxLeft hyLeft,
    cayleyBarValue_towerVariable_right hxy,
    cayleyBarProduct_towerVariable_of_avoids x y (rightRemnant S T y)
      hxRight hyRight]
  dsimp [cayleyNonedgeDelta, cayleyPairDelta]
  simp only [baseToTower, map_mul]
  ring

theorem remnant_card_eq
    {I : Type*} [DecidableEq I] {S T : Finset I} {x y : I}
    (hcard : S.card = T.card) (hx : x ∈ S \ T) (hy : y ∈ T \ S) :
    (leftRemnant S T x).card = (rightRemnant S T y).card := by
  dsimp [leftRemnant, rightRemnant]
  rw [Finset.card_erase_of_mem hx, Finset.card_erase_of_mem hy]
  exact congrArg (· - 1) (Finset.card_sdiff_comm hcard)

theorem remnants_disjoint
    {I : Type*} [DecidableEq I] (S T : Finset I) (x y : I) :
    Disjoint (leftRemnant S T x) (rightRemnant S T y) := by
  apply Finset.disjoint_left.mpr
  intro j hjE hjF
  have hjST : j ∈ S \ T := (Finset.mem_erase.mp hjE).2
  have hjTS : j ∈ T \ S := (Finset.mem_erase.mp hjF).2
  exact (Finset.mem_sdiff.mp hjST).2 (Finset.mem_sdiff.mp hjTS).1

theorem leftRemnant_nonempty
    {I : Type*} [DecidableEq I] {S T : Finset I} {x : I}
    (hx : x ∈ S \ T) (hlarge : 2 ≤ (S \ T).card) :
    (leftRemnant S T x).Nonempty := by
  rw [← Finset.card_pos]
  dsimp [leftRemnant]
  rw [Finset.card_erase_of_mem hx]
  omega

theorem cayleyNonedgeDelta_not_isSquare_of_choice
    {I : Type*} [DecidableEq I] {S T : Finset I} {x y : I}
    (hcard : S.card = T.card) (hx : x ∈ S \ T) (hy : y ∈ T \ S)
    (hlarge : 2 ≤ (S \ T).card) :
    ¬ IsSquare (cayleyNonedgeDelta S T x y) := by
  dsimp [cayleyNonedgeDelta]
  apply @not_isSquare_mul_of_isSquare (TowerField I) _
  · exact cayleyPairDelta_not_isSquare
      (remnant_card_eq hcard hx hy)
      (leftRemnant_nonempty hx hlarge)
      (remnants_disjoint S T x y)
  · exact (mvCayleyProduct_mul_bar_isSquare (S ∩ T)).map
      (algebraMap (MvField I) (TowerField I))
  · dsimp [baseToTower]
    simpa using (algebraMap (MvField I) (TowerField I)).injective.ne
      (mul_ne_zero (mvCayleyProduct_ne_zero (S ∩ T))
        (mvCayleyBarProduct_ne_zero (S ∩ T)))

/-- Equal-cardinality distinct nonadjacent sets have symmetric differences of
size at least two. -/
theorem two_le_card_sdiff_of_equal_card_nonedge
    {I : Type*} [DecidableEq I] {S T : Finset I}
    (hcard : S.card = T.card) (hne : S ≠ T)
    (hnadj : (S \ T).card ≠ 1) :
    2 ≤ (S \ T).card := by
  have hzero : (S \ T).card ≠ 0 := by
    intro hz
    have hsub : S ⊆ T := by
      rw [← Finset.sdiff_eq_empty_iff_subset]
      exact Finset.card_eq_zero.mp hz
    exact hne (Finset.eq_of_subset_of_card_le hsub (by omega))
  omega

/-- Full finite-set form of the nonsquare nonedge lemma.  The witnesses `x`
and `y` merely choose one variable from each side of the symmetric difference;
the resulting rational function is the product-model squared distance after a
birational relabelling of those two independent variables. -/
theorem exists_cayleyNonedgeDelta_not_isSquare
    {I : Type*} [DecidableEq I] {S T : Finset I}
    (hcard : S.card = T.card) (hne : S ≠ T)
    (hnadj : (S \ T).card ≠ 1) :
    ∃ x ∈ S \ T, ∃ y ∈ T \ S,
      ¬ IsSquare (cayleyNonedgeDelta S T x y) := by
  have hlarge : 2 ≤ (S \ T).card :=
    two_le_card_sdiff_of_equal_card_nonedge hcard hne hnadj
  have hlarge' : 2 ≤ (T \ S).card := by
    rw [← Finset.card_sdiff_comm hcard]
    exact hlarge
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by omega) hlarge)
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by omega) hlarge')
  exact ⟨x, hx, y, hy,
    cayleyNonedgeDelta_not_isSquare_of_choice hcard hx hy hlarge⟩

/-- Lemma 3.3 in Johnson-graph language.  The two vertices supply the equal
cardinality automatically; failure of Johnson adjacency forces symmetric
difference at least two. -/
theorem johnsonNonedge_cayleySquaredDistance_nonsquare
    {r : ℕ} {S T : Erdos130.Johnson.Vertex r}
    (hne : S ≠ T) (hnadj : ¬ Erdos130.Johnson.Adjacent S T) :
    ∃ x ∈ S.1 \ T.1, ∃ y ∈ T.1 \ S.1,
      ¬ IsSquare (cayleyNonedgeDelta S.1 T.1 x y) := by
  have hcard : S.1.card = T.1.card := S.2.trans T.2.symm
  have hleft : (S.1 \ T.1).card ≠ 1 := by
    intro h
    apply hnadj
    refine ⟨h, ?_⟩
    rw [← Finset.card_sdiff_comm hcard]
    exact h
  exact exists_cayleyNonedgeDelta_not_isSquare hcard
    (fun h ↦ hne (Subtype.ext h)) hleft

/-- Lemma 3.3 in its exact set-product form.  Unlike the preceding convenient
factorized statement, the expression here is literally

`(z_S-z_T)(z̄_S-z̄_T)`

for the Cayley factors under the independent tower assignment.  The earlier
birational bridge identifies this set-product with the squared distance in the
original `ProductModel`. -/
theorem johnsonNonedge_exactCayleySquaredDistance_nonsquare
    {r : ℕ} {S T : Erdos130.Johnson.Vertex r}
    (hne : S ≠ T) (hnadj : ¬ Erdos130.Johnson.Adjacent S T) :
    ∃ x ∈ S.1 \ T.1, ∃ y ∈ T.1 \ S.1,
      ¬ IsSquare
        (cayleySquaredDistance (towerVariable x y) S.1 T.1) := by
  obtain ⟨x, hx, y, hy, hns⟩ :=
    johnsonNonedge_cayleySquaredDistance_nonsquare hne hnadj
  refine ⟨x, hx, y, hy, ?_⟩
  rwa [cayleyNonedgeDelta_eq_cayleySquaredDistance hx hy] at hns

end IndependentRemainingVariables

end

end Erdos130.NonedgeNonsquare
