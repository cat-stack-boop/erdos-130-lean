import Erdos130.SpecializationDense
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Order.Interval.Set.Infinite

/-!
# Multivariate open-condition specialization

The arithmetic specialization ultimately has to avoid finitely many poles,
collisions, and line/circle determinants.  This file supplies the exact
Zariski-open density fact needed for that step over the rationals.  It is
proved from multivariate polynomial function extensionality over infinite
domains, not postulated as a genericity principle.
-/

namespace Erdos130.Specialization

noncomputable section

open MvPolynomial

set_option maxHeartbeats 1000000
set_option maxRecDepth 2000

/-- A nonzero multivariate polynomial over an infinite integral domain has a
nonzero value in every box whose coordinate sets are infinite. -/
theorem exists_eval_ne_zero_in_infinite_box
    {σ R : Type*} [CommRing R] [IsDomain R]
    (P : MvPolynomial σ R) (hP : P ≠ 0)
    (s : σ → Set R) (hs : ∀ i, (s i).Infinite) :
    ∃ x : σ → R, x ∈ Set.pi Set.univ s ∧ MvPolynomial.eval x P ≠ 0 := by
  by_contra h
  push Not at h
  apply hP
  apply MvPolynomial.funext_set s hs
  intro x hx
  simpa using h x hx

/-- Simultaneously avoid a finite collection of nonzero multivariate
polynomials in an arbitrary rational open box. -/
theorem exists_rational_box_avoiding
    {σ κ : Type*} [Fintype κ]
    (P : κ → MvPolynomial σ ℚ) (hP : ∀ k, P k ≠ 0)
    (lo hi : σ → ℚ) (hbox : ∀ i, lo i < hi i) :
    ∃ x : σ → ℚ,
      (∀ i, lo i < x i ∧ x i < hi i) ∧
      ∀ k, MvPolynomial.eval x (P k) ≠ 0 := by
  classical
  let Q : MvPolynomial σ ℚ := ∏ k, P k
  have hQ : Q ≠ 0 := by
    dsimp [Q]
    exact Finset.prod_ne_zero_iff.mpr (by simpa using hP)
  let s : σ → Set ℚ := fun i => Set.Ioo (lo i) (hi i)
  have hs : ∀ i, (s i).Infinite := by
    intro i
    exact Set.Ioo_infinite (hbox i)
  obtain ⟨x, hxbox, hxQ⟩ :=
    exists_eval_ne_zero_in_infinite_box Q hQ s hs
  refine ⟨x, ?_, ?_⟩
  · intro i
    exact hxbox i (Set.mem_univ i)
  · intro k hk
    apply hxQ
    dsimp [Q]
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ k) hk

/-- The finite-list form, convenient when the forbidden conditions have
already been collected into one `Finset`. -/
theorem exists_rational_box_avoiding_finset
    {σ : Type*} (P : Finset (MvPolynomial σ ℚ))
    (hP : ∀ Q ∈ P, Q ≠ 0)
    (lo hi : σ → ℚ) (hbox : ∀ i, lo i < hi i) :
    ∃ x : σ → ℚ,
      (∀ i, lo i < x i ∧ x i < hi i) ∧
      ∀ Q ∈ P, MvPolynomial.eval x Q ≠ 0 := by
  classical
  let κ := {Q // Q ∈ P}
  let F : κ → MvPolynomial σ ℚ := fun Q => Q.1
  obtain ⟨x, hx, havoid⟩ :=
    exists_rational_box_avoiding F (fun Q => hP Q.1 Q.2) lo hi hbox
  refine ⟨x, hx, ?_⟩
  intro Q hQ
  exact havoid ⟨Q, hQ⟩

/-- Coordinatewise version of dense CRT with one common denominator.  The
same denominator is important when clearing a multivariate polynomial: after
multiplication by a single power of `D`, evaluation at `N / D` has an
integral numerator. -/
theorem exists_common_denominator_fraction_mem_box
    {σ : Type*} [Fintype σ]
    (m : ℕ) (hm : 0 < m) (w : σ → ℤ)
    (a b : σ → ℝ) (hab : ∀ i, a i < b i) :
    ∃ D : ℕ, 0 < D ∧ D % m = 1 % m ∧
      ∃ N : σ → ℤ,
        (∀ i, N i ≡ w i [ZMOD (m : ℤ)]) ∧
        ∀ i, a i < (N i : ℝ) / D ∧ (N i : ℝ) / D < b i := by
  classical
  let B : ℝ := ∑ i : σ, 1 / (b i - a i)
  obtain ⟨d, hd⟩ := exists_nat_gt B
  have hdgap : ∀ i, (1 : ℝ) < (d : ℝ) * (b i - a i) := by
    intro i
    have hgap : 0 < b i - a i := sub_pos.mpr (hab i)
    have hterm_nonneg : ∀ j : σ, 0 ≤ (1 : ℝ) / (b j - a j) := by
      intro j
      exact (div_nonneg zero_le_one (sub_nonneg.mpr (le_of_lt (hab j))))
    have hleB : (1 : ℝ) / (b i - a i) ≤ B := by
      dsimp [B]
      exact Finset.single_le_sum (fun j hj => hterm_nonneg j)
        (Finset.mem_univ i)
    have hrecip_lt : (1 : ℝ) / (b i - a i) < d := hleB.trans_lt hd
    exact (div_lt_iff₀ hgap).mp (by simpa [one_div] using hrecip_lt)
  let D : ℕ := 1 + m * d
  have hD : 0 < D := by simp [D]
  have hDmod : D % m = 1 % m := by
    simp [D, Nat.add_mod]
  have hmreal : (0 : ℝ) < m := by exact_mod_cast hm
  have hwide : ∀ i, (m : ℝ) < (D : ℝ) * (b i - a i) := by
    intro i
    dsimp [D]
    push_cast
    have hgap : 0 < b i - a i := sub_pos.mpr (hab i)
    have hmul : (m : ℝ) < (m : ℝ) * ((d : ℝ) * (b i - a i)) :=
      by simpa using mul_lt_mul_of_pos_left (hdgap i) hmreal
    calc
      (m : ℝ) < (m : ℝ) * ((d : ℝ) * (b i - a i)) := hmul
      _ < (1 + (m : ℝ) * d) * (b i - a i) := by
        rw [show (1 + (m : ℝ) * d) * (b i - a i) =
          (b i - a i) + (m : ℝ) * ((d : ℝ) * (b i - a i)) by ring]
        exact lt_add_of_pos_left _ hgap
  let x : σ → ℝ := fun i => ((D : ℝ) * a i - (w i : ℝ)) / (m : ℝ)
  let n : σ → ℤ := fun i => ⌊x i⌋ + 1
  let N : σ → ℤ := fun i => w i + (m : ℤ) * n i
  have hnlo : ∀ i, x i < (n i : ℝ) := by
    intro i
    dsimp [n]
    simpa using Int.lt_floor_add_one (x i)
  have hnhi : ∀ i, (n i : ℝ) ≤ x i + 1 := by
    intro i
    dsimp [n]
    push_cast
    linarith [Int.floor_le (x i)]
  have hNlo : ∀ i, (D : ℝ) * a i < (N i : ℝ) := by
    intro i
    have hi := hnlo i
    dsimp [x] at hi
    push_cast at hi
    have hmne : (m : ℝ) ≠ 0 := ne_of_gt hmreal
    field_simp [hmne] at hi
    dsimp [N]
    push_cast
    change (D : ℝ) * a i < (w i : ℝ) + (m : ℝ) * (n i : ℝ)
    nlinarith
  have hNhi : ∀ i, (N i : ℝ) < (D : ℝ) * b i := by
    intro i
    have hi := hnhi i
    have hbound : (N i : ℝ) ≤ (D : ℝ) * a i + (m : ℝ) := by
      dsimp [x] at hi
      push_cast at hi
      have hmne : (m : ℝ) ≠ 0 := ne_of_gt hmreal
      field_simp [hmne] at hi
      dsimp [N]
      push_cast
      change (w i : ℝ) + (m : ℝ) * (n i : ℝ) ≤
        (D : ℝ) * a i + (m : ℝ)
      nlinarith
    nlinarith [hwide i]
  refine ⟨D, hD, hDmod, N, ?_, ?_⟩
  · intro i
    exact Int.modEq_add_fac_self
  · intro i
    constructor
    · exact (lt_div_iff₀ (by exact_mod_cast hD)).mpr
        (by simpa [mul_comm] using hNlo i)
    · exact (div_lt_iff₀ (by exact_mod_cast hD)).mpr
        (by simpa [mul_comm] using hNhi i)

/-- Integral numerator obtained by homogenizing a multivariate polynomial to
its total degree and substituting a common numerator vector and denominator. -/
def mvHomogenizedEval {σ : Type*} (P : MvPolynomial σ ℤ)
    (N : σ → ℤ) (D : ℤ) : ℤ :=
  ∑ s ∈ P.support,
    P.coeff s * (∏ i ∈ s.support, N i ^ s i) *
      D ^ (P.totalDegree - s.sum fun _ e => e)

/-- Multivariate homogenized evaluation preserves congruences when every
coordinate numerator has the prescribed residue and the common denominator
is congruent to one. -/
theorem mvHomogenizedEval_modEq {σ : Type*}
    (P : MvPolynomial σ ℤ) {m D : ℤ} {N w : σ → ℤ}
    (hN : ∀ i, N i ≡ w i [ZMOD m]) (hD : D ≡ 1 [ZMOD m]) :
    mvHomogenizedEval P N D ≡ MvPolynomial.eval w P [ZMOD m] := by
  classical
  unfold mvHomogenizedEval
  rw [MvPolynomial.eval_eq]
  apply Int.ModEq.sum
  intro s hs
  have hprod :
      (∏ i ∈ s.support, N i ^ s i) ≡
        (∏ i ∈ s.support, w i ^ s i) [ZMOD m] := by
    apply Int.ModEq.prod
    intro i hi
    exact (hN i).pow (s i)
  have hterm := ((Int.ModEq.refl (P.coeff s)).mul hprod).mul
    (hD.pow (P.totalDegree - s.sum fun _ e => e))
  simpa using hterm

private theorem mv_monomial_common_denominator
    {σ : Type*} (s : σ →₀ ℕ) (c : ℤ) (N : σ → ℤ)
    {D d : ℕ} (hD : 0 < D)
    (hdeg : s.sum (fun _ e => e) ≤ d) :
    (c : ℚ) * (∏ i ∈ s.support, ((N i : ℚ) / D) ^ s i) =
      ((c * (∏ i ∈ s.support, N i ^ s i) *
        (D : ℤ) ^ (d - s.sum fun _ e => e) : ℤ) : ℚ) /
          (D : ℚ) ^ d := by
  classical
  have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have hsum :
      ∑ i ∈ s.support, s i = s.sum (fun _ e => e) := rfl
  simp_rw [div_pow]
  rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, hsum]
  push_cast
  simp only [← mul_div_assoc]
  apply (div_eq_div_iff (pow_ne_zero _ hDq) (pow_ne_zero _ hDq)).2
  have hpow : (D : ℚ) ^ d =
      (D : ℚ) ^ (d - s.sum (fun _ e => e)) *
        (D : ℚ) ^ s.sum (fun _ e => e) := by
    rw [← pow_add, Nat.sub_add_cancel hdeg]
  rw [hpow]
  ring

/-- Exact multivariate analogue of `eval_rat_eq_homogenizedEval_div`. -/
theorem mv_eval_rat_eq_homogenizedEval_div
    {σ : Type*} (P : MvPolynomial σ ℤ) (N : σ → ℤ) {D : ℕ}
    (hD : 0 < D) :
    P.eval₂ (Int.castRingHom ℚ) (fun i => (N i : ℚ) / D) =
      (mvHomogenizedEval P N D : ℚ) / (D : ℚ) ^ P.totalDegree := by
  classical
  rw [MvPolynomial.eval₂_eq]
  unfold mvHomogenizedEval
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro s hs
  change ((MvPolynomial.coeff s P : ℤ) : ℚ) *
      (∏ i ∈ s.support, ((N i : ℚ) / D) ^ s i) = _
  convert mv_monomial_common_denominator s (P.coeff s) N hD
      (MvPolynomial.le_totalDegree hs) using 1 <;> push_cast <;> rfl

/-- A simple multivariate root modulo `p²`, transported through a common
denominator congruent to one, gives valuation exactly one at the resulting
rational point. -/
theorem padicValRat_mv_eval_eq_one_of_modEq
    {σ : Type*} (P : MvPolynomial σ ℤ) {p D : ℕ}
    (hp : p.Prime) (hDpos : 0 < D) {N w : σ → ℤ}
    (hN : ∀ i, N i ≡ w i [ZMOD ((p : ℤ) ^ 2)])
    (hDone : (D : ℤ) ≡ 1 [ZMOD ((p : ℤ) ^ 2)])
    (hdiv : (p : ℤ) ∣ MvPolynomial.eval w P)
    (hnot : ¬((p : ℤ) ^ 2) ∣ MvPolynomial.eval w P) :
    padicValRat p
      (P.eval₂ (Int.castRingHom ℚ) (fun i => (N i : ℚ) / D)) = 1 := by
  letI : Fact p.Prime := ⟨hp⟩
  let A : ℤ := mvHomogenizedEval P N D
  have heval2 : A ≡ MvPolynomial.eval w P [ZMOD ((p : ℤ) ^ 2)] :=
    mvHomogenizedEval_modEq P hN hDone
  have hnotA : ¬((p : ℤ) ^ 2) ∣ A := by
    intro hbad
    exact hnot (heval2.dvd_iff.mp hbad)
  have hpPow : (p : ℤ) ∣ (p : ℤ) ^ 2 := dvd_pow_self _ (by omega)
  have heval1 : A ≡ MvPolynomial.eval w P [ZMOD (p : ℤ)] :=
    heval2.of_dvd hpPow
  have hdivA : (p : ℤ) ∣ A := heval1.dvd_iff.mpr hdiv
  have hAval : padicValRat p (A : ℚ) = 1 :=
    padicValRat_int_eq_one_of_dvd_not_sq_dvd hdivA hnotA
  have hAne : (A : ℚ) ≠ 0 := by
    intro hAz
    have hz : padicValRat p (A : ℚ) = 0 := by rw [hAz, padicValRat.zero]
    omega
  have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hDpos.ne'
  have hDpow : (D : ℚ) ^ P.totalDegree ≠ 0 := pow_ne_zero _ hDq
  have hpD : p ∣ p ^ 2 := dvd_pow_self _ (by omega)
  have hDmodp2 : D ≡ 1 [MOD p ^ 2] := by
    rw [← Int.natCast_modEq_iff]
    simpa only [Nat.cast_pow] using hDone
  have hDval : padicValRat p (D : ℚ) = 0 :=
    padicValRat_natCast_eq_zero_of_modEq_one hp (hDmodp2.of_dvd hpD)
  rw [mv_eval_rat_eq_homogenizedEval_div P N hDpos,
    padicValRat.div hAne hDpow, hAval, padicValRat.pow hDq, hDval]
  simp

/-- A nonzero multivariate value modulo `p`, transported through a common
denominator congruent to one, has valuation zero at the rational point. -/
theorem padicValRat_mv_eval_eq_zero_of_modEq
    {σ : Type*} (P : MvPolynomial σ ℤ) {p D : ℕ}
    (hp : p.Prime) (hDpos : 0 < D) {N w : σ → ℤ}
    (hN : ∀ i, N i ≡ w i [ZMOD (p : ℤ)])
    (hDone : (D : ℤ) ≡ 1 [ZMOD (p : ℤ)])
    (hnot : ¬(p : ℤ) ∣ MvPolynomial.eval w P) :
    padicValRat p
      (P.eval₂ (Int.castRingHom ℚ) (fun i => (N i : ℚ) / D)) = 0 := by
  letI : Fact p.Prime := ⟨hp⟩
  let A : ℤ := mvHomogenizedEval P N D
  have heval : A ≡ MvPolynomial.eval w P [ZMOD (p : ℤ)] :=
    mvHomogenizedEval_modEq P hN hDone
  have hnotA : ¬(p : ℤ) ∣ A := by
    intro hbad
    exact hnot (heval.dvd_iff.mp hbad)
  have hAneZ : A ≠ 0 := by
    intro hAz
    apply hnotA
    rw [hAz]
    exact dvd_zero _
  have hAne : (A : ℚ) ≠ 0 := by exact_mod_cast hAneZ
  have hAval : padicValRat p (A : ℚ) = 0 := by
    rw [padicValRat.of_int]
    exact_mod_cast padicValInt.eq_zero_of_not_dvd hnotA
  have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hDpos.ne'
  have hDpow : (D : ℚ) ^ P.totalDegree ≠ 0 := pow_ne_zero _ hDq
  have hDmodp : D ≡ 1 [MOD p] := by
    rw [← Int.natCast_modEq_iff]
    exact hDone
  have hDval : padicValRat p (D : ℚ) = 0 :=
    padicValRat_natCast_eq_zero_of_modEq_one hp hDmodp
  rw [mv_eval_rat_eq_homogenizedEval_div P N hDpos,
    padicValRat.div hAne hDpow, hAval, padicValRat.pow hDq, hDval]
  simp

/-- Coordinatewise CRT plus common-denominator approximation for a finite
system of multivariate odd factors and their obstacles.  This theorem is the
last arithmetic step needed once the geometry supplies, for each nonedge, a
factor value of order one and a cofactor/denominator value of order zero at a
private prime. -/
theorem exists_rat_point_in_box_factor_one_obstacle_zero
    {σ ι : Type*} [Fintype σ] [Fintype ι] [DecidableEq ι]
    (G B : ι → MvPolynomial σ ℤ)
    (p : ι → ℕ) (w : ι → σ → ℤ)
    (hinj : Function.Injective p) (hp : ∀ i, (p i).Prime)
    (hdiv : ∀ i, (p i : ℤ) ∣ MvPolynomial.eval (w i) (G i))
    (hnot : ∀ i, ¬((p i : ℤ) ^ 2) ∣ MvPolynomial.eval (w i) (G i))
    (hBunit : ∀ i, ¬(p i : ℤ) ∣ MvPolynomial.eval (w i) (B i))
    (a b : σ → ℝ) (hab : ∀ j, a j < b j) :
    ∃ x : σ → ℚ,
      (∀ j, a j < (x j : ℝ) ∧ (x j : ℝ) < b j) ∧
      (∀ i, padicValRat (p i)
        ((G i).eval₂ (Int.castRingHom ℚ) x) = 1) ∧
      ∀ i, padicValRat (p i)
        ((B i).eval₂ (Int.castRingHom ℚ) x) = 0 := by
  classical
  have hcoordCRT : ∀ j : σ, ∃ W : ℤ,
      ∀ i, (p i : ℤ) ^ 2 ∣ W - w i j := by
    intro j
    exact exists_int_congruent_mod_prime_sq p hp hinj (fun i => w i j)
  choose W hW using hcoordCRT
  let M : ℕ := ∏ i, p i ^ 2
  have hM : 0 < M := by
    dsimp [M]
    apply Finset.prod_pos
    intro i hi
    exact pow_pos (hp i).pos 2
  obtain ⟨D, hDpos, hDmod, N, hNmod, hbox⟩ :=
    exists_common_denominator_fraction_mem_box M hM W a b hab
  let x : σ → ℚ := fun j => (N j : ℚ) / D
  have hp2dvdM : ∀ i, (p i : ℤ) ^ 2 ∣ (M : ℤ) := by
    intro i
    have hnat : p i ^ 2 ∣ M := by
      dsimp [M]
      exact Finset.dvd_prod_of_mem (fun k => p k ^ 2) (Finset.mem_univ i)
    exact_mod_cast hnat
  have hN_to_w : ∀ i j, N j ≡ w i j [ZMOD ((p i : ℤ) ^ 2)] := by
    intro i j
    have hNW : N j ≡ W j [ZMOD ((p i : ℤ) ^ 2)] :=
      (hNmod j).of_dvd (hp2dvdM i)
    have hWw : W j ≡ w i j [ZMOD ((p i : ℤ) ^ 2)] := by
      rw [Int.modEq_iff_dvd]
      simpa only [neg_sub] using dvd_neg.mpr (hW j i)
    exact hNW.trans hWw
  have hD_to_one : ∀ i, (D : ℤ) ≡ 1 [ZMOD ((p i : ℤ) ^ 2)] := by
    intro i
    have hDMnat : D ≡ 1 [MOD M] := hDmod
    have hDM : (D : ℤ) ≡ 1 [ZMOD (M : ℤ)] :=
      (Int.natCast_modEq_iff).2 hDMnat
    exact hDM.of_dvd (hp2dvdM i)
  have hGval : ∀ i, padicValRat (p i)
      ((G i).eval₂ (Int.castRingHom ℚ) x) = 1 := by
    intro i
    change padicValRat (p i)
      ((G i).eval₂ (Int.castRingHom ℚ)
        (fun j => (N j : ℚ) / D)) = 1
    exact padicValRat_mv_eval_eq_one_of_modEq (G i) (hp i) hDpos
      (hN_to_w i) (hD_to_one i) (hdiv i) (hnot i)
  have hBval : ∀ i, padicValRat (p i)
      ((B i).eval₂ (Int.castRingHom ℚ) x) = 0 := by
    intro i
    have hpPow : (p i : ℤ) ∣ (p i : ℤ) ^ 2 := dvd_pow_self _ (by omega)
    change padicValRat (p i)
      ((B i).eval₂ (Int.castRingHom ℚ)
        (fun j => (N j : ℚ) / D)) = 0
    exact padicValRat_mv_eval_eq_zero_of_modEq (B i) (hp i) hDpos
      (fun j => (hN_to_w i j).of_dvd hpPow)
      ((hD_to_one i).of_dvd hpPow) (hBunit i)
  refine ⟨x, ?_, hGval, hBval⟩
  intro j
  simpa [x] using hbox j

end

end Erdos130.Specialization
