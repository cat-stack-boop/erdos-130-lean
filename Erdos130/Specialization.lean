import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Data.Real.Archimedean
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Arithmetic foundations for simultaneous specialization

This file develops the number-theoretic part of the specialization argument.
In particular, odd `p`-adic valuation is proved to obstruct rational squares,
and a simple root modulo `p` is lifted to a residue modulo `p²` at which the
polynomial has valuation exactly one.  The eventual simultaneous lemma uses
one different prime for each selected irreducible factor.
-/

namespace Erdos130.Specialization

noncomputable section

open Polynomial
open scoped Function

set_option maxHeartbeats 1000000
set_option maxRecDepth 2000

theorem not_isSquare_of_padicValRat_not_even {p : ℕ} [Fact p.Prime]
    {q : ℚ} (hodd : ¬Even (padicValRat p q)) : ¬IsSquare q := by
  intro hsq
  rcases hsq with ⟨w, rfl⟩
  by_cases hw : w = 0
  · subst w
    exact hodd ⟨0, by simp⟩
  · apply hodd
    refine ⟨padicValRat p w, ?_⟩
    rw [padicValRat.mul hw hw]

theorem not_isSquare_of_padicValRat_odd {p : ℕ} [Fact p.Prime]
    {q : ℚ} {z : ℤ} (hval : padicValRat p q = 2 * z + 1) :
    ¬IsSquare q := by
  apply not_isSquare_of_padicValRat_not_even (p := p)
  intro heven
  obtain ⟨w, hw⟩ := heven
  rw [hval] at hw
  omega

/-- First-order Taylor expansion modulo a square-zero increment. -/
theorem eval_add_mul_mod_sq (p : ℕ) (G : ℤ[X]) (r k : ℤ) :
    ((p : ℤ) ^ 2) ∣
      G.eval (r + k * p) - (G.eval r + G.derivative.eval r * (k * p)) := by
  obtain ⟨c, hc⟩ := G.exists_mul_sq_add_linear_part_eq_eval_add r (k * p)
  have hrewrite :
      G.eval (r + k * p) - (G.eval r + G.derivative.eval r * (k * p)) =
        c * (k * p) ^ 2 := by
    rw [← hc]
    ring
  rw [hrewrite]
  refine ⟨c * k ^ 2, ?_⟩
  ring

/-- If `r` is a simple root modulo a prime `p`, either `r` itself or `r+p`
is a root modulo `p` but not modulo `p²`.  This is the exact lift needed for
the odd-valuation specialization; no form of Hensel's lemma is assumed. -/
theorem exists_lift_prime_dvd_not_sq_dvd_modEq {p : ℕ} (hp : p.Prime)
    (G : ℤ[X]) (r : ℤ)
    (hroot : (p : ℤ) ∣ G.eval r)
    (hsimple : ¬(p : ℤ) ∣ G.derivative.eval r) :
    ∃ w : ℤ, (p : ℤ) ∣ G.eval w ∧ ¬((p : ℤ) ^ 2) ∣ G.eval w ∧
      w ≡ r [ZMOD (p : ℤ)] := by
  by_cases hsq : ((p : ℤ) ^ 2) ∣ G.eval r
  · refine ⟨r + p, ?_, ?_, by
        simpa using
          (Int.modEq_add_fac_self (a := r) (n := (p : ℤ)) (t := 1))⟩
    · have hdiff := Polynomial.sub_dvd_eval_sub (r + p) r G
      have hpDiff : (p : ℤ) ∣ (r + p) - r := by simp
      have hevDiff : (p : ℤ) ∣ G.eval (r + p) - G.eval r :=
        hpDiff.trans hdiff
      have hadd := dvd_add hevDiff hroot
      simpa using hadd
    · intro hbad
      obtain ⟨c, hc⟩ := G.exists_mul_sq_add_linear_part_eq_eval_add r (p : ℤ)
      have htaylor :
          G.eval (r + p) = c * (p : ℤ) ^ 2 + G.derivative.eval r * p + G.eval r := by
        simpa [add_comm] using hc.symm
      have hpd : ((p : ℤ) ^ 2) ∣ G.derivative.eval r * p := by
        obtain ⟨a, ha⟩ := hbad
        obtain ⟨b, hb⟩ := hsq
        refine ⟨a - c - b, ?_⟩
        calc
          G.derivative.eval r * p =
              G.eval (r + p) - c * (p : ℤ) ^ 2 - G.eval r := by
                rw [htaylor]
                ring
          _ = ((p : ℤ) ^ 2) * (a - c - b) := by
                rw [ha, hb]
                ring
      have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
      apply hsimple
      obtain ⟨a, ha⟩ := hpd
      refine ⟨a, ?_⟩
      apply mul_right_cancel₀ hp0
      calc
          G.derivative.eval r * p = ((p : ℤ) ^ 2) * a := ha
        _ = (p * a) * p := by ring
  · exact ⟨r, hroot, hsq, Int.ModEq.rfl⟩

/-- The divisibility-only projection of the congruent simple-lift lemma. -/
theorem exists_lift_prime_dvd_not_sq_dvd {p : ℕ} (hp : p.Prime)
    (G : ℤ[X]) (r : ℤ)
    (hroot : (p : ℤ) ∣ G.eval r)
    (hsimple : ¬(p : ℤ) ∣ G.derivative.eval r) :
    ∃ w : ℤ, (p : ℤ) ∣ G.eval w ∧ ¬((p : ℤ) ^ 2) ∣ G.eval w := by
  obtain ⟨w, hw, hw2, _⟩ :=
    exists_lift_prime_dvd_not_sq_dvd_modEq hp G r hroot hsimple
  exact ⟨w, hw, hw2⟩

theorem padicValRat_int_eq_one_of_dvd_not_sq_dvd {p : ℕ} [Fact p.Prime]
    {z : ℤ} (hdiv : (p : ℤ) ∣ z) (hnot : ¬((p : ℤ) ^ 2) ∣ z) :
    padicValRat p (z : ℚ) = 1 := by
  have hz : z ≠ 0 := by
    intro hz
    subst z
    exact hnot (dvd_zero _)
  rw [padicValRat.of_int_multiplicity (Fact.out : p.Prime).ne_one hz]
  have hfin : FiniteMultiplicity (p : ℤ) z :=
    padicValRat.finite_int_prime_iff.mpr hz
  have hmult : multiplicity (p : ℤ) z = 1 := by
    apply (hfin.multiplicity_eq_iff).2
    simpa using And.intro hdiv hnot
  exact_mod_cast hmult

theorem exists_simple_lift_padicValRat_eq_one {p : ℕ} (hp : p.Prime)
    (G : ℤ[X]) (r : ℤ)
    (hroot : (p : ℤ) ∣ G.eval r)
    (hsimple : ¬(p : ℤ) ∣ G.derivative.eval r) :
    ∃ w : ℤ, padicValRat p ((G.eval w : ℤ) : ℚ) = 1 := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨w, hwdiv, hwnot⟩ :=
    exists_lift_prime_dvd_not_sq_dvd hp G r hroot hsimple
  exact ⟨w, padicValRat_int_eq_one_of_dvd_not_sq_dvd hwdiv hwnot⟩

/-- Product of the primes occurring in a finite forbidden set. -/
def forbiddenPrimeProduct (S : Finset ℕ) : ℕ :=
  ∏ p ∈ S.filter Nat.Prime, p

theorem forbiddenPrimeProduct_pos (S : Finset ℕ) :
    0 < forbiddenPrimeProduct S := by
  apply Finset.prod_pos
  intro p hp
  exact (Finset.mem_filter.mp hp).2.pos

theorem prime_dvd_forbiddenPrimeProduct {S : Finset ℕ} {p : ℕ}
    (hpS : p ∈ S) (hp : p.Prime) : p ∣ forbiddenPrimeProduct S := by
  unfold forbiddenPrimeProduct
  exact Finset.dvd_prod_of_mem (fun q => q) (by simp [hpS, hp])

theorem exists_int_eval_ne_zero {G : ℤ[X]} (hG : G ≠ 0) :
    ∃ a : ℤ, G.eval a ≠ 0 := by
  apply G.exists_eval_ne_zero_of_natDegree_lt_card hG
  simp

/-- Schur's theorem in the exact form used in simultaneous specialization:
a nonconstant integer polynomial has a value divisible by a prime outside any
prescribed finite set. -/
theorem exists_prime_not_mem_dvd_eval {G : ℤ[X]}
    (hdeg : 0 < G.natDegree) (S : Finset ℕ) :
    ∃ p : ℕ, p.Prime ∧ p ∉ S ∧ ∃ x : ℤ, (p : ℤ) ∣ G.eval x := by
  have hG : G ≠ 0 := by
    intro h
    rw [h] at hdeg
    simp at hdeg
  obtain ⟨a, hA⟩ := exists_int_eval_ne_zero hG
  let A : ℤ := G.eval a
  let P : ℕ := forbiddenPrimeProduct S
  have hPpos : 0 < P := forbiddenPrimeProduct_pos S
  have hAP : A * (P : ℤ) ≠ 0 := mul_ne_zero hA (by exact_mod_cast hPpos.ne')
  let L : ℤ[X] := C (A * (P : ℤ)) * X + C a
  have hLdeg : L.natDegree = 1 := by
    dsimp [L]
    exact natDegree_linear hAP
  let H : ℤ[X] := G.comp L
  have hHdeg : H.natDegree = G.natDegree := by
    dsimp [H]
    rw [natDegree_comp, hLdeg, Nat.mul_one]
  have hHpos : 0 < H.natDegree := hHdeg ▸ hdeg
  have hHm : H - C A ≠ 0 := by
    intro hz
    have hnat := congrArg natDegree hz
    rw [natDegree_sub_C, natDegree_zero] at hnat
    omega
  have hHp : H + C A ≠ 0 := by
    intro hz
    have hnat := congrArg natDegree hz
    rw [natDegree_add_C, natDegree_zero] at hnat
    omega
  have hprod : (H - C A) * (H + C A) ≠ 0 := mul_ne_zero hHm hHp
  obtain ⟨k, hk⟩ := exists_int_eval_ne_zero hprod
  have hkminus : H.eval k ≠ A := by
    intro heq
    apply hk
    simp [heq]
  have hkplus : H.eval k ≠ -A := by
    intro heq
    apply hk
    simp [heq]
  have hHeval : H.eval k = G.eval (a + A * (P : ℤ) * k) := by
    simp [H, L, add_comm]
  let x : ℤ := a + A * (P : ℤ) * k
  have hAx : A ∣ G.eval x := by
    have hdiff : x - a ∣ G.eval x - G.eval a :=
      Polynomial.sub_dvd_eval_sub x a G
    have hAdiff : A ∣ x - a := by
      refine ⟨(P : ℤ) * k, ?_⟩
      dsimp [x]
      ring
    have hEvalDiff : A ∣ G.eval x - G.eval a := hAdiff.trans hdiff
    have hAself : A ∣ G.eval a := by
      dsimp [A]
      exact dvd_rfl
    simpa only [sub_add_cancel] using
      (dvd_add hEvalDiff hAself : A ∣ (G.eval x - G.eval a) + G.eval a)
  obtain ⟨B, hB⟩ := hAx
  have hH_B : H.eval k = A * B := by
    rw [hHeval]
    exact hB
  have hBne1 : B ≠ 1 := by
    intro h
    subst B
    exact hkminus (by simpa using hH_B)
  have hBneneg1 : B ≠ -1 := by
    intro h
    subst B
    exact hkplus (by simpa using hH_B)
  have hBabs : B.natAbs ≠ 1 := by
    intro h
    rcases Int.natAbs_eq_iff.mp h with h | h
    · exact hBne1 h
    · exact hBneneg1 h
  obtain ⟨p, hpprime, hpBabs⟩ := Nat.exists_prime_and_dvd hBabs
  have hpB : (p : ℤ) ∣ B := Int.natCast_dvd.mpr hpBabs
  have hpEval : (p : ℤ) ∣ G.eval x := by
    rw [hB]
    exact dvd_mul_of_dvd_right hpB A
  refine ⟨p, hpprime, ?_, x, hpEval⟩
  intro hpS
  have hpPnat : p ∣ P := prime_dvd_forbiddenPrimeProduct hpS hpprime
  have hpP : (p : ℤ) ∣ (P : ℤ) := by exact_mod_cast hpPnat
  have hstep : A * (P : ℤ) * k ∣ G.eval x - G.eval a := by
    have := Polynomial.sub_dvd_eval_sub x a G
    simpa [x] using this
  obtain ⟨c, hc⟩ := hstep
  have hBformula : B - 1 = (P : ℤ) * k * c := by
    apply mul_left_cancel₀ hA
    calc
      A * (B - 1) = G.eval x - G.eval a := by rw [hB]; simp [A]; ring
      _ = A * ((P : ℤ) * k * c) := by rw [hc]; ring
  have hpBm1 : (p : ℤ) ∣ B - 1 := by
    rw [hBformula]
    simpa [mul_assoc] using dvd_mul_of_dvd_left hpP (k * c)
  have hpone : (p : ℤ) ∣ 1 := by
    have := dvd_sub hpB hpBm1
    simpa using this
  exact (Nat.prime_iff_prime_int.mp hpprime).not_unit (isUnit_of_dvd_one hpone)

/-- Simultaneously choose distinct Schur primes for finitely many nonconstant
integer polynomials, all outside one prescribed finite exceptional set. -/
theorem exists_injective_primes_dvd_eval
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : ι → ℤ[X]) (hdeg : ∀ i, 0 < (G i).natDegree)
    (bad : Finset ℕ) :
    ∃ p : ι → ℕ, ∃ root : ι → ℤ,
      Function.Injective p ∧
      ∀ i, (p i).Prime ∧ p i ∉ bad ∧ (p i : ℤ) ∣ (G i).eval (root i) := by
  classical
  have aux : ∀ S : Finset ι,
      ∃ p : ι → ℕ, ∃ root : ι → ℤ,
        Set.InjOn p (↑S : Set ι) ∧
        ∀ i ∈ S,
          (p i).Prime ∧ p i ∉ bad ∧ (p i : ℤ) ∣ (G i).eval (root i) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
        exact ⟨fun _ => 0, fun _ => 0, by simp [Set.InjOn], by simp⟩
    | @insert i S hi ih =>
        obtain ⟨p, root, hinj, hspec⟩ := ih
        let forbidden : Finset ℕ := bad ∪ S.image p
        obtain ⟨q, hqprime, hqforbidden, r, hqroot⟩ :=
          exists_prime_not_mem_dvd_eval (hdeg i) forbidden
        let p' : ι → ℕ := Function.update p i q
        let root' : ι → ℤ := Function.update root i r
        refine ⟨p', root', ?_, ?_⟩
        · intro a ha b hb hab
          simp only [Finset.coe_insert, Set.mem_insert_iff] at ha hb
          rcases ha with rfl | ha <;> rcases hb with rfl | hb
          · rfl
          · exfalso
            have hba : b ≠ a := by
              intro h
              subst b
              exact hi hb
            have hqne : q ≠ p b := by
              intro heq
              apply hqforbidden
              rw [Finset.mem_union]
              exact Or.inr (Finset.mem_image.mpr ⟨b, hb, heq.symm⟩)
            exact hqne (by simpa [p', hba] using hab)
          · exfalso
            have habne : a ≠ b := by
              intro h
              subst a
              exact hi ha
            have hqne : q ≠ p a := by
              intro heq
              apply hqforbidden
              rw [Finset.mem_union]
              exact Or.inr (Finset.mem_image.mpr ⟨a, ha, heq.symm⟩)
            exact hqne (by simpa [p', habne] using hab.symm)
          · apply hinj ha hb
            have hai : a ≠ i := by
              intro h
              subst a
              exact hi ha
            have hbi : b ≠ i := by
              intro h
              subst b
              exact hi hb
            simpa [p', hai, hbi] using hab
        · intro j hj
          rw [Finset.mem_insert] at hj
          rcases hj with rfl | hj
          · have hqbad : q ∉ bad := by
              intro h
              exact hqforbidden (Finset.mem_union_left _ h)
            simpa [p', root'] using And.intro hqprime (And.intro hqbad hqroot)
          · have hjne : j ≠ i := by
              intro h
              subst j
              exact hi hj
            simpa [p', root', hjne] using hspec j hj
  obtain ⟨p, root, hinj, hspec⟩ := aux Finset.univ
  refine ⟨p, root, ?_, ?_⟩
  · intro i j hij
    exact hinj (by simp) (by simp) hij
  · intro i
    exact hspec i (by simp)

/-- Finite Chinese remainder theorem in the exact form used by simultaneous
specialization: distinct prime-square congruences have one integral solution. -/
theorem exists_int_congruent_mod_prime_sq
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℕ) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (root : ι → ℤ) :
    ∃ N : ℤ, ∀ i, (p i : ℤ) ^ 2 ∣ N - root i := by
  have hpair : Pairwise (Nat.Coprime on fun i ↦ p i ^ 2) := by
    intro i j hij
    exact ((Nat.coprime_primes (hp i) (hp j)).2
      (fun h ↦ hij (hinj h))).pow 2 2
  let e := ZMod.prodEquivPi (fun i ↦ p i ^ 2) hpair
  let target : ∀ i, ZMod (p i ^ 2) := fun i ↦ (root i : ZMod (p i ^ 2))
  let z : ZMod (∏ i, p i ^ 2) := e.symm target
  let N : ℤ := ZMod.cast z
  refine ⟨N, ?_⟩
  intro i
  have hi : e z i = target i := by simp [z]
  have heq : (N : ZMod (p i ^ 2)) = (root i : ZMod (p i ^ 2)) := by
    have hz : (N : ZMod (∏ i, p i ^ 2)) = z := by
      exact ZMod.intCast_zmod_cast z
    have hmapped := congrArg (fun u ↦ e u i) hz
    have hleft : (N : ZMod (p i ^ 2)) = e z i := by
      simpa using hmapped
    exact hleft.trans (by simpa [target] using hi)
  have hdvd : ((p i ^ 2 : ℕ) : ℤ) ∣ root i - N :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub N (root i) (p i ^ 2)).mp heq
  have hdvd' : ((p i ^ 2 : ℕ) : ℤ) ∣ N - root i := by
    simpa only [neg_sub] using dvd_neg.mpr hdvd
  simpa only [Nat.cast_pow] using hdvd'

/-- Rational points satisfying prescribed numerator and denominator
congruences are dense on the real line.  The denominator is chosen congruent
to one, so reduction of a polynomial value modulo the prescribed modulus is
unaffected by clearing denominators. -/
theorem exists_congruent_fraction_mem_interval
    (m : ℕ) (hm : 0 < m) (w : ℤ) {a b : ℝ} (hab : a < b) :
    ∃ D : ℕ, 0 < D ∧ D % m = 1 % m ∧
      ∃ N : ℤ, N ≡ w [ZMOD (m : ℤ)] ∧
        a < (N : ℝ) / D ∧ (N : ℝ) / D < b := by
  have hgap : 0 < b - a := sub_pos.mpr hab
  obtain ⟨d, hd⟩ := exists_nat_gt (1 / (b - a))
  let D : ℕ := 1 + m * d
  have hD : 0 < D := by simp [D]
  have hDmod : D % m = 1 % m := by
    simp [D, Nat.add_mod]
  have hdgap : (1 : ℝ) < (d : ℝ) * (b - a) := by
    exact (div_lt_iff₀ hgap).mp (by simpa [one_div] using hd)
  have hmreal : (0 : ℝ) < m := by exact_mod_cast hm
  have hwide : (m : ℝ) < (D : ℝ) * (b - a) := by
    dsimp [D]
    push_cast
    nlinarith
  let x : ℝ := ((D : ℝ) * a - (w : ℝ)) / (m : ℝ)
  let n : ℤ := ⌊x⌋ + 1
  let N : ℤ := w + (m : ℤ) * n
  have hnlo : x < (n : ℝ) := by
    dsimp [n]
    simpa using Int.lt_floor_add_one x
  have hnhi : (n : ℝ) ≤ x + 1 := by
    dsimp [n]
    push_cast
    linarith [Int.floor_le x]
  have hNlo : (D : ℝ) * a < (N : ℝ) := by
    dsimp [N, x] at hnlo
    push_cast at hnlo
    have hmne : (m : ℝ) ≠ 0 := ne_of_gt hmreal
    field_simp [hmne] at hnlo
    dsimp [N]
    push_cast
    change (D : ℝ) * a < (w : ℝ) + (m : ℝ) * (n : ℝ)
    nlinarith
  have hNhi : (N : ℝ) < (D : ℝ) * b := by
    have hbound : (N : ℝ) ≤ (D : ℝ) * a + (m : ℝ) := by
      dsimp [N, x] at hnhi
      push_cast at hnhi
      have hmne : (m : ℝ) ≠ 0 := ne_of_gt hmreal
      field_simp [hmne] at hnhi
      dsimp [N]
      push_cast
      change (w : ℝ) + (m : ℝ) * (n : ℝ) ≤
        (D : ℝ) * a + (m : ℝ)
      nlinarith
    nlinarith
  refine ⟨D, hD, hDmod, N, ?_, ?_, ?_⟩
  · exact Int.modEq_add_fac_self
  · exact (lt_div_iff₀ (by exact_mod_cast hD)).mpr (by simpa [mul_comm] using hNlo)
  · exact (div_lt_iff₀ (by exact_mod_cast hD)).mpr
      (by simpa [mul_comm] using hNhi)

/-- Integer polynomial evaluation respects integral congruences. -/
theorem polynomial_eval_modEq (G : ℤ[X]) {m x y : ℤ}
    (hxy : x ≡ y [ZMOD m]) :
    G.eval x ≡ G.eval y [ZMOD m] := by
  induction G using Polynomial.induction_on' with
  | add P Q hP hQ =>
      simpa using hP.add hQ
  | monomial n c =>
      simp only [eval_monomial]
      exact Int.ModEq.rfl.mul (hxy.pow n)

/-- Simultaneous simple-root specialization.  Distinct primes provide
independent odd valuations, and CRT preserves each simple root modulo its
prime square. -/
theorem exists_int_all_padicValRat_eval_eq_one
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : ι → ℤ[X]) (p : ι → ℕ) (root : ι → ℤ)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hroot : ∀ i, (p i : ℤ) ∣ (G i).eval (root i))
    (hsimple : ∀ i, ¬(p i : ℤ) ∣ (G i).derivative.eval (root i)) :
    ∃ N : ℤ, ∀ i,
      padicValRat (p i) (((G i).eval N : ℤ) : ℚ) = 1 := by
  classical
  have hlift : ∀ i, ∃ w : ℤ,
      (p i : ℤ) ∣ (G i).eval w ∧
        ¬((p i : ℤ) ^ 2) ∣ (G i).eval w := by
    intro i
    exact exists_lift_prime_dvd_not_sq_dvd (hp i) (G i) (root i)
      (hroot i) (hsimple i)
  choose w hwdiv hwnot using hlift
  obtain ⟨N, hN⟩ := exists_int_congruent_mod_prime_sq p hp hinj w
  refine ⟨N, ?_⟩
  intro i
  letI : Fact (p i).Prime := ⟨hp i⟩
  have hcong2 : N ≡ w i [ZMOD ((p i : ℤ) ^ 2)] := by
    rw [Int.modEq_iff_dvd]
    simpa only [neg_sub] using dvd_neg.mpr (hN i)
  have heval2 : (G i).eval N ≡ (G i).eval (w i)
      [ZMOD ((p i : ℤ) ^ 2)] :=
    polynomial_eval_modEq (G i) hcong2
  have hnotN : ¬((p i : ℤ) ^ 2) ∣ (G i).eval N := by
    intro hbad
    exact hwnot i (heval2.dvd_iff.mp hbad)
  have hpPow : (p i : ℤ) ∣ (p i : ℤ) ^ 2 := by
    exact dvd_pow_self _ (by omega)
  have hcong1 : N ≡ w i [ZMOD (p i : ℤ)] := hcong2.of_dvd hpPow
  have heval1 : (G i).eval N ≡ (G i).eval (w i) [ZMOD (p i : ℤ)] :=
    polynomial_eval_modEq (G i) hcong1
  have hdivN : (p i : ℤ) ∣ (G i).eval N :=
    heval1.dvd_iff.mpr (hwdiv i)
  exact padicValRat_int_eq_one_of_dvd_not_sq_dvd hdivN hnotN

/-- If two integral polynomials have a common root modulo `p`, then `p`
divides their integral resultant, provided neither leading coefficient vanishes
modulo `p`. -/
theorem prime_dvd_resultant_of_dvd_evals
    {p : ℕ} (hp : p.Prime) (G H : ℤ[X]) (r : ℤ)
    (hGlead : ¬(p : ℤ) ∣ G.leadingCoeff)
    (hHlead : ¬(p : ℤ) ∣ H.leadingCoeff)
    (hGr : (p : ℤ) ∣ G.eval r)
    (hHr : (p : ℤ) ∣ H.eval r) :
    (p : ℤ) ∣ G.resultant H := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  let f : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  let Gp : (ZMod p)[X] := G.map f
  let Hp : (ZMod p)[X] := H.map f
  have hplead : f G.leadingCoeff ≠ 0 := by
    change (G.leadingCoeff : ZMod p) ≠ 0
    exact (not_congr (ZMod.intCast_zmod_eq_zero_iff_dvd _ _)).mpr hGlead
  have hHplead : f H.leadingCoeff ≠ 0 := by
    change (H.leadingCoeff : ZMod p) ≠ 0
    exact (not_congr (ZMod.intCast_zmod_eq_zero_iff_dvd _ _)).mpr hHlead
  have hdegG : Gp.natDegree = G.natDegree := by
    exact natDegree_map_of_leadingCoeff_ne_zero f hplead
  have hdegH : Hp.natDegree = H.natDegree := by
    exact natDegree_map_of_leadingCoeff_ne_zero f hHplead
  have hGp : Gp ≠ 0 := by
    intro hz
    apply hplead
    have hcoeff : Gp.coeff G.natDegree = f G.leadingCoeff := by
      simp only [Gp, coeff_map, coeff_natDegree]
    rw [← hcoeff, hz]
    rfl
  have hGroot : Gp.eval (r : ZMod p) = 0 := by
    have hz : ((G.eval r : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hGr
    simpa [Gp, f, eval_map, eval₂_at_apply] using hz
  have hHroot : Hp.eval (r : ZMod p) = 0 := by
    have hz : ((H.eval r : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hHr
    simpa [Hp, f, eval_map, eval₂_at_apply] using hz
  have hnotcop : ¬IsCoprime Gp Hp := by
    intro hcop
    obtain ⟨A, B, hbez⟩ := hcop
    have heval := congrArg (fun P : (ZMod p)[X] ↦ P.eval (r : ZMod p)) hbez
    simpa [hGroot, hHroot] using heval
  have hres0 : Gp.resultant Hp = 0 := by
    exact (Polynomial.resultant_eq_zero_iff (K := ZMod p)).2
      ⟨Or.inl hGp, hnotcop⟩
  have hmapres : f (G.resultant H) = Gp.resultant Hp := by
    have h := Polynomial.resultant_map_map G H G.natDegree H.natDegree f
    change f (G.resultant H G.natDegree H.natDegree) =
      Gp.resultant Hp Gp.natDegree Hp.natDegree
    rw [hdegG, hdegH]
    exact h.symm
  have hz : ((G.resultant H : ℤ) : ZMod p) = 0 := by
    change f (G.resultant H) = 0
    rw [hmapres, hres0]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hz

/-- Avoiding the derivative resultant makes every modular root simple. -/
theorem not_dvd_derivative_eval_of_not_dvd_resultant
    {p : ℕ} (hp : p.Prime) (G : ℤ[X]) (r : ℤ)
    (hGlead : ¬(p : ℤ) ∣ G.leadingCoeff)
    (hDlead : ¬(p : ℤ) ∣ G.derivative.leadingCoeff)
    (hroot : (p : ℤ) ∣ G.eval r)
    (hres : ¬(p : ℤ) ∣ G.resultant G.derivative) :
    ¬(p : ℤ) ∣ G.derivative.eval r := by
  intro hderiv
  exact hres (prime_dvd_resultant_of_dvd_evals hp G G.derivative r
    hGlead hDlead hroot hderiv)

/-- A prime outside the finite prime-factor set of a nonzero integer does not
divide that integer. -/
theorem not_dvd_int_of_not_mem_primeFactors_natAbs
    {p : ℕ} (hp : p.Prime) {z : ℤ} (hz : z ≠ 0)
    (hnot : p ∉ z.natAbs.primeFactors) : ¬(p : ℤ) ∣ z := by
  intro hd
  apply hnot
  rw [Nat.mem_primeFactors_of_ne_zero (Int.natAbs_ne_zero.mpr hz)]
  exact ⟨hp, by simpa using (Int.natAbs_dvd_natAbs.mpr hd)⟩

/-- All prime divisors that can cause a degree drop, a multiple modular root,
or a collision between two distinct selected factors. -/
noncomputable def exceptionalPrimes
    {ι : Type*} [Fintype ι] [DecidableEq ι] (G : ι → ℤ[X]) : Finset ℕ :=
  Finset.univ.biUnion fun i ↦
    (G i).leadingCoeff.natAbs.primeFactors ∪
    (G i).derivative.leadingCoeff.natAbs.primeFactors ∪
    ((G i).resultant (G i).derivative).natAbs.primeFactors ∪
    (Finset.univ.biUnion fun j ↦
      if i = j then ∅ else ((G i).resultant (G j)).natAbs.primeFactors)

/-- Schur primes can be chosen simultaneously so that every selected factor
has a simple root at its own prime and every other selected factor is a unit
there. -/
theorem exists_injective_good_primes
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : ι → ℤ[X]) (hdeg : ∀ i, 0 < (G i).natDegree)
    (hderlead : ∀ i, (G i).derivative.leadingCoeff ≠ 0)
    (hresderiv : ∀ i, (G i).resultant (G i).derivative ≠ 0)
    (hrespair : ∀ i j, i ≠ j → (G i).resultant (G j) ≠ 0) :
    ∃ p : ι → ℕ, ∃ root : ι → ℤ,
      Function.Injective p ∧
      (∀ i, (p i).Prime) ∧
      (∀ i, (p i : ℤ) ∣ (G i).eval (root i)) ∧
      (∀ i, ¬(p i : ℤ) ∣ (G i).derivative.eval (root i)) ∧
      (∀ i j, i ≠ j → ¬(p i : ℤ) ∣ (G j).eval (root i)) := by
  classical
  obtain ⟨p, root, hinj, hspec⟩ :=
    exists_injective_primes_dvd_eval G hdeg (exceptionalPrimes G)
  have hp : ∀ i, (p i).Prime := fun i ↦ (hspec i).1
  have hpbad : ∀ i, p i ∉ exceptionalPrimes G := fun i ↦ (hspec i).2.1
  have hroot : ∀ i, (p i : ℤ) ∣ (G i).eval (root i) :=
    fun i ↦ (hspec i).2.2
  have hlead : ∀ i, (G i).leadingCoeff ≠ 0 := by
    intro i
    exact leadingCoeff_ne_zero.mpr (by
      intro hz
      have hi := hdeg i
      rw [hz] at hi
      simp at hi)
  have hnotLead : ∀ i, ¬(p i : ℤ) ∣ (G i).leadingCoeff := by
    intro i
    apply not_dvd_int_of_not_mem_primeFactors_natAbs (hp i) (hlead i)
    intro hmem
    apply hpbad i
    simp only [exceptionalPrimes, Finset.mem_biUnion]
    refine ⟨i, Finset.mem_univ _, ?_⟩
    simp [hmem]
  have hnotDerLead : ∀ i, ¬(p i : ℤ) ∣ (G i).derivative.leadingCoeff := by
    intro i
    apply not_dvd_int_of_not_mem_primeFactors_natAbs (hp i) (hderlead i)
    intro hmem
    apply hpbad i
    simp only [exceptionalPrimes, Finset.mem_biUnion]
    refine ⟨i, Finset.mem_univ _, ?_⟩
    simp [hmem]
  have hnotResDeriv : ∀ i,
      ¬(p i : ℤ) ∣ (G i).resultant (G i).derivative := by
    intro i
    apply not_dvd_int_of_not_mem_primeFactors_natAbs (hp i) (hresderiv i)
    intro hmem
    apply hpbad i
    simp only [exceptionalPrimes, Finset.mem_biUnion]
    refine ⟨i, Finset.mem_univ _, ?_⟩
    simp [hmem]
  have hsimple : ∀ i,
      ¬(p i : ℤ) ∣ (G i).derivative.eval (root i) := by
    intro i
    exact not_dvd_derivative_eval_of_not_dvd_resultant
      (hp i) (G i) (root i) (hnotLead i) (hnotDerLead i)
      (hroot i) (hnotResDeriv i)
  have hother : ∀ i j, i ≠ j →
      ¬(p i : ℤ) ∣ (G j).eval (root i) := by
    intro i j hij hbadEval
    have hnotRes : ¬(p i : ℤ) ∣ (G i).resultant (G j) := by
      apply not_dvd_int_of_not_mem_primeFactors_natAbs (hp i) (hrespair i j hij)
      intro hmem
      apply hpbad i
      simp only [exceptionalPrimes, Finset.mem_biUnion]
      refine ⟨i, Finset.mem_univ _, ?_⟩
      simp only [Finset.mem_union, Finset.mem_biUnion]
      exact Or.inr ⟨j, Finset.mem_univ _, by simp [hij, hmem]⟩
    exact hnotRes (prime_dvd_resultant_of_dvd_evals (hp i)
      (G i) (G j) (root i) (hnotLead i)
      (by
        apply not_dvd_int_of_not_mem_primeFactors_natAbs (hp i) (hlead j)
        intro hmem
        apply hpbad i
        simp only [exceptionalPrimes, Finset.mem_biUnion]
        refine ⟨j, Finset.mem_univ _, ?_⟩
        simp [hmem])
      (hroot i) hbadEval)
  exact ⟨p, root, hinj, hp, hroot, hsimple, hother⟩

/-- Final arithmetic output for a finite list of pairwise coprime squarefree
factors: at one integer argument, each factor has valuation one at its own
prime and every other factor has valuation zero there. -/
theorem exists_integer_separating_factor_valuations
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : ι → ℤ[X]) (hdeg : ∀ i, 0 < (G i).natDegree)
    (hderlead : ∀ i, (G i).derivative.leadingCoeff ≠ 0)
    (hresderiv : ∀ i, (G i).resultant (G i).derivative ≠ 0)
    (hrespair : ∀ i j, i ≠ j → (G i).resultant (G j) ≠ 0) :
    ∃ p : ι → ℕ, ∃ N : ℤ,
      Function.Injective p ∧
      (∀ i, (p i).Prime) ∧
      (∀ i, padicValRat (p i) (((G i).eval N : ℤ) : ℚ) = 1) ∧
      (∀ i j, i ≠ j →
        padicValRat (p i) (((G j).eval N : ℤ) : ℚ) = 0) := by
  classical
  obtain ⟨p, root, hinj, hp, hroot, hsimple, hother⟩ :=
    exists_injective_good_primes G hdeg hderlead hresderiv hrespair
  have hlift : ∀ i, ∃ w : ℤ,
      (p i : ℤ) ∣ (G i).eval w ∧
        ¬((p i : ℤ) ^ 2) ∣ (G i).eval w ∧
        w ≡ root i [ZMOD (p i : ℤ)] := by
    intro i
    exact exists_lift_prime_dvd_not_sq_dvd_modEq (hp i)
      (G i) (root i) (hroot i) (hsimple i)
  choose w hwdiv hwnot hwroot using hlift
  obtain ⟨N, hN⟩ := exists_int_congruent_mod_prime_sq p hp hinj w
  refine ⟨p, N, hinj, hp, ?_, ?_⟩
  · intro i
    letI : Fact (p i).Prime := ⟨hp i⟩
    have hcong2 : N ≡ w i [ZMOD ((p i : ℤ) ^ 2)] := by
      rw [Int.modEq_iff_dvd]
      simpa only [neg_sub] using dvd_neg.mpr (hN i)
    have heval2 : (G i).eval N ≡ (G i).eval (w i)
        [ZMOD ((p i : ℤ) ^ 2)] := polynomial_eval_modEq (G i) hcong2
    have hnotN : ¬((p i : ℤ) ^ 2) ∣ (G i).eval N := by
      intro hbad
      exact hwnot i (heval2.dvd_iff.mp hbad)
    have hpPow : (p i : ℤ) ∣ (p i : ℤ) ^ 2 :=
      dvd_pow_self _ (by omega)
    have hcong1 : N ≡ w i [ZMOD (p i : ℤ)] := hcong2.of_dvd hpPow
    have heval1 : (G i).eval N ≡ (G i).eval (w i) [ZMOD (p i : ℤ)] :=
      polynomial_eval_modEq (G i) hcong1
    have hdivN : (p i : ℤ) ∣ (G i).eval N :=
      heval1.dvd_iff.mpr (hwdiv i)
    exact padicValRat_int_eq_one_of_dvd_not_sq_dvd hdivN hnotN
  · intro i j hij
    letI : Fact (p i).Prime := ⟨hp i⟩
    have hcong2 : N ≡ w i [ZMOD ((p i : ℤ) ^ 2)] := by
      rw [Int.modEq_iff_dvd]
      simpa only [neg_sub] using dvd_neg.mpr (hN i)
    have hpPow : (p i : ℤ) ∣ (p i : ℤ) ^ 2 :=
      dvd_pow_self _ (by omega)
    have hcongNroot : N ≡ root i [ZMOD (p i : ℤ)] :=
      (hcong2.of_dvd hpPow).trans (hwroot i)
    have heval : (G j).eval N ≡ (G j).eval (root i) [ZMOD (p i : ℤ)] :=
      polynomial_eval_modEq (G j) hcongNroot
    have hnotN : ¬(p i : ℤ) ∣ (G j).eval N := by
      intro hbad
      exact hother i j hij (heval.dvd_iff.mp hbad)
    rw [padicValRat.of_int]
    exact_mod_cast padicValInt.eq_zero_of_not_dvd hnotN

/-- A rational expression with one factor of odd exponent and a valuation-zero
cofactor cannot be a square. -/
theorem not_isSquare_of_odd_factor
    {p : ℕ} [Fact p.Prime] {u g q : ℚ} {k : ℕ}
    (hu : u ≠ 0) (hg : g ≠ 0)
    (hvu : padicValRat p u = 0) (hvg : padicValRat p g = 1)
    (hq : q = u * g ^ (2 * k + 1)) : ¬IsSquare q := by
  have hpow : g ^ (2 * k + 1) ≠ 0 := pow_ne_zero _ hg
  have hval : padicValRat p q = 2 * (k : ℤ) + 1 := by
    rw [hq, padicValRat.mul hu hpow, padicValRat.pow hg, hvu, hvg]
    push_cast
    omega
  exact not_isSquare_of_padicValRat_odd hval

/-- Division by a valuation-zero nonzero denominator does not change the odd
valuation obstruction. -/
theorem not_isSquare_of_odd_factor_div
    {p : ℕ} [Fact p.Prime] {u g d q : ℚ} {k : ℕ}
    (hu : u ≠ 0) (hg : g ≠ 0) (hd : d ≠ 0)
    (hvu : padicValRat p u = 0) (hvg : padicValRat p g = 1)
    (hvd : padicValRat p d = 0)
    (hq : q = u * g ^ (2 * k + 1) / d) : ¬IsSquare q := by
  have hpow : g ^ (2 * k + 1) ≠ 0 := pow_ne_zero _ hg
  have hnum : u * g ^ (2 * k + 1) ≠ 0 := mul_ne_zero hu hpow
  have hval : padicValRat p q = 2 * (k : ℤ) + 1 := by
    rw [hq, padicValRat.div hnum hd, padicValRat.mul hu hpow,
      padicValRat.pow hg, hvu, hvg, hvd]
    push_cast
    omega
  exact not_isSquare_of_padicValRat_odd hval

end

end Erdos130.Specialization
