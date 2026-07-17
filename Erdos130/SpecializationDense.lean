import Erdos130.Specialization
import Mathlib.RingTheory.Polynomial.ScaleRoots
import Mathlib.Algebra.BigOperators.ModEq

/-!
# Dense simultaneous arithmetic specialization

This file upgrades the integral CRT specialization in `Specialization` to a
rational specialization in an arbitrary real interval.  If `T = N / D`, the
integer `Polynomial.scaleRoots G D |>.eval N` is the homogenized numerator
`D ^ G.natDegree * G(T)`.  Taking `D = 1` modulo every selected prime square
therefore preserves all prescribed simple-root valuations while allowing
`T` to lie in any real interval.
-/

namespace Erdos130.Specialization

noncomputable section

open Polynomial

set_option maxHeartbeats 1000000
set_option maxRecDepth 2000

/-- Homogenized evaluation of an integral univariate polynomial. -/
def homogenizedEval (G : ℤ[X]) (N D : ℤ) : ℤ :=
  (G.scaleRoots D).eval N

/-- Homogenized evaluation respects simultaneous numerator and denominator
congruences.  In particular, a denominator congruent to one disappears. -/
theorem homogenizedEval_modEq (G : ℤ[X]) {m N D w : ℤ}
    (hN : N ≡ w [ZMOD m]) (hD : D ≡ 1 [ZMOD m]) :
    homogenizedEval G N D ≡ G.eval w [ZMOD m] := by
  unfold homogenizedEval
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range,
    Polynomial.natDegree_scaleRoots]
  apply Int.ModEq.sum
  intro i hi
  rw [Polynomial.coeff_scaleRoots]
  simpa using (((Int.ModEq.refl (G.coeff i)).mul
    (hD.pow (G.natDegree - i))).mul (hN.pow i))

/-- The rational value of a polynomial is its homogenized integral numerator
divided by the expected power of the common denominator. -/
theorem eval_rat_eq_homogenizedEval_div (G : ℤ[X]) (N : ℤ) {D : ℕ}
    (hD : 0 < D) :
    (G.map (Int.castRingHom ℚ)).eval ((N : ℚ) / D) =
      (homogenizedEval G N D : ℚ) / (D : ℚ) ^ G.natDegree := by
  have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  by_cases hG : G = 0
  · subst G
    simp [homogenizedEval]
  · have hleadZ : G.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hG
    have hleadQ : (Int.castRingHom ℚ) G.leadingCoeff ≠ 0 := by
      simpa using hleadZ
    have hcastinj : Function.Injective (Int.castRingHom ℚ) := by
      simpa using (Int.cast_injective :
        Function.Injective (fun z : ℤ => (z : ℚ)))
    have hmap := Polynomial.map_scaleRoots G (D : ℤ)
      (Int.castRingHom ℚ) hleadQ
    have hscale := Polynomial.scaleRoots_eval_mul
      (G.map (Int.castRingHom ℚ)) ((N : ℚ) / D) (D : ℚ)
    have hnum :
        (homogenizedEval G N D : ℚ) =
          (D : ℚ) ^ G.natDegree *
            (G.map (Int.castRingHom ℚ)).eval ((N : ℚ) / D) := by
      calc
        (homogenizedEval G N D : ℚ) =
            ((G.scaleRoots (D : ℤ)).map (Int.castRingHom ℚ)).eval (N : ℚ) := by
              simp [homogenizedEval]
        _ = ((G.map (Int.castRingHom ℚ)).scaleRoots (D : ℚ)).eval (N : ℚ) := by
              simpa using congrArg (fun P : ℚ[X] => P.eval (N : ℚ)) hmap
        _ = ((G.map (Int.castRingHom ℚ)).scaleRoots (D : ℚ)).eval
              ((D : ℚ) * ((N : ℚ) / D)) := by
              rw [mul_div_cancel₀ _ hDq]
        _ = (D : ℚ) ^ (G.map (Int.castRingHom ℚ)).natDegree *
              (G.map (Int.castRingHom ℚ)).eval ((N : ℚ) / D) := hscale
        _ = (D : ℚ) ^ G.natDegree *
              (G.map (Int.castRingHom ℚ)).eval ((N : ℚ) / D) := by
              rw [Polynomial.natDegree_map_eq_of_injective
                hcastinj]
    rw [hnum]
    exact (eq_div_iff (pow_ne_zero _ hDq)).2 (by ring)

/-- A positive natural denominator congruent to one modulo a prime has
valuation zero, as does every power of that denominator. -/
theorem padicValRat_natCast_eq_zero_of_modEq_one {p D : ℕ}
    (hp : p.Prime) (hD : D ≡ 1 [MOD p]) :
    padicValRat p (D : ℚ) = 0 := by
  letI : Fact p.Prime := ⟨hp⟩
  have hDz : (D : ℤ) ≡ 1 [ZMOD (p : ℤ)] :=
    (Int.natCast_modEq_iff).2 hD
  have hnot : ¬(p : ℤ) ∣ (D : ℤ) := by
    intro hd
    have hone : (p : ℤ) ∣ 1 := hDz.dvd_iff.mp hd
    exact (Nat.prime_iff_prime_int.mp hp).not_unit (isUnit_of_dvd_one hone)
  change padicValRat p (((D : ℤ) : ℚ)) = 0
  rw [padicValRat.of_int]
  exact_mod_cast padicValInt.eq_zero_of_not_dvd hnot

/-- Dense simultaneous specialization of pairwise separated squarefree
univariate factors.  Each selected factor has valuation exactly one at its
own prime, and all the other selected factors have valuation zero there.

This is the arithmetic core needed after restricting finitely many
multivariate factors to suitable rational affine lines. -/
theorem exists_rat_mem_interval_separating_factor_valuations
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : ι → ℤ[X]) (hdeg : ∀ i, 0 < (G i).natDegree)
    (hderlead : ∀ i, (G i).derivative.leadingCoeff ≠ 0)
    (hresderiv : ∀ i, (G i).resultant (G i).derivative ≠ 0)
    (hrespair : ∀ i j, i ≠ j → (G i).resultant (G j) ≠ 0)
    {a b : ℝ} (hab : a < b) :
    ∃ p : ι → ℕ, ∃ T : ℚ,
      Function.Injective p ∧
      (∀ i, (p i).Prime) ∧
      a < (T : ℝ) ∧ (T : ℝ) < b ∧
      (∀ i, padicValRat (p i)
        ((G i).map (Int.castRingHom ℚ) |>.eval T) = 1) ∧
      (∀ i j, i ≠ j → padicValRat (p i)
        ((G j).map (Int.castRingHom ℚ) |>.eval T) = 0) := by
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
  obtain ⟨W, hW⟩ := exists_int_congruent_mod_prime_sq p hp hinj w
  let M : ℕ := ∏ i, p i ^ 2
  have hM : 0 < M := by
    dsimp [M]
    apply Finset.prod_pos
    intro i hi
    exact pow_pos (hp i).pos 2
  obtain ⟨D, hDpos, hDmod, N, hNmod, hNTlo, hNThi⟩ :=
    exists_congruent_fraction_mem_interval M hM W hab
  let T : ℚ := (N : ℚ) / D
  have hTlo : a < (T : ℝ) := by
    simpa [T] using hNTlo
  have hThi : (T : ℝ) < b := by
    simpa [T] using hNThi
  have hp2dvdM : ∀ i, (p i : ℤ) ^ 2 ∣ (M : ℤ) := by
    intro i
    have hnat : p i ^ 2 ∣ M := by
      dsimp [M]
      exact Finset.dvd_prod_of_mem (fun j => p j ^ 2) (Finset.mem_univ i)
    exact_mod_cast hnat
  have hp2dvdMnat : ∀ i, p i ^ 2 ∣ M := by
    intro i
    dsimp [M]
    exact Finset.dvd_prod_of_mem (fun j => p j ^ 2) (Finset.mem_univ i)
  have hN_to_w : ∀ i, N ≡ w i [ZMOD ((p i : ℤ) ^ 2)] := by
    intro i
    have hNM : N ≡ W [ZMOD (M : ℤ)] := hNmod
    have hNW : N ≡ W [ZMOD ((p i : ℤ) ^ 2)] :=
      hNM.of_dvd (hp2dvdM i)
    have hWw : W ≡ w i [ZMOD ((p i : ℤ) ^ 2)] := by
      rw [Int.modEq_iff_dvd]
      simpa only [neg_sub] using dvd_neg.mpr (hW i)
    exact hNW.trans hWw
  have hD_to_one : ∀ i, (D : ℤ) ≡ 1 [ZMOD ((p i : ℤ) ^ 2)] := by
    intro i
    have hDMnat : D ≡ 1 [MOD M] := hDmod
    have hDM : (D : ℤ) ≡ 1 [ZMOD (M : ℤ)] :=
      (Int.natCast_modEq_iff).2 hDMnat
    exact hDM.of_dvd (hp2dvdM i)
  have hDval : ∀ i, padicValRat (p i) (D : ℚ) = 0 := by
    intro i
    have hDMnat : D ≡ 1 [MOD M] := hDmod
    have hDpi2nat : D ≡ 1 [MOD p i ^ 2] :=
      hDMnat.of_dvd (hp2dvdMnat i)
    have hpidvd : p i ∣ p i ^ 2 := dvd_pow_self _ (by omega)
    exact padicValRat_natCast_eq_zero_of_modEq_one (hp i)
      (hDpi2nat.of_dvd hpidvd)
  have hselected : ∀ i, padicValRat (p i)
      ((G i).map (Int.castRingHom ℚ) |>.eval T) = 1 := by
    intro i
    letI : Fact (p i).Prime := ⟨hp i⟩
    let A : ℤ := homogenizedEval (G i) N D
    have heval2 : A ≡ (G i).eval (w i) [ZMOD ((p i : ℤ) ^ 2)] := by
      exact homogenizedEval_modEq (G i) (hN_to_w i) (hD_to_one i)
    have hnotA : ¬((p i : ℤ) ^ 2) ∣ A := by
      intro hbad
      exact hwnot i (heval2.dvd_iff.mp hbad)
    have hpPow : (p i : ℤ) ∣ (p i : ℤ) ^ 2 :=
      dvd_pow_self _ (by omega)
    have heval1 : A ≡ (G i).eval (w i) [ZMOD (p i : ℤ)] :=
      heval2.of_dvd hpPow
    have hdivA : (p i : ℤ) ∣ A := heval1.dvd_iff.mpr (hwdiv i)
    have hAval : padicValRat (p i) (A : ℚ) = 1 :=
      padicValRat_int_eq_one_of_dvd_not_sq_dvd hdivA hnotA
    have hAne : (A : ℚ) ≠ 0 := by
      intro hAz
      have : padicValRat (p i) (A : ℚ) = 0 := by rw [hAz, padicValRat.zero]
      omega
    have hDpowne : (D : ℚ) ^ (G i).natDegree ≠ 0 :=
      pow_ne_zero _ (by exact_mod_cast hDpos.ne')
    change padicValRat (p i)
      ((G i).map (Int.castRingHom ℚ) |>.eval ((N : ℚ) / D)) = 1
    rw [eval_rat_eq_homogenizedEval_div (G i) N hDpos,
      padicValRat.div hAne hDpowne, hAval,
      padicValRat.pow (by exact_mod_cast hDpos.ne'), hDval i]
    simp
  have hothers : ∀ i j, i ≠ j → padicValRat (p i)
      ((G j).map (Int.castRingHom ℚ) |>.eval T) = 0 := by
    intro i j hij
    letI : Fact (p i).Prime := ⟨hp i⟩
    let A : ℤ := homogenizedEval (G j) N D
    have hpPow : (p i : ℤ) ∣ (p i : ℤ) ^ 2 :=
      dvd_pow_self _ (by omega)
    have hNroot : N ≡ root i [ZMOD (p i : ℤ)] :=
      ((hN_to_w i).of_dvd hpPow).trans (hwroot i)
    have hDone : (D : ℤ) ≡ 1 [ZMOD (p i : ℤ)] :=
      (hD_to_one i).of_dvd hpPow
    have heval : A ≡ (G j).eval (root i) [ZMOD (p i : ℤ)] :=
      homogenizedEval_modEq (G j) hNroot hDone
    have hnotA : ¬(p i : ℤ) ∣ A := by
      intro hbad
      exact hother i j hij (heval.dvd_iff.mp hbad)
    have hAval : padicValRat (p i) (A : ℚ) = 0 := by
      rw [padicValRat.of_int]
      exact_mod_cast padicValInt.eq_zero_of_not_dvd hnotA
    have hAneZ : A ≠ 0 := by
      intro hAz
      apply hnotA
      rw [hAz]
      exact dvd_zero _
    have hAne : (A : ℚ) ≠ 0 := by exact_mod_cast hAneZ
    have hDpowne : (D : ℚ) ^ (G j).natDegree ≠ 0 :=
      pow_ne_zero _ (by exact_mod_cast hDpos.ne')
    change padicValRat (p i)
      ((G j).map (Int.castRingHom ℚ) |>.eval ((N : ℚ) / D)) = 0
    rw [eval_rat_eq_homogenizedEval_div (G j) N hDpos,
      padicValRat.div hAne hDpowne, hAval,
      padicValRat.pow (by exact_mod_cast hDpos.ne'), hDval i]
    simp
  exact ⟨p, T, hinj, hp, hTlo, hThi, hselected, hothers⟩

/-- Exceptional primes for one selected factor and one accompanying obstacle
at each index.  The obstacle will normally be the product of the cofactor and
denominator of the corresponding squared-distance quotient. -/
noncomputable def exceptionalPrimesWithObstacle
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : ι → ℤ[X]) : Finset ℕ :=
  Finset.univ.biUnion fun i ↦
    (G i).leadingCoeff.natAbs.primeFactors ∪
    (G i).derivative.leadingCoeff.natAbs.primeFactors ∪
    ((G i).resultant (G i).derivative).natAbs.primeFactors ∪
    (B i).leadingCoeff.natAbs.primeFactors ∪
    ((G i).resultant (B i)).natAbs.primeFactors

/-- Choose distinct Schur primes at which each selected factor has a simple
root while its associated obstacle remains a unit. -/
theorem exists_injective_good_primes_with_obstacle
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : ι → ℤ[X]) (hdeg : ∀ i, 0 < (G i).natDegree)
    (hderlead : ∀ i, (G i).derivative.leadingCoeff ≠ 0)
    (hresderiv : ∀ i, (G i).resultant (G i).derivative ≠ 0)
    (hBlead : ∀ i, (B i).leadingCoeff ≠ 0)
    (hresB : ∀ i, (G i).resultant (B i) ≠ 0) :
    ∃ p : ι → ℕ, ∃ root : ι → ℤ,
      Function.Injective p ∧
      (∀ i, (p i).Prime) ∧
      (∀ i, (p i : ℤ) ∣ (G i).eval (root i)) ∧
      (∀ i, ¬(p i : ℤ) ∣ (G i).derivative.eval (root i)) ∧
      (∀ i, ¬(p i : ℤ) ∣ (B i).eval (root i)) := by
  classical
  obtain ⟨p, root, hinj, hspec⟩ :=
    exists_injective_primes_dvd_eval G hdeg
      (exceptionalPrimesWithObstacle G B)
  have hp : ∀ i, (p i).Prime := fun i ↦ (hspec i).1
  have hpbad : ∀ i, p i ∉ exceptionalPrimesWithObstacle G B :=
    fun i ↦ (hspec i).2.1
  have hroot : ∀ i, (p i : ℤ) ∣ (G i).eval (root i) :=
    fun i ↦ (hspec i).2.2
  have hGlead : ∀ i, (G i).leadingCoeff ≠ 0 := by
    intro i
    exact Polynomial.leadingCoeff_ne_zero.mpr (by
      intro hz
      have hi := hdeg i
      rw [hz] at hi
      simp at hi)
  have hnotGlead : ∀ i, ¬(p i : ℤ) ∣ (G i).leadingCoeff := by
    intro i
    apply not_dvd_int_of_not_mem_primeFactors_natAbs (hp i) (hGlead i)
    intro hmem
    apply hpbad i
    simp only [exceptionalPrimesWithObstacle, Finset.mem_biUnion]
    refine ⟨i, Finset.mem_univ _, ?_⟩
    simp [hmem]
  have hnotDerLead : ∀ i,
      ¬(p i : ℤ) ∣ (G i).derivative.leadingCoeff := by
    intro i
    apply not_dvd_int_of_not_mem_primeFactors_natAbs (hp i) (hderlead i)
    intro hmem
    apply hpbad i
    simp only [exceptionalPrimesWithObstacle, Finset.mem_biUnion]
    refine ⟨i, Finset.mem_univ _, ?_⟩
    simp [hmem]
  have hnotResDeriv : ∀ i,
      ¬(p i : ℤ) ∣ (G i).resultant (G i).derivative := by
    intro i
    apply not_dvd_int_of_not_mem_primeFactors_natAbs (hp i) (hresderiv i)
    intro hmem
    apply hpbad i
    simp only [exceptionalPrimesWithObstacle, Finset.mem_biUnion]
    refine ⟨i, Finset.mem_univ _, ?_⟩
    simp [hmem]
  have hnotBlead : ∀ i, ¬(p i : ℤ) ∣ (B i).leadingCoeff := by
    intro i
    apply not_dvd_int_of_not_mem_primeFactors_natAbs (hp i) (hBlead i)
    intro hmem
    apply hpbad i
    simp only [exceptionalPrimesWithObstacle, Finset.mem_biUnion]
    refine ⟨i, Finset.mem_univ _, ?_⟩
    simp [hmem]
  have hnotResB : ∀ i, ¬(p i : ℤ) ∣ (G i).resultant (B i) := by
    intro i
    apply not_dvd_int_of_not_mem_primeFactors_natAbs (hp i) (hresB i)
    intro hmem
    apply hpbad i
    simp only [exceptionalPrimesWithObstacle, Finset.mem_biUnion]
    refine ⟨i, Finset.mem_univ _, ?_⟩
    simp [hmem]
  have hsimple : ∀ i,
      ¬(p i : ℤ) ∣ (G i).derivative.eval (root i) := by
    intro i
    exact not_dvd_derivative_eval_of_not_dvd_resultant
      (hp i) (G i) (root i) (hnotGlead i) (hnotDerLead i)
      (hroot i) (hnotResDeriv i)
  have hBunit : ∀ i, ¬(p i : ℤ) ∣ (B i).eval (root i) := by
    intro i hbadEval
    exact hnotResB i (prime_dvd_resultant_of_dvd_evals (hp i)
      (G i) (B i) (root i) (hnotGlead i) (hnotBlead i)
      (hroot i) hbadEval)
  exact ⟨p, root, hinj, hp, hroot, hsimple, hBunit⟩

/-- Dense rational specialization with one selected odd factor and one
valuation-zero obstacle per index. -/
theorem exists_rat_mem_interval_factor_one_obstacle_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : ι → ℤ[X]) (hdeg : ∀ i, 0 < (G i).natDegree)
    (hderlead : ∀ i, (G i).derivative.leadingCoeff ≠ 0)
    (hresderiv : ∀ i, (G i).resultant (G i).derivative ≠ 0)
    (hBlead : ∀ i, (B i).leadingCoeff ≠ 0)
    (hresB : ∀ i, (G i).resultant (B i) ≠ 0)
    {a b : ℝ} (hab : a < b) :
    ∃ p : ι → ℕ, ∃ T : ℚ,
      Function.Injective p ∧
      (∀ i, (p i).Prime) ∧
      a < (T : ℝ) ∧ (T : ℝ) < b ∧
      (∀ i, padicValRat (p i)
        ((G i).map (Int.castRingHom ℚ) |>.eval T) = 1) ∧
      (∀ i, padicValRat (p i)
        ((B i).map (Int.castRingHom ℚ) |>.eval T) = 0) := by
  classical
  obtain ⟨p, root, hinj, hp, hroot, hsimple, hBunit⟩ :=
    exists_injective_good_primes_with_obstacle G B hdeg hderlead
      hresderiv hBlead hresB
  have hlift : ∀ i, ∃ w : ℤ,
      (p i : ℤ) ∣ (G i).eval w ∧
        ¬((p i : ℤ) ^ 2) ∣ (G i).eval w ∧
        w ≡ root i [ZMOD (p i : ℤ)] := by
    intro i
    exact exists_lift_prime_dvd_not_sq_dvd_modEq (hp i)
      (G i) (root i) (hroot i) (hsimple i)
  choose w hwdiv hwnot hwroot using hlift
  obtain ⟨W, hW⟩ := exists_int_congruent_mod_prime_sq p hp hinj w
  let M : ℕ := ∏ i, p i ^ 2
  have hM : 0 < M := by
    dsimp [M]
    apply Finset.prod_pos
    intro i hi
    exact pow_pos (hp i).pos 2
  obtain ⟨D, hDpos, hDmod, N, hNmod, hNTlo, hNThi⟩ :=
    exists_congruent_fraction_mem_interval M hM W hab
  let T : ℚ := (N : ℚ) / D
  have hTlo : a < (T : ℝ) := by simpa [T] using hNTlo
  have hThi : (T : ℝ) < b := by simpa [T] using hNThi
  have hp2dvdM : ∀ i, (p i : ℤ) ^ 2 ∣ (M : ℤ) := by
    intro i
    have hnat : p i ^ 2 ∣ M := by
      dsimp [M]
      exact Finset.dvd_prod_of_mem (fun j => p j ^ 2) (Finset.mem_univ i)
    exact_mod_cast hnat
  have hp2dvdMnat : ∀ i, p i ^ 2 ∣ M := by
    intro i
    dsimp [M]
    exact Finset.dvd_prod_of_mem (fun j => p j ^ 2) (Finset.mem_univ i)
  have hN_to_w : ∀ i, N ≡ w i [ZMOD ((p i : ℤ) ^ 2)] := by
    intro i
    have hNW : N ≡ W [ZMOD ((p i : ℤ) ^ 2)] :=
      (show N ≡ W [ZMOD (M : ℤ)] from hNmod).of_dvd (hp2dvdM i)
    have hWw : W ≡ w i [ZMOD ((p i : ℤ) ^ 2)] := by
      rw [Int.modEq_iff_dvd]
      simpa only [neg_sub] using dvd_neg.mpr (hW i)
    exact hNW.trans hWw
  have hD_to_one : ∀ i, (D : ℤ) ≡ 1 [ZMOD ((p i : ℤ) ^ 2)] := by
    intro i
    have hDMnat : D ≡ 1 [MOD M] := hDmod
    have hDM : (D : ℤ) ≡ 1 [ZMOD (M : ℤ)] :=
      (Int.natCast_modEq_iff).2 hDMnat
    exact hDM.of_dvd (hp2dvdM i)
  have hDval : ∀ i, padicValRat (p i) (D : ℚ) = 0 := by
    intro i
    have hDMnat : D ≡ 1 [MOD M] := hDmod
    have hDpi2nat : D ≡ 1 [MOD p i ^ 2] :=
      hDMnat.of_dvd (hp2dvdMnat i)
    exact padicValRat_natCast_eq_zero_of_modEq_one (hp i)
      (hDpi2nat.of_dvd (dvd_pow_self _ (by omega)))
  have hselected : ∀ i, padicValRat (p i)
      ((G i).map (Int.castRingHom ℚ) |>.eval T) = 1 := by
    intro i
    letI : Fact (p i).Prime := ⟨hp i⟩
    let A : ℤ := homogenizedEval (G i) N D
    have heval2 : A ≡ (G i).eval (w i) [ZMOD ((p i : ℤ) ^ 2)] :=
      homogenizedEval_modEq (G i) (hN_to_w i) (hD_to_one i)
    have hnotA : ¬((p i : ℤ) ^ 2) ∣ A := by
      intro hbad
      exact hwnot i (heval2.dvd_iff.mp hbad)
    have hpPow : (p i : ℤ) ∣ (p i : ℤ) ^ 2 := dvd_pow_self _ (by omega)
    have hdivA : (p i : ℤ) ∣ A :=
      (heval2.of_dvd hpPow).dvd_iff.mpr (hwdiv i)
    have hAval : padicValRat (p i) (A : ℚ) = 1 :=
      padicValRat_int_eq_one_of_dvd_not_sq_dvd hdivA hnotA
    have hAne : (A : ℚ) ≠ 0 := by
      intro hAz
      have hz : padicValRat (p i) (A : ℚ) = 0 := by
        rw [hAz, padicValRat.zero]
      omega
    have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hDpos.ne'
    have hDpow : (D : ℚ) ^ (G i).natDegree ≠ 0 := pow_ne_zero _ hDq
    change padicValRat (p i)
      ((G i).map (Int.castRingHom ℚ) |>.eval ((N : ℚ) / D)) = 1
    rw [eval_rat_eq_homogenizedEval_div (G i) N hDpos,
      padicValRat.div hAne hDpow, hAval, padicValRat.pow hDq, hDval i]
    simp
  have hobstacle : ∀ i, padicValRat (p i)
      ((B i).map (Int.castRingHom ℚ) |>.eval T) = 0 := by
    intro i
    letI : Fact (p i).Prime := ⟨hp i⟩
    let A : ℤ := homogenizedEval (B i) N D
    have hpPow : (p i : ℤ) ∣ (p i : ℤ) ^ 2 := dvd_pow_self _ (by omega)
    have hNroot : N ≡ root i [ZMOD (p i : ℤ)] :=
      ((hN_to_w i).of_dvd hpPow).trans (hwroot i)
    have hDone : (D : ℤ) ≡ 1 [ZMOD (p i : ℤ)] :=
      (hD_to_one i).of_dvd hpPow
    have heval : A ≡ (B i).eval (root i) [ZMOD (p i : ℤ)] :=
      homogenizedEval_modEq (B i) hNroot hDone
    have hnotA : ¬(p i : ℤ) ∣ A := by
      intro hbad
      exact hBunit i (heval.dvd_iff.mp hbad)
    have hAneZ : A ≠ 0 := by
      intro hAz
      apply hnotA
      rw [hAz]
      exact dvd_zero _
    have hAne : (A : ℚ) ≠ 0 := by exact_mod_cast hAneZ
    have hAval : padicValRat (p i) (A : ℚ) = 0 := by
      rw [padicValRat.of_int]
      exact_mod_cast padicValInt.eq_zero_of_not_dvd hnotA
    have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hDpos.ne'
    have hDpow : (D : ℚ) ^ (B i).natDegree ≠ 0 := pow_ne_zero _ hDq
    change padicValRat (p i)
      ((B i).map (Int.castRingHom ℚ) |>.eval ((N : ℚ) / D)) = 0
    rw [eval_rat_eq_homogenizedEval_div (B i) N hDpos,
      padicValRat.div hAne hDpow, hAval, padicValRat.pow hDq, hDval i]
    simp
  exact ⟨p, T, hinj, hp, hTlo, hThi, hselected, hobstacle⟩

end

end Erdos130.Specialization
