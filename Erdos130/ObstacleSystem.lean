import Erdos130.ResidualFactors
import Erdos130.FactorSpecialization

/-!
# Finite obstacle systems for simultaneous specialization

For each selected odd factor, every auxiliary open polynomial is divided by
the full power of that factor.  The remaining cofactors, the target cofactor,
and all rational scaling constants are collected into one integral obstacle.
-/

namespace Erdos130.ObstacleSystem

noncomputable section

open MvPolynomial
open Erdos130.FactorSpecialization
open Erdos130.ResidualFactors
open Erdos130.Specialization

set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

variable {σ ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The full-power-free remainder of the open polynomial `A c` with respect
to the selected factor `g i`. -/
def residual (g : ι → MvPolynomial σ ℚ) (A : κ → MvPolynomial σ ℚ)
    (hg : ∀ i, Irreducible (g i)) (hA : ∀ c, A c ≠ 0)
    (i : ι) (c : κ) : PowerFreeCofactor (g i) (A c) :=
  powerFreeCofactor (hg i) (hA c)

/-- Canonically chosen integral representatives. -/
def selectedRep (g : ι → MvPolynomial σ ℚ) (i : ι) :
    IntegralRepresentative (g i) :=
  (IntegralRepresentative.nonempty (g i)).some

def targetCofactorRep (u : ι → MvPolynomial σ ℚ) (i : ι) :
    IntegralRepresentative (u i) :=
  (IntegralRepresentative.nonempty (u i)).some

def residualRep (g : ι → MvPolynomial σ ℚ)
    (A : κ → MvPolynomial σ ℚ)
    (hg : ∀ i, Irreducible (g i)) (hA : ∀ c, A c ≠ 0)
    (i : ι) (c : κ) :
    IntegralRepresentative (residual g A hg hA i c).cofactor :=
  (IntegralRepresentative.nonempty
    (residual g A hg hA i c).cofactor).some

/-- One integral obstacle at target `i`.  It contains the integral target
cofactor, every residual open cofactor, and guards for all rational scaling
constants (including the selected factor's scale). -/
def obstacle (g u : ι → MvPolynomial σ ℚ)
    (A : κ → MvPolynomial σ ℚ)
    (hg : ∀ i, Irreducible (g i)) (hA : ∀ c, A c ≠ 0)
    (i : ι) : MvPolynomial σ ℤ :=
  MvPolynomial.C (scaleGuard (selectedRep g i).scale) *
    MvPolynomial.C (scaleGuard (targetCofactorRep u i).scale) *
    (targetCofactorRep u i).poly *
    ∏ c : κ,
      (MvPolynomial.C (scaleGuard (residualRep g A hg hA i c).scale) *
        (residualRep g A hg hA i c).poly)

theorem selected_map_irreducible
    (g : ι → MvPolynomial σ ℚ) (hg : ∀ i, Irreducible (g i)) (i : ι) :
    Irreducible ((selectedRep g i).poly.map (Int.castRingHom ℚ)) :=
  integralRepresentative_map_irreducible (hg i) (selectedRep g i)

private theorem not_dvd_C_of_irreducible_of_ne
    {G : MvPolynomial σ ℚ} (hG : Irreducible G) {z : ℤ} (hz : z ≠ 0) :
    ¬ G ∣ MvPolynomial.C ((z : ℤ) : ℚ) := by
  have hu : IsUnit (MvPolynomial.C ((z : ℤ) : ℚ) : MvPolynomial σ ℚ) := by
    rw [MvPolynomial.isUnit_iff_eq_C_of_isReduced]
    refine ⟨(z : ℚ), isUnit_iff_ne_zero.mpr ?_, rfl⟩
    exact_mod_cast hz
  obtain ⟨v, hv⟩ := hu
  simpa [hv] using hG.not_dvd_unit v

/-- The selected integral factor does not divide the mapped obstacle.  This
is the exact coprimality statement needed by the one-variable slice. -/
theorem selected_map_not_dvd_obstacle_map
    (g u : ι → MvPolynomial σ ℚ) (A : κ → MvPolynomial σ ℚ)
    (hg : ∀ i, Irreducible (g i)) (hgu : ∀ i, ¬ g i ∣ u i)
    (hA : ∀ c, A c ≠ 0) (i : ι) :
    ¬ (selectedRep g i).poly.map (Int.castRingHom ℚ) ∣
      (obstacle g u A hg hA i).map (Int.castRingHom ℚ) := by
  let G := (selectedRep g i).poly.map (Int.castRingHom ℚ)
  have hGirr : Irreducible G := selected_map_irreducible g hg i
  have hGprime : Prime G := hGirr.prime
  have hselguard :
      ¬G ∣ MvPolynomial.C
        (((scaleGuard (selectedRep g i).scale : ℤ) : ℚ)) :=
    not_dvd_C_of_irreducible_of_ne hGirr
      (scaleGuard_ne_zero (selectedRep g i).scale_ne)
  have hutguard :
      ¬G ∣ MvPolynomial.C
        (((scaleGuard (targetCofactorRep u i).scale : ℤ) : ℚ)) :=
    not_dvd_C_of_irreducible_of_ne hGirr
      (scaleGuard_ne_zero (targetCofactorRep u i).scale_ne)
  have hut : ¬G ∣ (targetCofactorRep u i).poly.map (Int.castRingHom ℚ) :=
    not_dvd_integralRepresentative_map (hgu i)
      (selectedRep g i) (targetCofactorRep u i)
  have hopen : ∀ c : κ,
      ¬G ∣ MvPolynomial.C
          (((scaleGuard (residualRep g A hg hA i c).scale : ℤ) : ℚ)) *
        (residualRep g A hg hA i c).poly.map (Int.castRingHom ℚ) := by
    intro c
    apply hGprime.not_dvd_mul
    · exact not_dvd_C_of_irreducible_of_ne hGirr
        (scaleGuard_ne_zero (residualRep g A hg hA i c).scale_ne)
    · exact not_dvd_integralRepresentative_map
        (residual g A hg hA i c).not_dvd
        (selectedRep g i) (residualRep g A hg hA i c)
  unfold obstacle
  simp only [map_mul, MvPolynomial.map_C, map_prod]
  have hprod : ¬G ∣ ∏ c : κ,
      MvPolynomial.C
          (((scaleGuard (residualRep g A hg hA i c).scale : ℤ) : ℚ)) *
        (residualRep g A hg hA i c).poly.map (Int.castRingHom ℚ) :=
    hGprime.not_dvd_finset_prod fun c _hc => hopen c
  have hall := hGprime.not_dvd_mul hselguard
    (hGprime.not_dvd_mul hutguard (hGprime.not_dvd_mul hut hprod))
  simpa [G, mul_assoc] using hall

/-- Everything that can be read off from one modular obstacle being a unit. -/
structure ModularFacts
    (g u : ι → MvPolynomial σ ℚ) (A : κ → MvPolynomial σ ℚ)
    (hg : ∀ i, Irreducible (g i)) (hA : ∀ c, A c ≠ 0)
    (i : ι) (p : ℕ) (w : σ → ℤ) : Prop where
  selected_scale : ¬(p : ℤ) ∣ scaleGuard (selectedRep g i).scale
  target_scale : ¬(p : ℤ) ∣ scaleGuard (targetCofactorRep u i).scale
  target_poly : ¬(p : ℤ) ∣
    MvPolynomial.eval w (targetCofactorRep u i).poly
  residual_scale : ∀ c, ¬(p : ℤ) ∣
    scaleGuard (residualRep g A hg hA i c).scale
  residual_poly : ∀ c, ¬(p : ℤ) ∣
    MvPolynomial.eval w (residualRep g A hg hA i c).poly

/-- Prime nondivisibility of the combined obstacle implies nondivisibility of
every constituent polynomial and every scale guard. -/
theorem modularFacts_of_not_dvd_obstacle
    (g u : ι → MvPolynomial σ ℚ) (A : κ → MvPolynomial σ ℚ)
    (hg : ∀ i, Irreducible (g i)) (hA : ∀ c, A c ≠ 0)
    (i : ι) {p : ℕ} (hp : p.Prime) (w : σ → ℤ)
    (hobs : ¬(p : ℤ) ∣ MvPolynomial.eval w (obstacle g u A hg hA i)) :
    ModularFacts g u A hg hA i p w := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hsplit :
      (((¬(p : ℤ) ∣ scaleGuard (selectedRep g i).scale) ∧
        (¬(p : ℤ) ∣ scaleGuard (targetCofactorRep u i).scale)) ∧
        (¬(p : ℤ) ∣ MvPolynomial.eval w (targetCofactorRep u i).poly)) ∧
      ∀ c : κ,
        ¬(c ∈ (Finset.univ : Finset κ) ∧
          ((p : ℤ) ∣ scaleGuard (residualRep g A hg hA i c).scale ∨
          (p : ℤ) ∣
            MvPolynomial.eval w (residualRep g A hg hA i c).poly)) := by
    simpa only [obstacle, MvPolynomial.eval_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_prod, hpZ.dvd_mul, hpZ.dvd_finset_prod_iff,
      not_or, not_exists, and_imp] using hobs
  have hres : ∀ c : κ,
      (¬(p : ℤ) ∣ scaleGuard (residualRep g A hg hA i c).scale) ∧
      ¬(p : ℤ) ∣ MvPolynomial.eval w
        (residualRep g A hg hA i c).poly := by
    intro c
    have hc := hsplit.2 c
    simpa only [Finset.mem_univ, true_and, not_or] using hc
  exact
    { selected_scale := hsplit.1.1.1
      target_scale := hsplit.1.1.2
      target_poly := hsplit.1.2
      residual_scale := fun c => (hres c).1
      residual_poly := fun c => (hres c).2 }

namespace ModularFacts

theorem selected_scale_val_zero
    {g u : ι → MvPolynomial σ ℚ} {A : κ → MvPolynomial σ ℚ}
    {hg : ∀ i, Irreducible (g i)} {hA : ∀ c, A c ≠ 0}
    {i : ι} {p : ℕ} {w : σ → ℤ}
    (H : ModularFacts g u A hg hA i p w) :
    padicValRat p (selectedRep g i).scale = 0 :=
  padicValRat_eq_zero_of_not_dvd_scaleGuard H.selected_scale

theorem target_scale_val_zero
    {g u : ι → MvPolynomial σ ℚ} {A : κ → MvPolynomial σ ℚ}
    {hg : ∀ i, Irreducible (g i)} {hA : ∀ c, A c ≠ 0}
    {i : ι} {p : ℕ} {w : σ → ℤ}
    (H : ModularFacts g u A hg hA i p w) :
    padicValRat p (targetCofactorRep u i).scale = 0 :=
  padicValRat_eq_zero_of_not_dvd_scaleGuard H.target_scale

theorem residual_scale_val_zero
    {g u : ι → MvPolynomial σ ℚ} {A : κ → MvPolynomial σ ℚ}
    {hg : ∀ i, Irreducible (g i)} {hA : ∀ c, A c ≠ 0}
    {i : ι} {p : ℕ} {w : σ → ℤ}
    (H : ModularFacts g u A hg hA i p w) (c : κ) :
    padicValRat p (residualRep g A hg hA i c).scale = 0 :=
  padicValRat_eq_zero_of_not_dvd_scaleGuard (H.residual_scale c)

end ModularFacts

/-- Finite orchestration theorem.  Once the slice/Schur layer supplies
distinct private primes and modular vectors for the selected factors and the
single combined obstacles, multivariate CRT produces one rational point in
the box where every target is a nonsquare and every original open polynomial
is nonzero. -/
theorem exists_box_point_nonsquare_and_open_of_private_primes
    [Fintype σ] [DecidableEq ι] [Nonempty ι]
    (P g u : ι → MvPolynomial σ ℚ) (k : ι → ℕ)
    (hg : ∀ i, Irreducible (g i)) (hgu : ∀ i, ¬g i ∣ u i)
    (hfactor : ∀ i, P i = u i * g i ^ (2 * k i + 1))
    (A : κ → MvPolynomial σ ℚ) (hA : ∀ c, A c ≠ 0)
    (p : ι → ℕ) (w : ι → σ → ℤ)
    (hinj : Function.Injective p) (hp : ∀ i, (p i).Prime)
    (hdiv : ∀ i, (p i : ℤ) ∣
      MvPolynomial.eval (w i) (selectedRep g i).poly)
    (hnot : ∀ i, ¬((p i : ℤ) ^ 2) ∣
      MvPolynomial.eval (w i) (selectedRep g i).poly)
    (hobs : ∀ i, ¬(p i : ℤ) ∣
      MvPolynomial.eval (w i) (obstacle g u A hg hA i))
    (a b : σ → ℝ) (hab : ∀ j, a j < b j) :
    ∃ x : σ → ℚ,
      (∀ j, a j < (x j : ℝ) ∧ (x j : ℝ) < b j) ∧
      (∀ i, ¬IsSquare (MvPolynomial.eval x (P i))) ∧
      ∀ c, MvPolynomial.eval x (A c) ≠ 0 := by
  classical
  let B : ι → Option κ → MvPolynomial σ ℤ := fun i c =>
    match c with
    | none => (targetCofactorRep u i).poly
    | some c => (residualRep g A hg hA i c).poly
  have hfacts : ∀ i,
      ModularFacts g u A hg hA i (p i) (w i) := fun i =>
    modularFacts_of_not_dvd_obstacle g u A hg hA i (hp i) (w i) (hobs i)
  have hBunit : ∀ i c,
      ¬(p i : ℤ) ∣ MvPolynomial.eval (w i) (B i c) := by
    intro i c
    cases c with
    | none => exact (hfacts i).target_poly
    | some c => exact (hfacts i).residual_poly c
  obtain ⟨x, hbox, hGval, hBval, hBne⟩ :=
    exists_rat_point_in_box_factor_one_obstacles_zero_ne
      (fun i => (selectedRep g i).poly) B p w hinj hp hdiv hnot
      hBunit a b hab
  refine ⟨x, hbox, ?_, ?_⟩
  · intro i
    letI : Fact (p i).Prime := ⟨hp i⟩
    have hgZne : (selectedRep g i).poly.eval₂
        (Int.castRingHom ℚ) x ≠ 0 := by
      intro hz
      have hv := hGval i
      rw [hz, padicValRat.zero] at hv
      omega
    have huZne : (targetCofactorRep u i).poly.eval₂
        (Int.castRingHom ℚ) x ≠ 0 := by
      simpa [B] using hBne i none
    have hgval : padicValRat (p i) (MvPolynomial.eval x (g i)) = 1 := by
      rw [(selectedRep g i).eval_eq,
        padicValRat.mul (selectedRep g i).scale_ne hgZne,
        (hfacts i).selected_scale_val_zero, hGval i]
      simp
    have huval : padicValRat (p i) (MvPolynomial.eval x (u i)) = 0 := by
      rw [(targetCofactorRep u i).eval_eq,
        padicValRat.mul (targetCofactorRep u i).scale_ne huZne,
        (hfacts i).target_scale_val_zero]
      simpa [B] using hBval i none
    have hgne : MvPolynomial.eval x (g i) ≠ 0 :=
      (selectedRep g i).eval_ne_zero x hgZne
    have hune : MvPolynomial.eval x (u i) ≠ 0 :=
      (targetCofactorRep u i).eval_ne_zero x huZne
    have heval : MvPolynomial.eval x (P i) =
        MvPolynomial.eval x (u i) *
          MvPolynomial.eval x (g i) ^ (2 * k i + 1) := by
      simpa using congrArg (MvPolynomial.eval x) (hfactor i)
    exact not_isSquare_of_odd_factor hune hgne huval hgval heval
  · intro c
    let i : ι := Classical.choice (inferInstance : Nonempty ι)
    have hgZne : (selectedRep g i).poly.eval₂
        (Int.castRingHom ℚ) x ≠ 0 := by
      intro hz
      have hv := hGval i
      rw [hz, padicValRat.zero] at hv
      omega
    have hvZne : (residualRep g A hg hA i c).poly.eval₂
        (Int.castRingHom ℚ) x ≠ 0 := by
      simpa [B] using hBne i (some c)
    have hgne : MvPolynomial.eval x (g i) ≠ 0 :=
      (selectedRep g i).eval_ne_zero x hgZne
    have hvne : MvPolynomial.eval x
        (residual g A hg hA i c).cofactor ≠ 0 :=
      (residualRep g A hg hA i c).eval_ne_zero x hvZne
    have heval := congrArg (MvPolynomial.eval x)
      (residual g A hg hA i c).eq_pow_mul
    rw [heval]
    simpa using mul_ne_zero (pow_ne_zero _ hgne) hvne

end

end Erdos130.ObstacleSystem
