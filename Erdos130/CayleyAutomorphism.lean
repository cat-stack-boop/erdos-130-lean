import Erdos130.NonedgeNonsquare
import Mathlib.FieldTheory.RatFunc.IntermediateField

/-!
# The Cayley change of variable as a function-field automorphism

The identities in `NonedgeNonsquare` show that the original and Cayley
formulae agree after substitution.  Here we package the substitution as an
actual automorphism of `K(t)`.  Consequently it preserves square classes; no
claim about rational special values of the two parameters is involved.
-/

namespace Erdos130.CayleyAutomorphism

open scoped Polynomial RatFunc
open Polynomial

noncomputable section

open Erdos130.NonedgeNonsquare

variable {K : Type*} [Field K] [CharZero K]

theorem map_symbolicA
    {F E : Type*} [Field F] [Field E]
    (f : F →+* E) (t : F) :
    f (symbolicA t) = symbolicA (f t) := by
  simp only [symbolicA, map_div₀, map_mul, map_ofNat, map_sub, map_one,
    map_pow]

theorem map_symbolicQ
    {F E : Type*} [Field F] [Field E]
    (f : F →+* E) (ii t : F) :
    f (symbolicQ ii t) = symbolicQ (f ii) (f t) := by
  simp only [symbolicQ, map_inv₀, map_add, map_one, map_mul,
    map_symbolicA]

def forwardValue (ii : K) : RatFunc K :=
  cayleyVOfT (RatFunc.C ii) RatFunc.X

def backwardValue (ii : K) : RatFunc K :=
  cayleyTOfV (RatFunc.C ii) RatFunc.X

theorem ii_ne_zero {ii : K} (hii : ii ^ 2 = -1) : ii ≠ 0 := by
  intro h
  rw [h] at hii
  norm_num at hii

theorem ratFunc_X_ne_C (c : K) : (RatFunc.X : RatFunc K) ≠ RatFunc.C c := by
  intro h
  have hp : (Polynomial.X : K[X]) = Polynomial.C c :=
    RatFunc.algebraMap_injective K (by simpa using h)
  have hc := congrArg (fun p : K[X] ↦ p.coeff 1) hp
  simpa using hc

theorem one_add_ii_mul_X_ne_zero {ii : K} (hii : ii ^ 2 = -1) :
    (1 : RatFunc K) + RatFunc.C ii * RatFunc.X ≠ 0 := by
  have hii0 := ii_ne_zero hii
  have hp : (1 + Polynomial.C ii * Polynomial.X : K[X]) ≠ 0 := by
    intro h
    have hc := congrArg (fun p : K[X] ↦ p.coeff 1) h
    simp [Polynomial.coeff_one, hii0] at hc
  simpa only [map_add, map_one, map_mul, RatFunc.algebraMap_C,
    RatFunc.algebraMap_X] using RatFunc.algebraMap_ne_zero hp

theorem X_add_one_ne_zero : (RatFunc.X : RatFunc K) + 1 ≠ 0 := by
  have hp : (Polynomial.X + 1 : K[X]) ≠ 0 := by
    intro h
    have hc := congrArg (fun p : K[X] ↦ p.coeff 1) h
    simp [Polynomial.coeff_one] at hc
  simpa only [map_add, map_one, RatFunc.algebraMap_X] using
    RatFunc.algebraMap_ne_zero hp

theorem one_add_X_sq_ne_zero :
    (1 : RatFunc K) + RatFunc.X ^ 2 ≠ 0 := by
  have hp : (1 + Polynomial.X ^ 2 : K[X]) ≠ 0 := by
    intro h
    have hc := congrArg (fun p : K[X] ↦ p.coeff 2) h
    simp [Polynomial.coeff_one, Polynomial.coeff_X_pow] at hc
  simpa only [map_add, map_one, map_pow, RatFunc.algebraMap_X] using
    RatFunc.algebraMap_ne_zero hp

theorem forwardValue_not_constant {ii : K} (hii : ii ^ 2 = -1) :
    ¬ ∃ c : K, forwardValue ii = RatFunc.C c := by
  rintro ⟨c, hc⟩
  have hden := one_add_ii_mul_X_ne_zero hii
  have hinv := cayleyTOfV_cayleyVOfT
    (ii := RatFunc.C ii) (t := RatFunc.X)
    (by simpa using congrArg RatFunc.C hii) hden
  have hc' :
      cayleyVOfT (RatFunc.C ii) RatFunc.X = RatFunc.C c := by
    simpa [forwardValue] using hc
  rw [hc'] at hinv
  have hconst :
      cayleyTOfV (RatFunc.C ii) (RatFunc.C c) =
        RatFunc.C (cayleyTOfV ii c) := by
    simp [cayleyTOfV]
  rw [hconst] at hinv
  exact ratFunc_X_ne_C (cayleyTOfV ii c) hinv.symm

theorem backwardValue_not_constant {ii : K} (hii : ii ^ 2 = -1) :
    ¬ ∃ c : K, backwardValue ii = RatFunc.C c := by
  rintro ⟨c, hc⟩
  have hinv := cayleyVOfT_cayleyTOfV
    (ii := RatFunc.C ii) (v := RatFunc.X)
    (by simpa using congrArg RatFunc.C hii) X_add_one_ne_zero
  have hc' :
      cayleyTOfV (RatFunc.C ii) RatFunc.X = RatFunc.C c := by
    simpa [backwardValue] using hc
  rw [hc'] at hinv
  have hconst :
      cayleyVOfT (RatFunc.C ii) (RatFunc.C c) =
        RatFunc.C (cayleyVOfT ii c) := by
    simp [cayleyVOfT]
  rw [hconst] at hinv
  exact ratFunc_X_ne_C (cayleyVOfT ii c) hinv.symm

def forwardPolyHom (ii : K) : K[X] →ₐ[K] RatFunc K :=
  Polynomial.aeval (forwardValue ii)

def backwardPolyHom (ii : K) : K[X] →ₐ[K] RatFunc K :=
  Polynomial.aeval (backwardValue ii)

theorem forwardPolyHom_injective {ii : K} (hii : ii ^ 2 = -1) :
    Function.Injective (forwardPolyHom ii) := by
  exact transcendental_iff_injective.mp
    ((forwardValue ii).transcendental_of_ne_C
      (forwardValue_not_constant hii))

theorem backwardPolyHom_injective {ii : K} (hii : ii ^ 2 = -1) :
    Function.Injective (backwardPolyHom ii) := by
  exact transcendental_iff_injective.mp
    ((backwardValue ii).transcendental_of_ne_C
      (backwardValue_not_constant hii))

def forwardEnd (ii : K) (hii : ii ^ 2 = -1) :
    RatFunc K →ₐ[K] RatFunc K :=
  RatFunc.liftAlgHom (forwardPolyHom ii)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (forwardPolyHom_injective hii))

def backwardEnd (ii : K) (hii : ii ^ 2 = -1) :
    RatFunc K →ₐ[K] RatFunc K :=
  RatFunc.liftAlgHom (backwardPolyHom ii)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (backwardPolyHom_injective hii))

@[simp]
theorem forwardEnd_X (ii : K) (hii : ii ^ 2 = -1) :
    forwardEnd ii hii RatFunc.X = forwardValue ii := by
  change forwardEnd ii hii
      (algebraMap K[X] (RatFunc K) Polynomial.X) = forwardValue ii
  unfold forwardEnd
  rw [show algebraMap K[X] (RatFunc K) Polynomial.X =
      algebraMap K[X] (RatFunc K) Polynomial.X /
        algebraMap K[X] (RatFunc K) 1 by simp]
  rw [RatFunc.liftAlgHom_apply_div]
  simp [forwardEnd, forwardPolyHom]

@[simp]
theorem backwardEnd_X (ii : K) (hii : ii ^ 2 = -1) :
    backwardEnd ii hii RatFunc.X = backwardValue ii := by
  change backwardEnd ii hii
      (algebraMap K[X] (RatFunc K) Polynomial.X) = backwardValue ii
  unfold backwardEnd
  rw [show algebraMap K[X] (RatFunc K) Polynomial.X =
      algebraMap K[X] (RatFunc K) Polynomial.X /
        algebraMap K[X] (RatFunc K) 1 by simp]
  rw [RatFunc.liftAlgHom_apply_div]
  simp [backwardEnd, backwardPolyHom]

theorem backwardEnd_forwardValue (ii : K) (hii : ii ^ 2 = -1) :
    backwardEnd ii hii (forwardValue ii) = RatFunc.X := by
  have hmap :
      backwardEnd ii hii (forwardValue ii) =
        cayleyVOfT (RatFunc.C ii) (backwardValue ii) := by
    have hC : backwardEnd ii hii (RatFunc.C ii) = RatFunc.C ii :=
      (backwardEnd ii hii).commutes ii
    simp [forwardValue, backwardValue, cayleyVOfT, hC]
  rw [hmap]
  exact cayleyVOfT_cayleyTOfV
    (ii := RatFunc.C ii) (v := RatFunc.X)
    (by simpa using congrArg RatFunc.C hii) X_add_one_ne_zero

theorem forwardEnd_backwardValue (ii : K) (hii : ii ^ 2 = -1) :
    forwardEnd ii hii (backwardValue ii) = RatFunc.X := by
  have hmap :
      forwardEnd ii hii (backwardValue ii) =
        cayleyTOfV (RatFunc.C ii) (forwardValue ii) := by
    have hC : forwardEnd ii hii (RatFunc.C ii) = RatFunc.C ii :=
      (forwardEnd ii hii).commutes ii
    simp [forwardValue, backwardValue, cayleyTOfV, hC]
  rw [hmap]
  exact cayleyTOfV_cayleyVOfT
    (ii := RatFunc.C ii) (t := RatFunc.X)
    (by simpa using congrArg RatFunc.C hii)
    (one_add_ii_mul_X_ne_zero hii)

theorem backwardEnd_comp_forwardEnd (ii : K) (hii : ii ^ 2 = -1) :
    (backwardEnd ii hii).comp (forwardEnd ii hii) =
      AlgHom.id K (RatFunc K) := by
  apply AlgHom.coe_ringHom_injective
  apply IsFractionRing.ringHom_ext
    (A := K[X]) (K := RatFunc K) (L := RatFunc K)
  intro p
  rw [← RatFunc.aeval_X_left_eq_algebraMap p]
  simp only [AlgHom.coe_toRingHom, AlgHom.coe_comp, Function.comp_apply,
    AlgHom.id_apply]
  calc
    backwardEnd ii hii (forwardEnd ii hii (Polynomial.aeval RatFunc.X p)) =
        backwardEnd ii hii
          (Polynomial.aeval (forwardEnd ii hii RatFunc.X) p) := by
            exact congrArg (backwardEnd ii hii)
              (Polynomial.aeval_algHom_apply
                (forwardEnd ii hii) RatFunc.X p).symm
    _ = Polynomial.aeval
          (backwardEnd ii hii (forwardEnd ii hii RatFunc.X)) p := by
            exact (Polynomial.aeval_algHom_apply
              (backwardEnd ii hii) (forwardEnd ii hii RatFunc.X) p).symm
    _ = Polynomial.aeval RatFunc.X p := by
      rw [forwardEnd_X, backwardEnd_forwardValue]

theorem forwardEnd_comp_backwardEnd (ii : K) (hii : ii ^ 2 = -1) :
    (forwardEnd ii hii).comp (backwardEnd ii hii) =
      AlgHom.id K (RatFunc K) := by
  apply AlgHom.coe_ringHom_injective
  apply IsFractionRing.ringHom_ext
    (A := K[X]) (K := RatFunc K) (L := RatFunc K)
  intro p
  rw [← RatFunc.aeval_X_left_eq_algebraMap p]
  simp only [AlgHom.coe_toRingHom, AlgHom.coe_comp, Function.comp_apply,
    AlgHom.id_apply]
  calc
    forwardEnd ii hii (backwardEnd ii hii (Polynomial.aeval RatFunc.X p)) =
        forwardEnd ii hii
          (Polynomial.aeval (backwardEnd ii hii RatFunc.X) p) := by
            exact congrArg (forwardEnd ii hii)
              (Polynomial.aeval_algHom_apply
                (backwardEnd ii hii) RatFunc.X p).symm
    _ = Polynomial.aeval
          (forwardEnd ii hii (backwardEnd ii hii RatFunc.X)) p := by
            exact (Polynomial.aeval_algHom_apply
              (forwardEnd ii hii) (backwardEnd ii hii RatFunc.X) p).symm
    _ = Polynomial.aeval RatFunc.X p := by
      rw [backwardEnd_X, forwardEnd_backwardValue]

/-- The Cayley substitution `t ↦ (1-it)/(1+it)` as an automorphism of
`K(t)`. -/
def cayleyAlgEquiv (ii : K) (hii : ii ^ 2 = -1) :
    RatFunc K ≃ₐ[K] RatFunc K where
  toFun := forwardEnd ii hii
  invFun := backwardEnd ii hii
  left_inv z := by
    have h := AlgHom.congr_fun (backwardEnd_comp_forwardEnd ii hii) z
    simpa using h
  right_inv z := by
    have h := AlgHom.congr_fun (forwardEnd_comp_backwardEnd ii hii) z
    simpa using h
  map_add' := map_add (forwardEnd ii hii)
  map_mul' := map_mul (forwardEnd ii hii)
  commutes' := (forwardEnd ii hii).commutes

@[simp]
theorem cayleyAlgEquiv_apply_X (ii : K) (hii : ii ^ 2 = -1) :
    cayleyAlgEquiv ii hii RatFunc.X = forwardValue ii :=
  forwardEnd_X ii hii

/-- Square classes are invariant under the Cayley function-field
automorphism. -/
theorem isSquare_cayleyAlgEquiv_iff (ii : K) (hii : ii ^ 2 = -1)
    (z : RatFunc K) :
    IsSquare (cayleyAlgEquiv ii hii z) ↔ IsSquare z := by
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨(cayleyAlgEquiv ii hii).symm w, ?_⟩
    apply (cayleyAlgEquiv ii hii).injective
    simp only [map_mul, AlgEquiv.apply_symm_apply]
    exact hw
  · rintro ⟨w, rfl⟩
    exact ⟨cayleyAlgEquiv ii hii w, by simp⟩

section Coefficientwise

variable {R L : Type*} [Field R] [Field L] [Algebra R L]

/-- An automorphism of the coefficient field extends coefficientwise to its
rational-function field, fixing the new indeterminate. -/
def mapCoefficients (e : L ≃ₐ[R] L) : RatFunc L ≃ₐ[R] RatFunc L :=
  IsFractionRing.algEquivOfAlgEquiv (Polynomial.mapAlgEquiv e)

@[simp]
theorem mapCoefficients_algebraMap_polynomial (e : L ≃ₐ[R] L)
    (p : L[X]) :
    mapCoefficients e (algebraMap L[X] (RatFunc L) p) =
      algebraMap L[X] (RatFunc L) (Polynomial.map e p) := by
  simpa [mapCoefficients] using
    IsFractionRing.algEquivOfAlgEquiv_algebraMap
      (h := Polynomial.mapAlgEquiv e) p

@[simp]
theorem mapCoefficients_X (e : L ≃ₐ[R] L) :
    mapCoefficients e (RatFunc.X : RatFunc L) = RatFunc.X := by
  change mapCoefficients e (algebraMap L[X] (RatFunc L) Polynomial.X) =
    algebraMap L[X] (RatFunc L) Polynomial.X
  rw [mapCoefficients_algebraMap_polynomial]
  simp

@[simp]
theorem mapCoefficients_C (e : L ≃ₐ[R] L) (a : L) :
    mapCoefficients e (RatFunc.C a) = RatFunc.C (e a) := by
  change mapCoefficients e
      (algebraMap L[X] (RatFunc L) (Polynomial.C a)) =
    algebraMap L[X] (RatFunc L) (Polynomial.C (e a))
  rw [mapCoefficients_algebraMap_polynomial]
  simp

end Coefficientwise

/-- Apply the Cayley automorphism first to the inner variable and then to the
outer variable of `K(y)(x)`. -/
def towerCayleyAlgEquiv (ii : K) (hii : ii ^ 2 = -1) :
    RatFunc (RatFunc K) ≃ₐ[K] RatFunc (RatFunc K) :=
  (mapCoefficients (cayleyAlgEquiv ii hii)).trans
    ((cayleyAlgEquiv (RatFunc.C ii)
      (by simpa using congrArg RatFunc.C hii)).restrictScalars K)

@[simp]
theorem towerCayleyAlgEquiv_outer_X (ii : K) (hii : ii ^ 2 = -1) :
    towerCayleyAlgEquiv ii hii (RatFunc.X : RatFunc (RatFunc K)) =
      forwardValue (RatFunc.C ii) := by
  simp [towerCayleyAlgEquiv]

@[simp]
theorem towerCayleyAlgEquiv_inner_X (ii : K) (hii : ii ^ 2 = -1) :
    towerCayleyAlgEquiv ii hii
        (RatFunc.C (RatFunc.X : RatFunc K)) =
      RatFunc.C (forwardValue ii) := by
  rw [towerCayleyAlgEquiv, AlgEquiv.trans_apply,
    mapCoefficients_C, cayleyAlgEquiv_apply_X]
  change (cayleyAlgEquiv (RatFunc.C ii)
      (by simpa using congrArg RatFunc.C hii))
      (algebraMap (RatFunc K) (RatFunc (RatFunc K)) (forwardValue ii)) =
    algebraMap (RatFunc K) (RatFunc (RatFunc K)) (forwardValue ii)
  exact (cayleyAlgEquiv (RatFunc.C ii)
    (by simpa using congrArg RatFunc.C hii)).commutes (forwardValue ii)

@[simp]
theorem towerCayleyAlgEquiv_base_C (ii : K) (hii : ii ^ 2 = -1)
    (a : K) :
    towerCayleyAlgEquiv ii hii
        (RatFunc.C (RatFunc.C a) : RatFunc (RatFunc K)) =
      RatFunc.C (RatFunc.C a) := by
  rw [towerCayleyAlgEquiv, AlgEquiv.trans_apply, mapCoefficients_C]
  have hinner : cayleyAlgEquiv ii hii (RatFunc.C a) = RatFunc.C a := by
    change cayleyAlgEquiv ii hii (algebraMap K (RatFunc K) a) =
      algebraMap K (RatFunc K) a
    exact (cayleyAlgEquiv ii hii).commutes a
  rw [hinner]
  change (cayleyAlgEquiv (RatFunc.C ii)
      (by simpa using congrArg RatFunc.C hii))
      (algebraMap (RatFunc K) (RatFunc (RatFunc K)) (RatFunc.C a)) =
    algebraMap (RatFunc K) (RatFunc (RatFunc K)) (RatFunc.C a)
  exact (cayleyAlgEquiv (RatFunc.C ii)
    (by simpa using congrArg RatFunc.C hii)).commutes (RatFunc.C a)

theorem isSquare_towerCayleyAlgEquiv_iff
    (ii : K) (hii : ii ^ 2 = -1) (z : RatFunc (RatFunc K)) :
    IsSquare (towerCayleyAlgEquiv ii hii z) ↔ IsSquare z := by
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨(towerCayleyAlgEquiv ii hii).symm w, ?_⟩
    apply (towerCayleyAlgEquiv ii hii).injective
    simp only [map_mul, AlgEquiv.apply_symm_apply]
    exact hw
  · rintro ⟨w, rfl⟩
    exact ⟨towerCayleyAlgEquiv ii hii w, by simp⟩

@[simp]
theorem cayleyAlgEquiv_symm_apply_X (ii : K) (hii : ii ^ 2 = -1) :
    (cayleyAlgEquiv ii hii).symm RatFunc.X = backwardValue ii :=
  backwardEnd_X ii hii

@[simp]
theorem cayleyAlgEquiv_symm_C (ii : K) (hii : ii ^ 2 = -1) (a : K) :
    (cayleyAlgEquiv ii hii).symm (RatFunc.C a) = RatFunc.C a := by
  change (cayleyAlgEquiv ii hii).symm (algebraMap K (RatFunc K) a) =
    algebraMap K (RatFunc K) a
  exact (cayleyAlgEquiv ii hii).symm.commutes a

@[simp]
theorem mapCoefficients_symm_X
    {R L : Type*} [Field R] [Field L] [Algebra R L]
    (e : L ≃ₐ[R] L) :
    (mapCoefficients e).symm (RatFunc.X : RatFunc L) = RatFunc.X := by
  have h := mapCoefficients_X e.symm
  apply (mapCoefficients e).injective
  simpa using h

@[simp]
theorem mapCoefficients_symm_C
    {R L : Type*} [Field R] [Field L] [Algebra R L]
    (e : L ≃ₐ[R] L) (a : L) :
    (mapCoefficients e).symm (RatFunc.C a) = RatFunc.C (e.symm a) := by
  have h := mapCoefficients_C e.symm a
  apply (mapCoefficients e).injective
  simpa using h

@[simp]
theorem towerCayleyAlgEquiv_symm_outer_X
    (ii : K) (hii : ii ^ 2 = -1) :
    (towerCayleyAlgEquiv ii hii).symm
        (RatFunc.X : RatFunc (RatFunc K)) =
      backwardValue (RatFunc.C ii) := by
  simp [towerCayleyAlgEquiv, backwardValue, cayleyTOfV]

@[simp]
theorem towerCayleyAlgEquiv_symm_inner_X
    (ii : K) (hii : ii ^ 2 = -1) :
    (towerCayleyAlgEquiv ii hii).symm
        (RatFunc.C (RatFunc.X : RatFunc K)) =
      RatFunc.C (backwardValue ii) := by
  simp [towerCayleyAlgEquiv]

@[simp]
theorem towerCayleyAlgEquiv_symm_C
    (ii : K) (hii : ii ^ 2 = -1) (a : RatFunc K) :
    (towerCayleyAlgEquiv ii hii).symm (RatFunc.C a) =
      RatFunc.C ((cayleyAlgEquiv ii hii).symm a) := by
  simp [towerCayleyAlgEquiv]

@[simp]
theorem towerCayleyAlgEquiv_symm_base_C
    (ii : K) (hii : ii ^ 2 = -1) (a : K) :
    (towerCayleyAlgEquiv ii hii).symm
        (RatFunc.C (RatFunc.C a)) = RatFunc.C (RatFunc.C a) := by
  rw [towerCayleyAlgEquiv_symm_C, cayleyAlgEquiv_symm_C]

/-- The two-variable normalized squared difference in the original `t`
parameters.  The inner rational-function variable is `y`, the outer one is
`x`, exactly as for `normalizedCayleyDelta`. -/
def normalizedOriginalDelta (ii c cbar : K) : RatFunc (RatFunc K) :=
  (symbolicQ (RatFunc.C (RatFunc.C ii)) RatFunc.X -
      RatFunc.C
        (RatFunc.C c * symbolicQ (RatFunc.C ii) RatFunc.X)) *
    (symbolicQ (RatFunc.C (RatFunc.C (-ii))) RatFunc.X -
      RatFunc.C
        (RatFunc.C cbar * symbolicQ (RatFunc.C (-ii)) RatFunc.X))

theorem towerCayley_symm_normalizedOriginalDelta
    (ii c cbar : K) (hii : ii ^ 2 = -1) :
    (towerCayleyAlgEquiv ii hii).symm
        (normalizedOriginalDelta ii c cbar) =
      normalizedCayleyDelta c cbar := by
  let e := (towerCayleyAlgEquiv ii hii).symm
  have hiiInner : (RatFunc.C ii : RatFunc K) ^ 2 = -1 := by
    simpa using congrArg RatFunc.C hii
  have hiiOuter :
      (RatFunc.C (RatFunc.C ii) : RatFunc (RatFunc K)) ^ 2 = -1 := by
    simpa using congrArg RatFunc.C hiiInner
  have houter0 : (RatFunc.X : RatFunc (RatFunc K)) ≠ 0 :=
    RatFunc.X_ne_zero
  have houter1 : (RatFunc.X : RatFunc (RatFunc K)) + 1 ≠ 0 :=
    X_add_one_ne_zero
  have houterq :
      (1 : RatFunc (RatFunc K)) + RatFunc.X ^ 2 ≠ 0 :=
    one_add_X_sq_ne_zero
  have hinner0 : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  have hinner1 : (RatFunc.X : RatFunc K) + 1 ≠ 0 := X_add_one_ne_zero
  have hinnerq : (1 : RatFunc K) + RatFunc.X ^ 2 ≠ 0 :=
    one_add_X_sq_ne_zero
  have hqOuter :
      symbolicQ (RatFunc.C (RatFunc.C ii))
          (backwardValue (RatFunc.C ii)) =
        (cayleyQ : RatFunc (RatFunc K)) := by
    simpa [backwardValue, cayleyQ] using
      symbolicQ_cayleyTOfV hiiOuter houter1 houterq
  have hqbOuter :
      symbolicQ (RatFunc.C (RatFunc.C (-ii)))
          (backwardValue (RatFunc.C ii)) =
        (cayleyQbar : RatFunc (RatFunc K)) := by
    have hneg : RatFunc.C (RatFunc.C (-ii)) =
        -(RatFunc.C (RatFunc.C ii) : RatFunc (RatFunc K)) := by simp
    rw [hneg]
    simpa [backwardValue, cayleyQbar] using
      symbolicQ_neg_cayleyTOfV hiiOuter houter0 houter1 houterq
  have hqInner :
      symbolicQ (RatFunc.C ii) (backwardValue ii) =
        (cayleyQ : RatFunc K) := by
    simpa [backwardValue, cayleyQ] using
      symbolicQ_cayleyTOfV hiiInner hinner1 hinnerq
  have hqbInner :
      symbolicQ (RatFunc.C (-ii)) (backwardValue ii) =
        (cayleyQbar : RatFunc K) := by
    have hneg : RatFunc.C (-ii) = -(RatFunc.C ii : RatFunc K) := by simp
    rw [hneg]
    simpa [backwardValue, cayleyQbar] using
      symbolicQ_neg_cayleyTOfV hiiInner hinner0 hinner1 hinnerq
  have hqOuterMap :
      e (symbolicQ (RatFunc.C (RatFunc.C ii)) RatFunc.X) =
        symbolicQ (RatFunc.C (RatFunc.C ii))
          (backwardValue (RatFunc.C ii)) := by
    calc
      e (symbolicQ (RatFunc.C (RatFunc.C ii)) RatFunc.X) =
          symbolicQ
            (e (RatFunc.C (RatFunc.C ii))) (e RatFunc.X) :=
        map_symbolicQ e.toRingHom _ _
      _ = _ := by simp [e]
  have hqbOuterMap :
      e (symbolicQ (RatFunc.C (RatFunc.C (-ii))) RatFunc.X) =
        symbolicQ (RatFunc.C (RatFunc.C (-ii)))
          (backwardValue (RatFunc.C ii)) := by
    calc
      e (symbolicQ (RatFunc.C (RatFunc.C (-ii))) RatFunc.X) =
          symbolicQ
            (e (RatFunc.C (RatFunc.C (-ii)))) (e RatFunc.X) :=
        map_symbolicQ e.toRingHom _ _
      _ = _ := by simp [e]
  have hqInnerMap :
      e (RatFunc.C (symbolicQ (RatFunc.C ii) RatFunc.X)) =
        RatFunc.C
          (symbolicQ (RatFunc.C ii) (backwardValue ii)) := by
    rw [towerCayleyAlgEquiv_symm_C]
    congr 1
    calc
      (cayleyAlgEquiv ii hii).symm
          (symbolicQ (RatFunc.C ii) RatFunc.X) =
        symbolicQ
          ((cayleyAlgEquiv ii hii).symm (RatFunc.C ii))
          ((cayleyAlgEquiv ii hii).symm RatFunc.X) :=
            map_symbolicQ (cayleyAlgEquiv ii hii).symm.toRingHom _ _
      _ = _ := by simp
  have hqbInnerMap :
      e (RatFunc.C (symbolicQ (RatFunc.C (-ii)) RatFunc.X)) =
        RatFunc.C
          (symbolicQ (RatFunc.C (-ii)) (backwardValue ii)) := by
    rw [towerCayleyAlgEquiv_symm_C]
    congr 1
    calc
      (cayleyAlgEquiv ii hii).symm
          (symbolicQ (RatFunc.C (-ii)) RatFunc.X) =
        symbolicQ
          ((cayleyAlgEquiv ii hii).symm (RatFunc.C (-ii)))
          ((cayleyAlgEquiv ii hii).symm RatFunc.X) :=
            map_symbolicQ (cayleyAlgEquiv ii hii).symm.toRingHom _ _
      _ = _ := by simp
  dsimp [normalizedOriginalDelta, normalizedCayleyDelta]
  simp only [map_mul, map_sub]
  rw [hqOuterMap, hqbOuterMap, hqInnerMap, hqbInnerMap,
    hqOuter, hqbOuter, hqInner, hqbInner]
  simp

/-- The original two-variable normalized distance is nonsquare.  This is the
precise square-class transfer from the already audited Cayley odd-factor
calculation. -/
theorem normalizedOriginalDelta_not_isSquare
    (ii c cbar : K) (hii : ii ^ 2 = -1)
    (hc0 : c ≠ 0) (hc1 : c ≠ 1) :
    ¬ IsSquare (normalizedOriginalDelta ii c cbar) := by
  intro hs
  have himage : IsSquare
      ((towerCayleyAlgEquiv ii hii).symm
        (normalizedOriginalDelta ii c cbar)) := by
    rcases hs with ⟨w, hw⟩
    refine ⟨(towerCayleyAlgEquiv ii hii).symm w, ?_⟩
    rw [hw, map_mul]
  rw [towerCayley_symm_normalizedOriginalDelta ii c cbar hii] at himage
  exact normalizedCayleyDelta_not_isSquare c cbar hc0 hc1 himage

end

end Erdos130.CayleyAutomorphism
