import Erdos130.FiniteRealization

/-!
# A concrete open box of good product parameters

The simultaneous specialization will be performed with distinct parameters
in `[0,1)`.  On this interval the rational map `a(t)=2t/(1-t²)` is
injective, so these elementary inequalities imply every field of
`FiniteRealization.GoodParameters`.
-/

namespace Erdos130.GoodParameterBox

open Erdos130.FiniteRealization

theorem productModel_a_injective_on_nonneg_unit
    {s t : ℚ} (hs0 : 0 ≤ s) (hs1 : s < 1)
    (ht0 : 0 ≤ t) (ht1 : t < 1)
    (h : ProductModel.a s = ProductModel.a t) : s = t := by
  have hsden : 1 - s ^ 2 ≠ 0 := by
    have hslt : s ^ 2 < 1 := by nlinarith [mul_self_lt_mul_self hs0 hs1]
    linarith
  have htden : 1 - t ^ 2 ≠ 0 := by
    have htlt : t ^ 2 < 1 := by nlinarith [mul_self_lt_mul_self ht0 ht1]
    linarith
  dsimp [ProductModel.a] at h
  field_simp [hsden, htden] at h
  have hfactor : (s - t) * (1 + s * t) = 0 := by
    nlinarith
  rcases mul_eq_zero.mp hfactor with hst | hpos
  · exact sub_eq_zero.mp hst
  · have : 0 < 1 + s * t := by positivity
    exact (this.ne' hpos).elim

theorem goodParameters_of_distinct_nonneg_unit {r : ℕ}
    (t : Fin (2 * r) → ℚ)
    (ht0 : ∀ i, 0 ≤ t i) (ht1 : ∀ i, t i < 1)
    (hinj : Function.Injective t) : GoodParameters t := by
  constructor
  · intro i
    constructor
    · exact ne_of_lt (ht1 i)
    · intro hneg
      have : 0 ≤ (-1 : ℚ) := hneg ▸ ht0 i
      norm_num at this
  · intro i j ha
    apply hinj
    exact productModel_a_injective_on_nonneg_unit
      (ht0 i) (ht1 i) (ht0 j) (ht1 j) ha

/-- Pairwise disjoint rational intervals contained in `[0,1)`. -/
def lower (n : ℕ) (i : Fin n) : ℚ :=
  (3 * (i : ℕ) + 1 : ℚ) / (3 * (n + 1) : ℚ)

def upper (n : ℕ) (i : Fin n) : ℚ :=
  (3 * (i : ℕ) + 2 : ℚ) / (3 * (n + 1) : ℚ)

theorem lower_nonneg {n : ℕ} (i : Fin n) : 0 ≤ lower n i := by
  dsimp [lower]
  positivity

theorem upper_lt_one {n : ℕ} (i : Fin n) : upper n i < 1 := by
  dsimp [upper]
  have hi : (i : ℕ) < n := i.isLt
  have hden : (0 : ℚ) < 3 * ((n : ℚ) + 1) := by positivity
  rw [div_lt_one hden]
  exact_mod_cast (by omega : 3 * (i : ℕ) + 2 < 3 * (n + 1))

theorem upper_lt_lower {n : ℕ} {i j : Fin n} (hij : i < j) :
    upper n i < lower n j := by
  dsimp [upper, lower]
  have hden : (0 : ℚ) < 3 * ((n : ℚ) + 1) := by positivity
  rw [div_lt_div_iff_of_pos_right hden]
  exact_mod_cast (by omega : 3 * (i : ℕ) + 2 < 3 * (j : ℕ) + 1)

/-- Membership in the displayed disjoint box is a directly checkable
certificate of good parameters. -/
theorem goodParameters_of_mem_box {r : ℕ} (t : Fin (2 * r) → ℚ)
    (ht : ∀ i, lower (2 * r) i < t i ∧ t i < upper (2 * r) i) :
    GoodParameters t := by
  apply goodParameters_of_distinct_nonneg_unit t
  · intro i
    exact (lower_nonneg i).trans (ht i).1.le
  · intro i
    exact (ht i).2.trans (upper_lt_one i)
  · intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hij' | hji'
    · have hlt : t i < t j :=
        (ht i).2.trans ((upper_lt_lower hij').trans (ht j).1)
      exact hlt.ne hij
    · have hlt : t j < t i :=
        (ht j).2.trans ((upper_lt_lower hji').trans (ht i).1)
      exact hlt.ne' hij

end Erdos130.GoodParameterBox
