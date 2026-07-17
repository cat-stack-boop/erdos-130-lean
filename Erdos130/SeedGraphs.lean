import Erdos130.Johnson
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Finite Johnson seed graphs

This file packages the exact target of the finite combinatorial part and proves
the connected-component reduction.  The probabilistic container theorem needed
to construct these witnesses is intentionally not postulated here.
-/

namespace Erdos130.SeedGraphs

open Johnson
open scoped BigOperators

/-- All `(r-1)`-subsets of the Johnson ground set. -/
noncomputable def lowerSets (r : ℕ) : Finset (Finset (Fin (2 * r))) := by
  classical
  exact (Finset.univ : Finset (Fin (2 * r))).powersetCard (r - 1)

/-- Number of members of `F` containing the lower shadow element `R`. -/
noncomputable def shadowDegree {r : ℕ} (F : Family r)
    (R : Finset (Fin (2 * r))) : ℕ := by
  classical
  exact (F.filter fun S => R ⊆ S.1).card

theorem lowerSets_filter_subset_vertex {r : ℕ} (S : Vertex r) :
    (lowerSets r).filter (fun R => R ⊆ S.1) =
      S.1.powersetCard (r - 1) := by
  classical
  ext R
  simp [lowerSets, Finset.mem_powersetCard, and_comm]

theorem vertex_lowerShadow_card {r : ℕ} (hr : 0 < r) (S : Vertex r) :
    (S.1.powersetCard (r - 1)).card = r := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  simp [Finset.card_powersetCard, S.2, Nat.choose_succ_self_right]

theorem shadowDegree_eq_sum {r : ℕ} (F : Family r)
    (R : Finset (Fin (2 * r))) :
    shadowDegree F R = ∑ S ∈ F, if R ⊆ S.1 then 1 else 0 := by
  classical
  simp [shadowDegree, Finset.sum_boole]

/-- Exact incidence double count: every `r`-set contains exactly `r`
lower-shadow sets. -/
theorem sum_shadowDegree {r : ℕ} (hr : 0 < r) (F : Family r) :
    ∑ R ∈ lowerSets r, shadowDegree F R = F.card * r := by
  classical
  simp_rw [shadowDegree_eq_sum]
  rw [Finset.sum_comm]
  calc
    (∑ S ∈ F, ∑ R ∈ lowerSets r, if R ⊆ S.1 then 1 else 0) =
        ∑ S ∈ F, ((lowerSets r).filter fun R => R ⊆ S.1).card := by
          apply Finset.sum_congr rfl
          intro S hS
          exact Finset.sum_boole _ _
    _ = ∑ S ∈ F, r := by
          apply Finset.sum_congr rfl
          intro S hS
          rw [lowerSets_filter_subset_vertex, vertex_lowerShadow_card hr]
    _ = F.card * r := by simp

/-- Number of lower-shadow sets contained in both vertices. -/
noncomputable def commonLowerCount {r : ℕ} (S T : Vertex r) : ℕ := by
  classical
  exact ((lowerSets r).filter fun R => R ⊆ S.1 ∧ R ⊆ T.1).card

theorem commonLowerCount_eq_choose {r : ℕ} (S T : Vertex r) :
    commonLowerCount S T = (S.1 ∩ T.1).card.choose (r - 1) := by
  classical
  have hfilter :
      (lowerSets r).filter (fun R => R ⊆ S.1 ∧ R ⊆ T.1) =
        (S.1 ∩ T.1).powersetCard (r - 1) := by
    ext R
    simp only [Finset.mem_filter, lowerSets, Finset.mem_powersetCard,
      Finset.subset_inter_iff]
    constructor
    · rintro ⟨⟨_hUniv, hcard⟩, hRS, hRT⟩
      exact ⟨⟨hRS, hRT⟩, hcard⟩
    · rintro ⟨⟨hRS, hRT⟩, hcard⟩
      exact ⟨⟨Finset.subset_univ R, hcard⟩, hRS, hRT⟩
  rw [commonLowerCount, hfilter, Finset.card_powersetCard]

theorem inter_card_of_adjacent {r : ℕ} {S T : Vertex r}
    (h : Adjacent S T) : (S.1 ∩ T.1).card = r - 1 := by
  have hcard := Finset.card_sdiff_add_card_inter S.1 T.1
  rw [h.1, S.2] at hcard
  omega

theorem two_le_sdiff_card_of_ne_not_adjacent {r : ℕ} {S T : Vertex r}
    (hne : S ≠ T) (hadj : ¬Adjacent S T) : 2 ≤ (S.1 \ T.1).card := by
  have hpos : 0 < (S.1 \ T.1).card := by
    by_contra hzero
    have hz : (S.1 \ T.1).card = 0 := Nat.eq_zero_of_not_pos hzero
    have hsub : S.1 ⊆ T.1 := by
      rw [← Finset.sdiff_eq_empty_iff_subset, Finset.card_eq_zero.mp hz]
    have hEq : S.1 = T.1 :=
      Finset.eq_of_subset_of_card_le hsub (by rw [S.2, T.2])
    exact hne (Subtype.ext hEq)
  by_contra hlt
  have hone : (S.1 \ T.1).card = 1 := by omega
  have hother : (T.1 \ S.1).card = 1 := by
    have hS := Finset.card_sdiff_add_card_inter S.1 T.1
    have hT := Finset.card_sdiff_add_card_inter T.1 S.1
    rw [hone, S.2] at hS
    rw [T.2, Finset.inter_comm T.1 S.1] at hT
    omega
  exact hadj ⟨hone, hother⟩

theorem inter_card_lt_pred_of_ne_not_adjacent {r : ℕ} {S T : Vertex r}
    (hne : S ≠ T) (hadj : ¬Adjacent S T) :
    (S.1 ∩ T.1).card < r - 1 := by
  have htwo := two_le_sdiff_card_of_ne_not_adjacent hne hadj
  have hcard := Finset.card_sdiff_add_card_inter S.1 T.1
  rw [S.2] at hcard
  omega

theorem commonLowerCount_self {r : ℕ} (hr : 0 < r) (S : Vertex r) :
    commonLowerCount S S = r := by
  rw [commonLowerCount_eq_choose, Finset.inter_self, S.2]
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  simp [Nat.choose_succ_self_right]

theorem commonLowerCount_of_adjacent {r : ℕ} {S T : Vertex r}
    (h : Adjacent S T) : commonLowerCount S T = 1 := by
  rw [commonLowerCount_eq_choose, inter_card_of_adjacent h,
    Nat.choose_self]

theorem commonLowerCount_of_ne_not_adjacent {r : ℕ} {S T : Vertex r}
    (hne : S ≠ T) (hadj : ¬Adjacent S T) : commonLowerCount S T = 0 := by
  rw [commonLowerCount_eq_choose,
    Nat.choose_eq_zero_of_lt (inter_card_lt_pred_of_ne_not_adjacent hne hadj)]

/-- Cauchy--Schwarz applied to lower-shadow degrees. -/
theorem shadowDegree_cauchy {r : ℕ} (F : Family r) :
    (∑ R ∈ lowerSets r, shadowDegree F R) ^ 2 ≤
      (lowerSets r).card * ∑ R ∈ lowerSets r, (shadowDegree F R) ^ 2 := by
  exact sq_sum_le_card_mul_sum_sq

theorem shadowDegree_sq_eq_doubleSum {r : ℕ} (F : Family r)
    (R : Finset (Fin (2 * r))) :
    (shadowDegree F R) ^ 2 =
      ∑ S ∈ F, ∑ T ∈ F, if R ⊆ S.1 ∧ R ⊆ T.1 then 1 else 0 := by
  classical
  rw [shadowDegree_eq_sum, pow_two, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro S hS
  apply Finset.sum_congr rfl
  intro T hT
  by_cases hRS : R ⊆ S.1 <;> by_cases hRT : R ⊆ T.1 <;>
    simp [hRS, hRT]

theorem commonLowerCount_eq_sum {r : ℕ} (S T : Vertex r) :
    commonLowerCount S T =
      ∑ R ∈ lowerSets r, if R ⊆ S.1 ∧ R ⊆ T.1 then 1 else 0 := by
  classical
  simp [commonLowerCount, Finset.sum_boole]

/-- Degree inside an induced Johnson family. -/
noncomputable def degree {r : ℕ} (F : Family r) (S : Vertex r) : ℕ := by
  classical
  exact (F.filter fun T => Adjacent S T).card

theorem degree_eq_sum {r : ℕ} (F : Family r) (S : Vertex r) :
    degree F S = ∑ T ∈ F, if Adjacent S T then 1 else 0 := by
  classical
  simp [degree, Finset.sum_boole]

/-- Number of oriented edges in the induced Johnson family. -/
noncomputable def orientedEdgeCount {r : ℕ} (F : Family r) : ℕ :=
  ∑ S ∈ F, degree F S

theorem commonLowerCount_pointwise {r : ℕ} (hr : 0 < r)
    (S T : Vertex r) :
    commonLowerCount S T =
      (if T = S then r else 0) + (if Adjacent S T then 1 else 0) := by
  by_cases hTS : T = S
  · subst T
    simp [commonLowerCount_self hr, not_adjacent_self]
  · have hST : S ≠ T := fun h => hTS h.symm
    by_cases hadj : Adjacent S T
    · simp [hTS, hadj, commonLowerCount_of_adjacent hadj]
    · simp [hTS, hadj, commonLowerCount_of_ne_not_adjacent hST hadj]

theorem sum_commonLowerCount {r : ℕ} (hr : 0 < r)
    (F : Family r) (S : Vertex r) (hS : S ∈ F) :
    ∑ T ∈ F, commonLowerCount S T = r + degree F S := by
  classical
  simp_rw [commonLowerCount_pointwise hr, Finset.sum_add_distrib]
  rw [degree_eq_sum]
  simp [hS]

/-- Exact shadow-energy identity.  The diagonal contributes `r` per vertex;
every oriented Johnson edge contributes its unique common lower-shadow set. -/
theorem shadowEnergy_eq {r : ℕ} (hr : 0 < r) (F : Family r) :
    ∑ R ∈ lowerSets r, (shadowDegree F R) ^ 2 =
      F.card * r + orientedEdgeCount F := by
  classical
  simp_rw [shadowDegree_sq_eq_doubleSum]
  calc
    (∑ R ∈ lowerSets r, ∑ S ∈ F, ∑ T ∈ F,
        if R ⊆ S.1 ∧ R ⊆ T.1 then 1 else 0) =
        ∑ S ∈ F, ∑ R ∈ lowerSets r, ∑ T ∈ F,
          if R ⊆ S.1 ∧ R ⊆ T.1 then 1 else 0 := by
            rw [Finset.sum_comm]
    _ = ∑ S ∈ F, ∑ T ∈ F, ∑ R ∈ lowerSets r,
          if R ⊆ S.1 ∧ R ⊆ T.1 then 1 else 0 := by
            apply Finset.sum_congr rfl
            intro S hS
            rw [Finset.sum_comm]
    _ = ∑ S ∈ F, ∑ T ∈ F, commonLowerCount S T := by
          apply Finset.sum_congr rfl
          intro S hS
          apply Finset.sum_congr rfl
          intro T hT
          exact (commonLowerCount_eq_sum S T).symm
    _ = ∑ S ∈ F, (r + degree F S) := by
          apply Finset.sum_congr rfl
          intro S hS
          exact sum_commonLowerCount hr F S hS
    _ = F.card * r + orientedEdgeCount F := by
          simp [orientedEdgeCount, Finset.sum_add_distrib,
            Nat.mul_comm]

/-- Number of lower-shadow sets. -/
theorem lowerSets_card (r : ℕ) :
    (lowerSets r).card = Nat.choose (2 * r) (r - 1) := by
  classical
  simp [lowerSets]

/-- The two levels in the Boolean lattice have the incidence ratio used by
the Johnson expansion estimate. -/
theorem lowerSets_vertex_incidence {r : ℕ} (hr : 0 < r) :
    (r + 1) * (lowerSets r).card = r * (Johnson.univ r).card := by
  rw [lowerSets_card, Johnson.univ_card]
  have h := Nat.choose_succ_right_eq (2 * r) (r - 1)
  have hpred : r - 1 + 1 = r := by omega
  have hsub : 2 * r - (r - 1) = r + 1 := by omega
  rw [hpred, hsub] at h
  simpa [Nat.mul_comm] using h.symm

/-- Exact finite Johnson edge-expansion inequality.  No division or asymptotic
notation is hidden here: it is Cauchy--Schwarz plus the exact shadow-energy
identity. -/
theorem shadow_edge_expansion {r : ℕ} (hr : 0 < r) (F : Family r) :
    (F.card * r) ^ 2 ≤
      (lowerSets r).card * (F.card * r + orientedEdgeCount F) := by
  have h := shadowDegree_cauchy F
  rw [sum_shadowDegree hr F, shadowEnergy_eq hr F] at h
  exact h

/-- The expansion inequality with the lower-level cardinality eliminated. -/
theorem johnson_edge_expansion {r : ℕ} (hr : 0 < r) (F : Family r) :
    r * (r + 1) * F.card ^ 2 ≤
      (Johnson.univ r).card * (r * F.card + orientedEdgeCount F) := by
  have h := Nat.mul_le_mul_left (r + 1) (shadow_edge_expansion hr F)
  have h' :
      (r + 1) * (F.card * r) ^ 2 ≤
        (r * (Johnson.univ r).card) *
          (F.card * r + orientedEdgeCount F) := by
    calc
      (r + 1) * (F.card * r) ^ 2 ≤
          (r + 1) * ((lowerSets r).card *
            (F.card * r + orientedEdgeCount F)) := h
      _ = (r * (Johnson.univ r).card) *
            (F.card * r + orientedEdgeCount F) := by
          rw [← Nat.mul_assoc, lowerSets_vertex_incidence hr]
  apply Nat.le_of_mul_le_mul_left (c := r) (hc := hr)
  simpa [pow_two, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h'

/-- A division-free average-degree consequence of Johnson expansion.  If the
current family occupies at least an `(a+1)/(r+1)` fraction of the whole level,
then its average induced degree is at least `r*a`. -/
theorem orientedEdgeCount_lower {r a : ℕ} (hr : 0 < r) (F : Family r)
    (hsize : (a + 1) * (Johnson.univ r).card ≤ (r + 1) * F.card) :
    r * a * F.card ≤ orientedEdgeCount F := by
  have hN : 0 < (Johnson.univ r).card := by
    rw [Johnson.univ_card]
    exact Nat.choose_pos (by omega)
  have hmul := Nat.mul_le_mul_left (r * F.card) hsize
  have hwhole :
      (Johnson.univ r).card *
          (r * F.card + r * a * F.card) ≤
        (Johnson.univ r).card *
          (r * F.card + orientedEdgeCount F) := by
    calc
      (Johnson.univ r).card * (r * F.card + r * a * F.card) =
          (r * F.card) * ((a + 1) * (Johnson.univ r).card) := by ring
      _ ≤ (r * F.card) * ((r + 1) * F.card) := hmul
      _ = r * (r + 1) * F.card ^ 2 := by ring
      _ ≤ (Johnson.univ r).card *
          (r * F.card + orientedEdgeCount F) := johnson_edge_expansion hr F
  have hcancel := Nat.le_of_mul_le_mul_left hwhole hN
  exact Nat.le_of_add_le_add_left hcancel

/-- Some vertex has at least the average degree, stated without division. -/
theorem exists_degree_ge_of_card_mul_le {r c : ℕ} {F : Family r}
    (hF : F.Nonempty) (havg : c * F.card ≤ orientedEdgeCount F) :
    ∃ S ∈ F, c ≤ degree F S := by
  classical
  obtain ⟨S, hSF, hmax⟩ := Finset.exists_max_image F (degree F) hF
  have hsum : orientedEdgeCount F ≤ F.card * degree F S := by
    unfold orientedEdgeCount
    simpa [nsmul_eq_mul] using
      (F.sum_le_card_nsmul (degree F) (degree F S) hmax)
  refine ⟨S, hSF, ?_⟩
  apply Nat.le_of_mul_le_mul_left (c := F.card)
  · simpa [Nat.mul_comm] using havg.trans hsum
  · exact Finset.card_pos.mpr hF

/-- A maximum-degree vertex supplied by Johnson expansion. -/
theorem exists_degree_ge {r a : ℕ} (hr : 0 < r) {F : Family r}
    (hF : F.Nonempty)
    (hsize : (a + 1) * (Johnson.univ r).card ≤ (r + 1) * F.card) :
    ∃ S ∈ F, r * a ≤ degree F S := by
  apply exists_degree_ge_of_card_mul_le hF
  simpa [Nat.mul_assoc] using orientedEdgeCount_lower hr F hsize

/-- Closed neighborhood of a vertex inside an induced family. -/
noncomputable def closedNeighborhood {r : ℕ} (D : Family r) (S : Vertex r) :
    Family r := by
  classical
  exact D.filter fun T => T = S ∨ Adjacent S T

theorem closedNeighborhood_subset {r : ℕ} (D : Family r) (S : Vertex r) :
    closedNeighborhood D S ⊆ D := by
  intro T hT
  exact (Finset.mem_filter.mp hT).1

theorem closedNeighborhood_eq_insert {r : ℕ} {D : Family r} {S : Vertex r}
    (hS : S ∈ D) :
    closedNeighborhood D S = insert S (D.filter fun T => Adjacent S T) := by
  classical
  ext T
  simp only [closedNeighborhood, Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨hTD, hTS | hST⟩
    · exact Or.inl hTS
    · exact Or.inr ⟨hTD, hST⟩
  · rintro (hTS | ⟨hTD, hST⟩)
    · subst T
      exact ⟨hS, Or.inl rfl⟩
    · exact ⟨hTD, Or.inr hST⟩

theorem closedNeighborhood_card {r : ℕ} {D : Family r} {S : Vertex r}
    (hS : S ∈ D) :
    (closedNeighborhood D S).card = degree D S + 1 := by
  classical
  rw [closedNeighborhood_eq_insert hS, Finset.card_insert_of_notMem]
  · simp [degree, Nat.add_comm]
  · simp [not_adjacent_self]

theorem delete_closed_card {r : ℕ} {D : Family r} {S : Vertex r}
    (hS : S ∈ D) :
    (D \ closedNeighborhood D S).card + (degree D S + 1) = D.card := by
  rw [← closedNeighborhood_card hS, Finset.card_sdiff_add_card]
  rw [Finset.union_eq_left.mpr (closedNeighborhood_subset D S)]

/-- A deterministic maximum-degree choice.  The tie-breaking is supplied by
classical choice; only the membership and maximality specifications are used. -/
noncomputable def maxDegreeVertex {r : ℕ} (D : Family r) (hD : D.Nonempty) :
    Vertex r :=
  Classical.choose (Finset.exists_max_image D (degree D) hD)

theorem maxDegreeVertex_mem {r : ℕ} (D : Family r) (hD : D.Nonempty) :
    maxDegreeVertex D hD ∈ D :=
  (Classical.choose_spec (Finset.exists_max_image D (degree D) hD)).1

theorem degree_le_maxDegreeVertex {r : ℕ} (D : Family r) (hD : D.Nonempty)
    {S : Vertex r} (hS : S ∈ D) :
    degree D S ≤ degree D (maxDegreeVertex D hD) :=
  (Classical.choose_spec (Finset.exists_max_image D (degree D) hD)).2 S hS

/-- Above the stopping threshold, the chosen maximum-degree vertex removes a
fixed positive proportion `r^2/(4N)` of the current family.  The inequality is
division-free so that subsequent counting arguments can use it over either
`ℕ` or `ℝ`. -/
theorem maxDegree_scaled_lower {r : ℕ} (hr : 0 < r) (D : Family r)
    (hD : D.Nonempty)
    (hlarge : ¬(r + 1) * D.card ≤ 2 * (Johnson.univ r).card) :
    r ^ 2 * D.card ≤
      4 * (Johnson.univ r).card * degree D (maxDegreeVertex D hD) := by
  let N := (Johnson.univ r).card
  have hN : 0 < N := by
    change 0 < (Johnson.univ r).card
    rw [Johnson.univ_card]
    exact Nat.choose_pos (by omega)
  let A := (r + 1) * D.card
  let q := A / N
  have hA : 2 * N < A := by
    change ¬ A ≤ 2 * N at hlarge
    omega
  have hq : 2 ≤ q := by
    apply (Nat.le_div_iff_mul_le hN).2
    omega
  let a := q - 1
  have ha1 : a + 1 = q := by omega
  have hsize : (a + 1) * N ≤ (r + 1) * D.card := by
    rw [ha1]
    change q * N ≤ A
    exact Nat.div_mul_le_self A N
  obtain ⟨T, hTD, hTdeg⟩ := exists_degree_ge hr hD (by
    simpa [N] using hsize)
  have hmax : r * a ≤ degree D (maxDegreeVertex D hD) :=
    hTdeg.trans (degree_le_maxDegreeVertex D hD hTD)
  have hAupper : A ≤ 4 * N * a := by
    have hlt : A < (q + 1) * N := (Nat.div_lt_iff_lt_mul hN).mp (by
      change A / N < q + 1
      omega)
    have hqa : q + 1 ≤ 4 * a := by
      dsimp [a]
      omega
    calc
      A ≤ (q + 1) * N := Nat.le_of_lt hlt
      _ ≤ (4 * a) * N := Nat.mul_le_mul_right N hqa
      _ = 4 * N * a := by ring
  have hresult : r ^ 2 * D.card ≤
      4 * N * degree D (maxDegreeVertex D hD) := calc
    r ^ 2 * D.card = (r * D.card) * r := by ring
    _ ≤ (r * D.card) * (r + 1) :=
      Nat.mul_le_mul_left (r * D.card) (Nat.le_succ r)
    _ = r * A := by simp [A, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    _ ≤ r * (4 * N * a) := Nat.mul_le_mul_left r hAupper
    _ = 4 * N * (r * a) := by ring
    _ ≤ 4 * N * degree D (maxDegreeVertex D hD) :=
      Nat.mul_le_mul_left (4 * N) hmax
  simpa [N] using hresult

/-- Logarithmic potential used to count recorded vertices.  Its floor-free
form is convenient for the recursive argument; a later lemma converts the
result to an integral fingerprint bound. -/
noncomputable def containerPotential (r d : ℕ) : ℝ :=
  let N := (Johnson.univ r).card
  (8 * (N : ℝ) / (r : ℝ) ^ 2) *
    Real.log (max (d : ℝ) ((N : ℝ) / (r + 1 : ℕ)))

theorem univ_card_ge_sq {r : ℕ} (hr : 1 ≤ r) :
    r ^ 2 ≤ (Johnson.univ r).card := by
  rw [Johnson.univ_card]
  have hmiddle := Nat.choose_le_middle 2 (2 * r)
  have hhalf : 2 * r / 2 = r := by omega
  rw [hhalf] at hmiddle
  have hlower : r ^ 2 ≤ (2 * r).choose 2 := by
    rw [Nat.choose_two_right]
    apply (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).2
    have hlin : r ≤ 2 * r - 1 := by omega
    calc
      r ^ 2 * 2 = (2 * r) * r := by ring
      _ ≤ (2 * r) * (2 * r - 1) := Nat.mul_le_mul_left _ hlin
  calc
    r ^ 2 ≤ (2 * r).choose 2 := hlower
    _ ≤ (2 * r).choose r := hmiddle

/-- Recording a vertex decreases the logarithmic potential by at least one. -/
theorem one_add_potential_after_closed_le {r : ℕ} (hr : 1 ≤ r)
    (D : Family r) (hD : D.Nonempty)
    (hlarge : ¬(r + 1) * D.card ≤ 2 * (Johnson.univ r).card) :
    1 + containerPotential r
        (D \ closedNeighborhood D (maxDegreeVertex D hD)).card ≤
      containerPotential r D.card := by
  let N : ℕ := (Johnson.univ r).card
  let S := maxDegreeVertex D hD
  let D' := D \ closedNeighborhood D S
  let d : ℝ := D.card
  let d' : ℝ := D'.card
  let n : ℝ := N
  let rr : ℝ := r
  let t : ℝ := n / (r + 1 : ℕ)
  have hNnat : 0 < N := by
    change 0 < (Johnson.univ r).card
    rw [Johnson.univ_card]
    exact Nat.choose_pos (by omega)
  have hn : 0 < n := by
    dsimp [n]
    exact_mod_cast hNnat
  have hrr : 0 < rr := by
    dsimp [rr]
    exact_mod_cast (show 0 < r by omega)
  have ht : 0 < t := div_pos hn (by positivity)
  have hd : 0 < d := by
    dsimp [d]
    exact_mod_cast Finset.card_pos.mpr hD
  have hdlarge : 2 * t < d := by
    have hnat : 2 * N < (r + 1) * D.card := by
      omega
    have hnatReal : 2 * (N : ℝ) <
        ((r + 1 : ℕ) : ℝ) * (D.card : ℝ) := by
      exact_mod_cast hnat
    have hden : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
    have htden : t * ((r + 1 : ℕ) : ℝ) = n := by
      dsimp [t]
      field_simp
    dsimp [n, d] at hnatReal ⊢
    nlinarith
  have hdt : t < d := lt_trans (by linarith [ht]) hdlarge
  have hmaxd : max d t = d := max_eq_left hdt.le
  have hdegreeNat := maxDegree_scaled_lower (by omega : 0 < r) D hD hlarge
  have hdegree : rr ^ 2 * d ≤
      4 * n * (degree D S : ℝ) := by
    dsimp [rr, d, n, S, N]
    exact_mod_cast hdegreeNat
  have hcardNat := delete_closed_card (maxDegreeVertex_mem D hD)
  have hcard : d' + (degree D S : ℝ) + 1 = d := by
    dsimp [d', D', d, S]
    exact_mod_cast hcardNat
  have hNgeNat : r ^ 2 ≤ N := by
    simpa [N] using univ_card_ge_sq hr
  have hNge : rr ^ 2 ≤ n := by
    dsimp [rr, n]
    exact_mod_cast hNgeNat
  by_cases hd't : t ≤ d'
  · have hd' : 0 < d' := ht.trans_le hd't
    have hmaxd' : max d' t = d' := max_eq_left hd't
    have hlog : (degree D S : ℝ) / d ≤ Real.log d - Real.log d' := by
      have hratio : 0 < d' / d := div_pos hd' hd
      have hbasic := Real.log_le_sub_one_of_pos hratio
      rw [Real.log_div (ne_of_gt hd') (ne_of_gt hd)] at hbasic
      have hdegdiv : (degree D S : ℝ) / d ≤ 1 - d' / d := by
        rw [div_le_iff₀ hd]
        have hd'nonneg : 0 ≤ d' := hd'.le
        field_simp [ne_of_gt hd]
        linarith [hcard]
      linarith
    have hone : 1 ≤ (8 * n / rr ^ 2) * ((degree D S : ℝ) / d) := by
      have hpossq : 0 < rr ^ 2 := sq_pos_of_pos hrr
      have hscaled : rr ^ 2 ≤
          4 * n * ((degree D S : ℝ) / d) := by
        rw [show 4 * n * ((degree D S : ℝ) / d) =
            (4 * n * (degree D S : ℝ)) / d by ring]
        exact (le_div_iff₀ hd).2 hdegree
      have hx : 0 ≤ (degree D S : ℝ) / d := by positivity
      rw [show (8 * n / rr ^ 2) * ((degree D S : ℝ) / d) =
          (8 * n * ((degree D S : ℝ) / d)) / rr ^ 2 by
            ring]
      apply (le_div_iff₀ hpossq).2
      nlinarith
    dsimp [containerPotential, N, d, d', n, rr, t] at *
    rw [hmaxd, hmaxd']
    nlinarith [mul_le_mul_of_nonneg_left hlog (by positivity :
      (0 : ℝ) ≤ 8 * ↑(Johnson.univ r).card / ↑r ^ 2)]
  · have hd't : d' < t := lt_of_not_ge hd't
    have hmaxd' : max d' t = t := max_eq_right hd't.le
    have hratio : 2 < d / t := by
      rwa [lt_div_iff₀ ht]
    have hlogratio : (1 : ℝ) / 2 < Real.log d - Real.log t := by
      have hlogmono : Real.log 2 < Real.log (d / t) :=
        Real.strictMonoOn_log (by norm_num) (div_pos hd ht) hratio
      rw [Real.log_div (ne_of_gt hd) (ne_of_gt ht)] at hlogmono
      exact lt_trans
        ((show (1 : ℝ) / 2 < 0.6931471803 by norm_num))
        (Real.log_two_gt_d9.trans hlogmono)
    have hcoeff : 8 ≤ 8 * n / rr ^ 2 := by
      have hpossq : 0 < rr ^ 2 := sq_pos_of_pos hrr
      rw [le_div_iff₀ hpossq]
      nlinarith
    dsimp [containerPotential, N, d, d', n, rr, t] at *
    rw [hmaxd, hmaxd']
    have hnonneg : 0 ≤ Real.log d - Real.log t := hlogratio.le.trans' (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_right hcoeff hnonneg]

theorem containerPotential_mono {r d e : ℕ} (hr : 1 ≤ r) (hde : d ≤ e) :
    containerPotential r d ≤ containerPotential r e := by
  let N : ℕ := (Johnson.univ r).card
  have hNnat : 0 < N := by
    change 0 < (Johnson.univ r).card
    rw [Johnson.univ_card]
    exact Nat.choose_pos (by omega)
  have ht : 0 < (N : ℝ) / (r + 1 : ℕ) := by positivity
  have hmaxposd : 0 < max (d : ℝ) ((N : ℝ) / (r + 1 : ℕ)) :=
    lt_of_lt_of_le ht (le_max_right _ _)
  have hmaxpose : 0 < max (e : ℝ) ((N : ℝ) / (r + 1 : ℕ)) :=
    lt_of_lt_of_le ht (le_max_right _ _)
  have hmax : max (d : ℝ) ((N : ℝ) / (r + 1 : ℕ)) ≤
      max (e : ℝ) ((N : ℝ) / (r + 1 : ℕ)) := by
    exact max_le_max (by exact_mod_cast hde) le_rfl
  have hlog := Real.strictMonoOn_log.monotoneOn hmaxposd hmaxpose hmax
  dsimp [containerPotential]
  exact mul_le_mul_of_nonneg_left hlog (by positivity)

/-- One run of the deterministic Kleitman--Winston container algorithm.
The first output is the recorded fingerprint and the second is the terminal
set.  A fuel argument keeps the recursion definition elementary; starting
with fuel `D.card` is enough because every nonterminal step deletes the chosen
vertex. -/
noncomputable def greedyAux {r : ℕ} (I D : Family r) :
    ℕ → Family r × Family r
  | 0 => (∅, D)
  | n + 1 =>
      if hstop : (r + 1) * D.card ≤ 2 * (Johnson.univ r).card then
        (∅, D)
      else
        let hD : D.Nonempty := by
          rw [← Finset.card_pos]
          by_contra hpos
          apply hstop
          have hz : D.card = 0 := Nat.eq_zero_of_not_pos hpos
          simp [hz]
        let S := maxDegreeVertex D hD
        if hSI : S ∈ I then
          let out := greedyAux I (D \ closedNeighborhood D S) n
          (insert S out.1, out.2)
        else
          greedyAux I (D.erase S) n

/-- Fingerprint and terminal set obtained from the full Johnson level. -/
noncomputable def greedyContainer {r : ℕ} (I : Family r) :
    Family r × Family r :=
  greedyAux I (Johnson.univ r) (Johnson.univ r).card

theorem card_sdiff_closedNeighborhood_lt {r : ℕ} {D : Family r}
    {S : Vertex r} (hS : S ∈ D) :
    (D \ closedNeighborhood D S).card < D.card := by
  have h := delete_closed_card hS
  have hpos : 0 < degree D S + 1 := by omega
  omega

/-- If the fuel is at least the number of currently available vertices, the
greedy run reaches its prescribed stopping threshold.  This is the basic
termination fact needed by the container argument; it does not appeal to the
definitional fuel at the final step. -/
theorem greedyAux_terminal_small {r : ℕ} (I D : Family r) (n : ℕ)
    (hfuel : D.card ≤ n) :
    (r + 1) * (greedyAux I D n).2.card ≤
      2 * (Johnson.univ r).card := by
  induction n generalizing D with
  | zero =>
      have hD : D = ∅ := Finset.card_eq_zero.mp (by omega)
      subst D
      simp [greedyAux]
  | succ n ih =>
      rw [greedyAux]
      by_cases hstop : (r + 1) * D.card ≤ 2 * (Johnson.univ r).card
      · rw [dif_pos hstop]
        exact hstop
      · rw [dif_neg hstop]
        let hD : D.Nonempty := by
          rw [← Finset.card_pos]
          by_contra hz
          have : D.card = 0 := Nat.eq_zero_of_not_pos hz
          exact hstop (by simp [this])
        let S := maxDegreeVertex D hD
        have hS : S ∈ D := maxDegreeVertex_mem D hD
        by_cases hSI : S ∈ I
        · rw [dif_pos hSI]
          exact ih (D \ closedNeighborhood D S) (by
            have hlt : (D \ closedNeighborhood D S).card < D.card :=
              card_sdiff_closedNeighborhood_lt hS
            omega)
        · rw [dif_neg hSI]
          exact ih (D.erase S) (by
            rw [Finset.card_erase_of_mem hS]
            omega)

theorem greedyContainer_terminal_small {r : ℕ} (I : Family r) :
    (r + 1) * (greedyContainer I).2.card ≤
      2 * (Johnson.univ r).card := by
  exact greedyAux_terminal_small I (Johnson.univ r)
    (Johnson.univ r).card le_rfl

/-- The greedy fingerprint and terminal set cover every independent vertex
which was present when the run began. -/
theorem inter_subset_greedyAux_union {r : ℕ} {I : Family r}
    (hI : Independent I) (D : Family r) (n : ℕ) :
    I ∩ D ⊆ (greedyAux I D n).1 ∪ (greedyAux I D n).2 := by
  induction n generalizing D with
  | zero => simp [greedyAux]
  | succ n ih =>
      rw [greedyAux]
      by_cases hstop : (r + 1) * D.card ≤ 2 * (Johnson.univ r).card
      · rw [dif_pos hstop]
        simp
      · rw [dif_neg hstop]
        let hD : D.Nonempty := by
          rw [← Finset.card_pos]
          by_contra hz
          have : D.card = 0 := Nat.eq_zero_of_not_pos hz
          exact hstop (by simp [this])
        let S := maxDegreeVertex D hD
        have hS : S ∈ D := maxDegreeVertex_mem D hD
        by_cases hSI : S ∈ I
        · rw [dif_pos hSI]
          intro T hT
          have hTI : T ∈ I := (Finset.mem_inter.mp hT).1
          have hTD : T ∈ D := (Finset.mem_inter.mp hT).2
          by_cases hTS : T = S
          · subst T
            exact Finset.mem_union.mpr
              (Or.inl (Finset.mem_insert_self _ _))
          · have hnotAdj : ¬Adjacent S T := hI hSI hTI
            have hTnew : T ∈ D \ closedNeighborhood D S := by
              apply Finset.mem_sdiff.mpr
              refine ⟨hTD, ?_⟩
              simp only [closedNeighborhood, Finset.mem_filter]
              exact fun h => (h.2.elim (fun hEq => hTS hEq) hnotAdj)
            have hrec := ih (D \ closedNeighborhood D S)
              (Finset.mem_inter.mpr ⟨hTI, hTnew⟩)
            simp only [Finset.mem_union, Finset.mem_insert] at hrec ⊢
            exact hrec.elim (fun h => Or.inl (Or.inr h)) Or.inr
        · rw [dif_neg hSI]
          intro T hT
          have hTI : T ∈ I := (Finset.mem_inter.mp hT).1
          have hTD : T ∈ D := (Finset.mem_inter.mp hT).2
          have hTS : T ≠ S := fun h => hSI (h ▸ hTI)
          have hTnew : T ∈ D.erase S := Finset.mem_erase.mpr ⟨hTS, hTD⟩
          exact ih (D.erase S) (Finset.mem_inter.mpr ⟨hTI, hTnew⟩)

theorem subset_greedyContainer_union {r : ℕ} {I : Family r}
    (hI : Independent I) :
    I ⊆ (greedyContainer I).1 ∪ (greedyContainer I).2 := by
  intro S hS
  exact inter_subset_greedyAux_union hI (Johnson.univ r)
    (Johnson.univ r).card (by simp [hS, Johnson.mem_univ])

/-- Every recorded vertex really belongs to the independent set being
encoded. -/
theorem greedyAux_fingerprint_subset {r : ℕ} (I D : Family r) (n : ℕ) :
    (greedyAux I D n).1 ⊆ I := by
  induction n generalizing D with
  | zero => simp [greedyAux]
  | succ n ih =>
      rw [greedyAux]
      by_cases hstop : (r + 1) * D.card ≤ 2 * (Johnson.univ r).card
      · rw [dif_pos hstop]
        simp
      · rw [dif_neg hstop]
        let hD : D.Nonempty := by
          rw [← Finset.card_pos]
          by_contra hz
          have : D.card = 0 := Nat.eq_zero_of_not_pos hz
          exact hstop (by simp [this])
        let S := maxDegreeVertex D hD
        by_cases hSI : S ∈ I
        · rw [dif_pos hSI]
          intro T hT
          simp only [Finset.mem_insert] at hT
          exact hT.elim (fun h => h ▸ hSI)
            (fun h => ih (D \ closedNeighborhood D S) h)
        · rw [dif_neg hSI]
          exact ih (D.erase S)

/-- Recorded vertices also belong to the family present at the beginning of
the run. -/
theorem greedyAux_fingerprint_subset_initial {r : ℕ} (I D : Family r)
    (n : ℕ) : (greedyAux I D n).1 ⊆ D := by
  induction n generalizing D with
  | zero => simp [greedyAux]
  | succ n ih =>
      rw [greedyAux]
      by_cases hstop : (r + 1) * D.card ≤ 2 * (Johnson.univ r).card
      · rw [dif_pos hstop]
        simp
      · rw [dif_neg hstop]
        let hD : D.Nonempty := by
          rw [← Finset.card_pos]
          by_contra hz
          have : D.card = 0 := Nat.eq_zero_of_not_pos hz
          exact hstop (by simp [this])
        let S := maxDegreeVertex D hD
        have hS : S ∈ D := maxDegreeVertex_mem D hD
        by_cases hSI : S ∈ I
        · rw [dif_pos hSI]
          intro T hT
          rcases Finset.mem_insert.mp hT with hTS | hT
          · exact hTS ▸ hS
          · exact (Finset.mem_sdiff.mp (ih (D \ closedNeighborhood D S) hT)).1
        · rw [dif_neg hSI]
          intro T hT
          exact Finset.mem_of_mem_erase (ih (D.erase S) hT)

/-- The logarithmic potential pays one unit for every recorded vertex. -/
theorem greedyAux_fingerprint_add_potential_le {r : ℕ} (hr : 1 ≤ r)
    (I D : Family r) (n : ℕ) :
    ((greedyAux I D n).1.card : ℝ) +
        containerPotential r (greedyAux I D n).2.card ≤
      containerPotential r D.card := by
  induction n generalizing D with
  | zero => simp [greedyAux]
  | succ n ih =>
      rw [greedyAux]
      by_cases hstop : (r + 1) * D.card ≤ 2 * (Johnson.univ r).card
      · rw [dif_pos hstop]
        simp
      · rw [dif_neg hstop]
        let hD : D.Nonempty := by
          rw [← Finset.card_pos]
          by_contra hz
          have : D.card = 0 := Nat.eq_zero_of_not_pos hz
          exact hstop (by simp [this])
        let S := maxDegreeVertex D hD
        have hS : S ∈ D := maxDegreeVertex_mem D hD
        by_cases hSI : S ∈ I
        · rw [dif_pos hSI]
          let D' := D \ closedNeighborhood D S
          let out := greedyAux I D' n
          have hSnotD' : S ∉ D' := by
            intro h
            exact (Finset.mem_sdiff.mp h).2 (by
              simp [closedNeighborhood, hS])
          have hSnotF : S ∉ out.1 := by
            intro h
            exact hSnotD' (greedyAux_fingerprint_subset_initial I D' n h)
          have hcard : (insert S out.1).card = out.1.card + 1 :=
            Finset.card_insert_of_notMem hSnotF
          have hrec := ih (D := D')
          have hstep := one_add_potential_after_closed_le hr D hD hstop
          change ((insert S out.1).card : ℝ) +
              containerPotential r out.2.card ≤ containerPotential r D.card
          rw [hcard]
          norm_num only [Nat.cast_add, Nat.cast_one]
          linarith
        · rw [dif_neg hSI]
          let D' := D.erase S
          have hrec := ih (D := D')
          have hmono : containerPotential r D'.card ≤
              containerPotential r D.card :=
            containerPotential_mono hr (Finset.card_erase_le)
          exact hrec.trans hmono

theorem greedyContainer_fingerprint_bound_real {r : ℕ} (hr : 1 ≤ r)
    (I : Family r) :
    ((greedyContainer I).1.card : ℝ) ≤
      (8 * ((Johnson.univ r).card : ℝ) / (r : ℝ) ^ 2) *
        Real.log (r + 1 : ℕ) := by
  have h := greedyAux_fingerprint_add_potential_le hr I (Johnson.univ r)
    (Johnson.univ r).card
  have hlow : containerPotential r 0 ≤
      containerPotential r (greedyContainer I).2.card :=
    containerPotential_mono hr (Nat.zero_le _)
  let N : ℕ := (Johnson.univ r).card
  have hNnat : 0 < N := by
    change 0 < (Johnson.univ r).card
    rw [Johnson.univ_card]
    exact Nat.choose_pos (by omega)
  have hn : (0 : ℝ) < N := by
    dsimp [N]
    exact_mod_cast hNnat
  have hr1 : (0 : ℝ) < (r + 1 : ℕ) := by positivity
  have htN : (N : ℝ) / (r + 1 : ℕ) ≤ N := by
    have hden : (1 : ℝ) ≤ (r + 1 : ℕ) := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le r)
    exact div_le_self hn.le hden
  have hmaxN : max (N : ℝ) ((N : ℝ) / (r + 1 : ℕ)) = N :=
    max_eq_left htN
  have hmaxt : max (0 : ℝ) ((N : ℝ) / (r + 1 : ℕ)) =
      (N : ℝ) / (r + 1 : ℕ) := max_eq_right (by positivity)
  have hlog : Real.log (N : ℝ) -
      Real.log ((N : ℝ) / (r + 1 : ℕ)) = Real.log (r + 1 : ℕ) := by
    rw [Real.log_div (ne_of_gt hn) (ne_of_gt hr1)]
    ring
  have htotal : ((greedyContainer I).1.card : ℝ) +
      containerPotential r 0 ≤ containerPotential r (Johnson.univ r).card := by
    change ((greedyContainer I).1.card : ℝ) +
      containerPotential r (greedyContainer I).2.card ≤
        containerPotential r (Johnson.univ r).card at h
    linarith
  dsimp [containerPotential] at htotal
  norm_num only [Nat.cast_zero] at htotal
  rw [hmaxN, hmaxt] at htotal
  change ((greedyContainer I).1.card : ℝ) ≤ _
  have hcoeff : 0 ≤ 8 * (N : ℝ) / (r : ℝ) ^ 2 := by positivity
  have hcastN : ((Johnson.univ r).card : ℝ) = N := rfl
  rw [hcastN]
  nlinarith [htotal, mul_le_mul_of_nonneg_left hlog.le hcoeff]

/-- The power-of-two ranks used in the finite sampling argument. -/
def sampleRank (m : ℕ) : ℕ := 2 ^ (5 * m)

noncomputable def fingerprintCap (m : ℕ) : ℕ :=
  let r := sampleRank m
  48 * m * (Johnson.univ r).card / r ^ 2

theorem log_sampleRank_succ_le (m : ℕ) (hm : 1 ≤ m) :
    Real.log (sampleRank m + 1 : ℕ) ≤ 6 * m := by
  have hr : 1 ≤ sampleRank m := by
    have : 0 < sampleRank m := by
      simp [sampleRank]
    omega
  have hleNat : sampleRank m + 1 ≤ 2 * sampleRank m := by omega
  have hpos1 : (0 : ℝ) < (sampleRank m + 1 : ℕ) := by positivity
  have hpos2 : (0 : ℝ) < (2 * sampleRank m : ℕ) := by positivity
  have hlogle : Real.log (sampleRank m + 1 : ℕ) ≤
      Real.log (2 * sampleRank m : ℕ) :=
    Real.strictMonoOn_log.monotoneOn hpos1 hpos2 (by exact_mod_cast hleNat)
  have hlogtwo : Real.log 2 < 1 := by
    exact Real.log_two_lt_d9.trans (by norm_num)
  calc
    Real.log (sampleRank m + 1 : ℕ) ≤
        Real.log (2 * sampleRank m : ℕ) := hlogle
    _ = Real.log 2 + Real.log (sampleRank m : ℕ) := by
      norm_num only [Nat.cast_mul, Nat.cast_ofNat]
      rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0)
        (by positivity : (sampleRank m : ℝ) ≠ 0)]
    _ = Real.log 2 + (5 * m) * Real.log 2 := by
      simp [sampleRank, Real.log_pow]
    _ = (5 * m + 1) * Real.log 2 := by ring
    _ ≤ (5 * m + 1) * 1 :=
      mul_le_mul_of_nonneg_left hlogtwo.le (by positivity)
    _ ≤ 6 * m := by
      norm_num only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      have hmreal : (1 : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith

theorem greedyContainer_fingerprint_card_le_cap (m : ℕ) (hm : 1 ≤ m)
    (I : Family (sampleRank m)) :
    (greedyContainer I).1.card ≤ fingerprintCap m := by
  let r := sampleRank m
  let N := (Johnson.univ r).card
  have hr : 1 ≤ r := by
    have : 0 < r := by
      dsimp [r, sampleRank]
      positivity
    omega
  have hb := greedyContainer_fingerprint_bound_real hr I
  have hlog := log_sampleRank_succ_le m hm
  have hN : (0 : ℝ) ≤ N := by positivity
  have hrr : (0 : ℝ) < (r : ℝ) ^ 2 := by positivity
  have hscaled : ((greedyContainer I).1.card : ℝ) * (r : ℝ) ^ 2 ≤
      (48 * m * N : ℕ) := by
    change ((greedyContainer I).1.card : ℝ) ≤
        (8 * (N : ℝ) / (r : ℝ) ^ 2) * Real.log (r + 1 : ℕ) at hb
    have hmul := mul_le_mul_of_nonneg_left hlog (by positivity :
      (0 : ℝ) ≤ 8 * (N : ℝ) / (r : ℝ) ^ 2)
    have hfinal : ((greedyContainer I).1.card : ℝ) ≤
        (48 * (m : ℝ) * (N : ℝ)) / (r : ℝ) ^ 2 := by
      calc
        ((greedyContainer I).1.card : ℝ) ≤
            (8 * (N : ℝ) / (r : ℝ) ^ 2) *
              Real.log (r + 1 : ℕ) := hb
        _ ≤ (8 * (N : ℝ) / (r : ℝ) ^ 2) * (6 * (m : ℝ)) := hmul
        _ = (48 * (m : ℝ) * (N : ℝ)) / (r : ℝ) ^ 2 := by ring
    norm_num only [Nat.cast_mul]
    exact (le_div_iff₀ hrr).1 hfinal
  have hscaledNat : (greedyContainer I).1.card * r ^ 2 ≤ 48 * m * N := by
    exact_mod_cast hscaled
  apply (Nat.le_div_iff_mul_le (by positivity : 0 < r ^ 2)).2
  simpa [fingerprintCap, r, N, Nat.mul_assoc] using hscaledNat

theorem div_three_pow_le_factorial (L : ℕ) (hL : 1 ≤ L) :
    ((L : ℝ) / 3) ^ L ≤ (L.factorial : ℝ) := by
  have hexp : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
  have hbase : (L : ℝ) / 3 ≤ (L : ℝ) / Real.exp 1 := by
    gcongr
  have hpows : ((L : ℝ) / 3) ^ L ≤
      ((L : ℝ) / Real.exp 1) ^ L := by
    gcongr
  have hsqrt : 1 ≤ Real.sqrt (2 * Real.pi * L) := by
    rw [Real.one_le_sqrt]
    have hpi := Real.pi_gt_three
    have hLreal : (1 : ℝ) ≤ L := by exact_mod_cast hL
    norm_num at hpi ⊢
    nlinarith [mul_le_mul_of_nonneg_left hLreal (le_of_lt Real.pi_pos)]
  calc
    ((L : ℝ) / 3) ^ L ≤ ((L : ℝ) / Real.exp 1) ^ L := hpows
    _ ≤ Real.sqrt (2 * Real.pi * L) *
        ((L : ℝ) / Real.exp 1) ^ L := by
      exact le_mul_of_one_le_left (by positivity) hsqrt
    _ ≤ (L.factorial : ℝ) := Stirling.le_factorial_stirling L

theorem choose_le_three_mul_div_pow (N L : ℕ) (hL : 1 ≤ L) :
    (N.choose L : ℝ) ≤ ((3 * N : ℝ) / L) ^ L := by
  have hfac := div_three_pow_le_factorial L hL
  have hfacpos : (0 : ℝ) < L.factorial := by positivity
  have hdivpos : (0 : ℝ) < ((L : ℝ) / 3) ^ L := by positivity
  calc
    (N.choose L : ℝ) ≤ (N : ℝ) ^ L / (L.factorial : ℝ) :=
      Nat.choose_le_pow_div L N
    _ ≤ (N : ℝ) ^ L / (((L : ℝ) / 3) ^ L) := by
      exact div_le_div_of_nonneg_left (by positivity) hdivpos hfac
    _ = ((3 * N : ℝ) / L) ^ L := by
      rw [← div_pow]
      congr 1
      field_simp

noncomputable def smallSubsets {α : Type*} [DecidableEq α]
    (s : Finset α) (L : ℕ) : Finset (Finset α) := by
  classical
  exact s.powerset.filter fun u => u.card ≤ L

theorem smallSubsets_eq_disjiUnion {α : Type*} [DecidableEq α]
    (s : Finset α) (L : ℕ) :
    smallSubsets s L =
      (Finset.range (L + 1)).disjiUnion (fun i => s.powersetCard i)
        (s.pairwise_disjoint_powersetCard.set_pairwise _) := by
  classical
  ext u
  simp [smallSubsets, Finset.mem_powersetCard, and_comm]

theorem smallSubsets_card_eq_sum_choose {α : Type*} [DecidableEq α]
    (s : Finset α) (L : ℕ) :
    (smallSubsets s L).card =
      ∑ i ∈ Finset.range (L + 1), s.card.choose i := by
  classical
  rw [smallSubsets_eq_disjiUnion]
  rw [Finset.card_disjiUnion]
  simp [Finset.card_powersetCard]

theorem choose_mono_right_of_le_half {i L N : ℕ} (hi : i ≤ L)
    (hhalf : L ≤ N / 2) : N.choose i ≤ N.choose L := by
  induction L with
  | zero =>
      have hi0 : i = 0 := by omega
      subst i
      exact le_rfl
  | succ L ih =>
      by_cases hEq : i = L + 1
      · subst i
        rfl
      · have hi' : i ≤ L := by omega
        exact (ih hi' (by omega)).trans
          (Nat.choose_le_succ_of_lt_half_left (by omega))

theorem one_add_le_two_pow (L : ℕ) : L + 1 ≤ 2 ^ L := by
  induction L with
  | zero => simp
  | succ L ih =>
      rw [pow_succ]
      omega

theorem smallSubsets_card_le_rank_pow {α : Type*} [DecidableEq α]
    (s : Finset α) (L r : ℕ) (hL : 1 ≤ L) (hr : 2 ≤ r)
    (hhalf : L ≤ s.card / 2) (hratio : 3 * s.card ≤ L * r ^ 2) :
    (smallSubsets s L).card ≤ r ^ (3 * L) := by
  let N := s.card
  have hsum : (smallSubsets s L).card ≤
      (L + 1) * N.choose L := by
    rw [smallSubsets_card_eq_sum_choose]
    calc
      (∑ i ∈ Finset.range (L + 1), N.choose i) ≤
          ∑ _i ∈ Finset.range (L + 1), N.choose L := by
        apply Finset.sum_le_sum
        intro i hi
        exact choose_mono_right_of_le_half (by simp at hi; omega) hhalf
      _ = (L + 1) * N.choose L := by simp [Nat.mul_comm]
  have hchooseReal := choose_le_three_mul_div_pow N L hL
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have hratioReal : (3 * N : ℝ) / L ≤ (r : ℝ) ^ 2 := by
    rw [div_le_iff₀ hLpos]
    exact_mod_cast (show 3 * N ≤ r ^ 2 * L by simpa [Nat.mul_comm] using hratio)
  have hchoosePowReal : (N.choose L : ℝ) ≤ ((r : ℝ) ^ 2) ^ L :=
    hchooseReal.trans (pow_le_pow_left₀ (by positivity) hratioReal L)
  have hchoosePow : N.choose L ≤ (r ^ 2) ^ L := by
    exact_mod_cast hchoosePowReal
  calc
    (smallSubsets s L).card ≤ (L + 1) * N.choose L := hsum
    _ ≤ (L + 1) * (r ^ 2) ^ L := Nat.mul_le_mul_left _ hchoosePow
    _ ≤ r ^ L * (r ^ 2) ^ L := by
      gcongr
      exact (one_add_le_two_pow L).trans
        (Nat.pow_le_pow_left (by omega) L)
    _ = r ^ (3 * L) := by ring

theorem ninetySix_mul_le_two_pow_ten_mul (m : ℕ) (hm : 1 ≤ m) :
    96 * m ≤ 2 ^ (10 * m) := by
  induction m with
  | zero => omega
  | succ m ih =>
      by_cases hm0 : m = 0
      · subst m
        norm_num
      · have hm1 : 1 ≤ m := by omega
        have hi := ih hm1
        rw [show 10 * (m + 1) = 10 * m + 10 by ring, pow_add]
        norm_num
        calc
          96 * (m + 1) ≤ 1024 * (96 * m) := by omega
          _ ≤ 1024 * 2 ^ (10 * m) := Nat.mul_le_mul_left 1024 hi
          _ = 2 ^ (10 * m) * 1024 := by omega

theorem fingerprintCap_pos (m : ℕ) (hm : 1 ≤ m) :
    1 ≤ fingerprintCap m := by
  let r := sampleRank m
  let N := (Johnson.univ r).card
  have hr : 1 ≤ r := by
    have : 0 < r := by
      dsimp [r, sampleRank]
      positivity
    omega
  have hB : 0 < r ^ 2 := pow_pos (by omega) _
  have hNB : r ^ 2 ≤ N := by simpa [N] using univ_card_ge_sq hr
  have hmain : r ^ 2 ≤ 48 * m * N := calc
    r ^ 2 ≤ N := hNB
    _ ≤ 48 * m * N := by
      exact Nat.le_mul_of_pos_left N (by omega)
  simpa [fingerprintCap, r, N] using
    ((Nat.le_div_iff_mul_le hB).2 (show 1 * r ^ 2 ≤ 48 * m * N by simpa using hmain))

theorem fingerprintCap_le_half_univ (m : ℕ) (hm : 1 ≤ m) :
    fingerprintCap m ≤ (Johnson.univ (sampleRank m)).card / 2 := by
  let r := sampleRank m
  let N := (Johnson.univ r).card
  let L := 48 * m * N / r ^ 2
  have hrpos : 0 < r := by
    dsimp [r, sampleRank]
    positivity
  have hB : 0 < r ^ 2 := pow_pos hrpos _
  have h96 : 96 * m ≤ r ^ 2 := by
    dsimp [r, sampleRank]
    rw [← pow_mul]
    simpa [show 5 * m * 2 = 10 * m by ring] using
      ninetySix_mul_le_two_pow_ten_mul m hm
  have hLB : L * r ^ 2 ≤ 48 * m * N := Nat.div_mul_le_self _ _
  have h2LB : (2 * L) * r ^ 2 ≤ (96 * m) * N := by
    nlinarith
  have hBN : (96 * m) * N ≤ (r ^ 2) * N :=
    Nat.mul_le_mul_right N h96
  have h2L : 2 * L ≤ N := by
    apply Nat.le_of_mul_le_mul_right (c := r ^ 2)
    · exact h2LB.trans (hBN.trans_eq (by ring))
    · exact hB
  apply (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).2
  simpa [fingerprintCap, r, N, L, Nat.mul_comm] using h2L

theorem fingerprintCap_ratio (m : ℕ) (hm : 1 ≤ m) :
    3 * (Johnson.univ (sampleRank m)).card ≤
      fingerprintCap m * (sampleRank m) ^ 2 := by
  let r := sampleRank m
  let N := (Johnson.univ r).card
  let L := 48 * m * N / r ^ 2
  have hrpos : 0 < r := by
    dsimp [r, sampleRank]
    positivity
  have hB : 0 < r ^ 2 := pow_pos hrpos _
  have hNB : r ^ 2 ≤ N := by
    simpa [N] using univ_card_ge_sq (show 1 ≤ r by omega)
  have hAupper : 48 * m * N < L * r ^ 2 + r ^ 2 := by
    simpa [L, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
      Nat.lt_div_mul_add (a := 48 * m * N) hB
  have hrhs : L * r ^ 2 + r ^ 2 ≤ L * r ^ 2 + N :=
    Nat.add_le_add_left hNB _
  have h48 : 48 * N ≤ 48 * m * N := by
    exact Nat.mul_le_mul_right N (by omega)
  have h47 : 47 * N < L * r ^ 2 := by omega
  have h3 : 3 * N ≤ L * r ^ 2 := by omega
  simpa [fingerprintCap, r, N, L] using h3

theorem smallFingerprints_card_bound (m : ℕ) (hm : 1 ≤ m) :
    (smallSubsets (Johnson.univ (sampleRank m)) (fingerprintCap m)).card ≤
      (sampleRank m) ^ (3 * fingerprintCap m) := by
  apply smallSubsets_card_le_rank_pow
  · exact fingerprintCap_pos m hm
  · have hexp : 1 ≤ 5 * m := by omega
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (5 * m) := Nat.pow_le_pow_right (by norm_num) hexp
  · exact fingerprintCap_le_half_univ m hm
  · exact fingerprintCap_ratio m hm

/-- The run only consults membership of vertices which are still available. -/
theorem greedyAux_congr_on {r : ℕ} {I J D : Family r} (n : ℕ)
    (hIJ : ∀ S ∈ D, (S ∈ I ↔ S ∈ J)) :
    greedyAux I D n = greedyAux J D n := by
  induction n generalizing D with
  | zero => simp [greedyAux]
  | succ n ih =>
      rw [greedyAux, greedyAux]
      by_cases hstop : (r + 1) * D.card ≤ 2 * (Johnson.univ r).card
      · rw [dif_pos hstop, dif_pos hstop]
      · rw [dif_neg hstop, dif_neg hstop]
        let hD : D.Nonempty := by
          rw [← Finset.card_pos]
          by_contra hz
          have : D.card = 0 := Nat.eq_zero_of_not_pos hz
          exact hstop (by simp [this])
        let S := maxDegreeVertex D hD
        have hS : S ∈ D := maxDegreeVertex_mem D hD
        have hmem := hIJ S hS
        by_cases hSI : S ∈ I
        · have hSJ : S ∈ J := hmem.mp hSI
          rw [dif_pos hSI, dif_pos hSJ]
          have hrec := ih (D := D \ closedNeighborhood D S) (fun T hT =>
            hIJ T (Finset.mem_sdiff.mp hT).1)
          rw [hrec]
        · have hSJ : S ∉ J := fun h => hSI (hmem.mpr h)
          rw [dif_neg hSI, dif_neg hSJ]
          exact ih (D := D.erase S) (fun T hT =>
            hIJ T (Finset.mem_of_mem_erase hT))

/-- Replaying the deterministic algorithm from its recorded fingerprint gives
the same output.  Thus a fingerprint determines the terminal container. -/
theorem greedyAux_replay_fingerprint {r : ℕ} (I D : Family r) (n : ℕ) :
    greedyAux (greedyAux I D n).1 D n = greedyAux I D n := by
  induction n generalizing D with
  | zero => simp [greedyAux]
  | succ n ih =>
      by_cases hstop : (r + 1) * D.card ≤ 2 * (Johnson.univ r).card
      · simp [greedyAux, hstop]
      · let hD : D.Nonempty := by
          rw [← Finset.card_pos]
          by_contra hz
          have : D.card = 0 := Nat.eq_zero_of_not_pos hz
          exact hstop (by simp [this])
        let S := maxDegreeVertex D hD
        have hS : S ∈ D := maxDegreeVertex_mem D hD
        by_cases hSI : S ∈ I
        · let D' := D \ closedNeighborhood D S
          let out := greedyAux I D' n
          have hSnot : S ∉ D' := by
            intro h
            have hn := (Finset.mem_sdiff.mp h).2
            apply hn
            simp [closedNeighborhood, hS]
          have hagree : ∀ T ∈ D',
              (T ∈ insert S out.1 ↔ T ∈ out.1) := by
            intro T hT
            constructor
            · intro hm
              rcases Finset.mem_insert.mp hm with hTS | hm
              · subst T
                exact (hSnot hT).elim
              · exact hm
            · exact Finset.mem_insert_of_mem
          have hcongr : greedyAux (insert S out.1) D' n =
              greedyAux out.1 D' n := greedyAux_congr_on n hagree
          have hrec : greedyAux out.1 D' n = out := by
            simpa [out] using ih (D := D')
          have hout : greedyAux I D (n + 1) = (insert S out.1, out.2) := by
            rw [greedyAux, dif_neg hstop]
            change (if _hSI : S ∈ I then (insert S out.1, out.2)
              else greedyAux I (D.erase S) n) = _
            rw [dif_pos hSI]
          rw [hout]
          rw [greedyAux, dif_neg hstop]
          change (if _hSF : S ∈ insert S out.1 then
              (insert S (greedyAux (insert S out.1) D' n).1,
                (greedyAux (insert S out.1) D' n).2)
            else greedyAux (insert S out.1) (D.erase S) n) =
              (insert S out.1, out.2)
          rw [dif_pos (Finset.mem_insert_self S out.1), hcongr, hrec]
        · let D' := D.erase S
          let out := greedyAux I D' n
          have hSout : S ∉ out.1 := by
            intro h
            exact hSI (greedyAux_fingerprint_subset I D' n h)
          have hrec : greedyAux out.1 D' n = out := by
            simpa [out] using ih (D := D')
          have hout : greedyAux I D (n + 1) = out := by
            rw [greedyAux, dif_neg hstop]
            change (if _hSI : S ∈ I then _ else out) = out
            rw [dif_neg hSI]
          rw [hout]
          rw [greedyAux, dif_neg hstop]
          change (if _hSF : S ∈ out.1 then _
            else greedyAux out.1 D' n) = out
          rw [dif_neg hSout, hrec]

theorem greedyContainer_replay_fingerprint {r : ℕ} (I : Family r) :
    greedyContainer (greedyContainer I).1 = greedyContainer I :=
  greedyAux_replay_fingerprint I (Johnson.univ r) (Johnson.univ r).card

noncomputable def replayContainer {r : ℕ} (F : Family r) : Family r := by
  classical
  exact F ∪ (greedyContainer F).2

theorem independent_subset_replayContainer {r : ℕ} {I : Family r}
    (hI : Independent I) :
    I ⊆ replayContainer (greedyContainer I).1 := by
  have hcover := subset_greedyContainer_union hI
  have hreplay := greedyContainer_replay_fingerprint I
  intro S hS
  have hm := hcover hS
  simpa [replayContainer, hreplay] using hm

theorem fortyEight_mul_le_two_mul_sampleRank (m : ℕ) (hm : 1 ≤ m) :
    48 * m ≤ 2 * sampleRank m := by
  induction m with
  | zero => omega
  | succ m ih =>
      by_cases hm0 : m = 0
      · subst m
        norm_num [sampleRank]
      · have hm1 : 1 ≤ m := by omega
        have hi := ih hm1
        rw [sampleRank, show 5 * (m + 1) = 5 * m + 5 by ring, pow_add]
        norm_num
        calc
          48 * (m + 1) ≤ 32 * (48 * m) := by omega
          _ ≤ 32 * (2 * 2 ^ (5 * m)) := Nat.mul_le_mul_left 32 hi
          _ = 2 * (2 ^ (5 * m) * 32) := by ring

theorem fingerprintCap_mul_rank_le (m : ℕ) (hm : 1 ≤ m) :
    fingerprintCap m * sampleRank m ≤
      2 * (Johnson.univ (sampleRank m)).card := by
  let r := sampleRank m
  let N := (Johnson.univ r).card
  have hr : 0 < r := by
    dsimp [r, sampleRank]
    positivity
  have h48 := fortyEight_mul_le_two_mul_sampleRank m hm
  have hdiv : fingerprintCap m * r ^ 2 ≤ 48 * m * N := by
    exact Nat.div_mul_le_self _ _
  have hscaled : (fingerprintCap m * r) * r ≤ (2 * N) * r := by
    calc
      (fingerprintCap m * r) * r = fingerprintCap m * r ^ 2 := by ring
      _ ≤ 48 * m * N := hdiv
      _ ≤ (2 * r) * N := Nat.mul_le_mul_right N h48
      _ = (2 * N) * r := by ring
  have := Nat.le_of_mul_le_mul_right hscaled hr
  simpa [r, N] using this

theorem replayContainer_scaled_card_le (m : ℕ) (hm : 1 ≤ m)
    {F : Family (sampleRank m)} (hF : F.card ≤ fingerprintCap m) :
    sampleRank m * (replayContainer F).card ≤
      4 * (Johnson.univ (sampleRank m)).card := by
  let r := sampleRank m
  let N := (Johnson.univ r).card
  have hterminal := greedyContainer_terminal_small F
  have hterm : r * (greedyContainer F).2.card ≤ 2 * N := by
    calc
      r * (greedyContainer F).2.card ≤
          (r + 1) * (greedyContainer F).2.card :=
        Nat.mul_le_mul_right _ (Nat.le_succ r)
      _ ≤ 2 * N := by simpa [N] using hterminal
  have hfinger : r * F.card ≤ 2 * N := by
    calc
      r * F.card ≤ r * fingerprintCap m := Nat.mul_le_mul_left r hF
      _ = fingerprintCap m * r := Nat.mul_comm _ _
      _ ≤ 2 * N := by
        simpa [r, N] using fingerprintCap_mul_rank_le m hm
  have hcard : (replayContainer F).card ≤ F.card + (greedyContainer F).2.card := by
    simpa [replayContainer] using Finset.card_union_le F (greedyContainer F).2
  calc
    sampleRank m * (replayContainer F).card ≤
        r * (F.card + (greedyContainer F).2.card) := by
      simpa [r] using Nat.mul_le_mul_left r hcard
    _ = r * F.card + r * (greedyContainer F).2.card := by ring
    _ ≤ 2 * N + 2 * N := Nat.add_le_add hfinger hterm
    _ = 4 * (Johnson.univ (sampleRank m)).card := by simp [N]; ring

def sampleAlphabet (m : ℕ) : ℕ := 2 ^ (8 * m)

instance sampleAlphabet_neZero (m : ℕ) : NeZero (sampleAlphabet m) :=
  ⟨by simp [sampleAlphabet]⟩

noncomputable def retainedFamily (m : ℕ)
    (ω : Vertex (sampleRank m) → Fin (sampleAlphabet m)) :
    Family (sampleRank m) := by
  classical
  exact (Johnson.univ (sampleRank m)).filter fun S => ω S = 0

noncomputable def zeroOnAssignments {V : Type*} [Fintype V] [DecidableEq V]
    (Q : ℕ) [NeZero Q] (T : Finset V) : Finset (V → Fin Q) := by
  classical
  exact Finset.univ.filter fun ω => ∀ v ∈ T, ω v = 0

noncomputable def zeroOnEquiv {V : Type*} [Fintype V] [DecidableEq V]
    (Q : ℕ) [NeZero Q] (T : Finset V) :
    {ω : V → Fin Q // ∀ v ∈ T, ω v = 0} ≃
      ({v : V // v ∉ T} → Fin Q) where
  toFun ω v := ω.1 v.1
  invFun g := ⟨fun v => if hv : v ∈ T then 0 else g ⟨v, hv⟩, by
    intro v hv
    simp [hv]⟩
  left_inv ω := by
    apply Subtype.ext
    funext v
    by_cases hv : v ∈ T
    · simp [hv, ω.2 v hv]
    · simp [hv]
  right_inv g := by
    funext v
    simp [v.2]

theorem zeroOnAssignments_card {V : Type*} [Fintype V] [DecidableEq V]
    (Q : ℕ) [NeZero Q] (T : Finset V) :
    (zeroOnAssignments Q T).card = Q ^ (Fintype.card V - T.card) := by
  classical
  have hleft : (zeroOnAssignments Q T).card =
      Fintype.card {ω : V → Fin Q // ∀ v ∈ T, ω v = 0} := by
    rw [Fintype.card_subtype]
    simp [zeroOnAssignments]
  rw [hleft, Fintype.card_congr (zeroOnEquiv Q T), Fintype.card_fun,
    Fintype.card_fin]
  congr 1
  rw [Fintype.card_subtype_compl]
  have hmem : Fintype.card {v : V // v ∈ T} = T.card := by
    rw [Fintype.card_of_subtype T]
    simp
  rw [hmem]

theorem mem_retainedFamily_iff {m : ℕ}
    {ω : Vertex (sampleRank m) → Fin (sampleAlphabet m)}
    {S : Vertex (sampleRank m)} :
    S ∈ retainedFamily m ω ↔ ω S = 0 := by
  simp [retainedFamily, Johnson.mem_univ]

theorem sum_retainedFamily_card (m : ℕ) (hm : 1 ≤ m) :
    ∑ ω : Vertex (sampleRank m) → Fin (sampleAlphabet m),
        (retainedFamily m ω).card =
      (Johnson.univ (sampleRank m)).card *
        (sampleAlphabet m) ^
          ((Johnson.univ (sampleRank m)).card - 1) := by
  classical
  let V := Vertex (sampleRank m)
  let U : Finset V := Johnson.univ (sampleRank m)
  let Q := sampleAlphabet m
  have hQ : 0 < Q := by simp [Q, sampleAlphabet]
  letI : NeZero Q := ⟨Nat.ne_of_gt hQ⟩
  have hcard (ω : V → Fin Q) :
      (retainedFamily m ω).card =
        ∑ S ∈ U, if ω S = 0 then 1 else 0 := by
    dsimp [U, Q]
    rw [Finset.sum_boole]
    rfl
  simp_rw [hcard]
  rw [Finset.sum_comm]
  calc
    (∑ S ∈ U, ∑ ω : V → Fin Q, if ω S = 0 then 1 else 0) =
        ∑ _S ∈ U, Q ^ (Fintype.card V - 1) := by
      apply Finset.sum_congr rfl
      intro S hS
      have hz := zeroOnAssignments_card Q {S}
      have hz' : (zeroOnAssignments Q {S}).card =
          Q ^ (Fintype.card V - 1) := by simpa using hz
      rw [← hz']
      simp [zeroOnAssignments, Finset.sum_boole]
    _ = U.card * Q ^ (Fintype.card V - 1) := by simp
    _ = (Johnson.univ (sampleRank m)).card *
        (sampleAlphabet m) ^
          ((Johnson.univ (sampleRank m)).card - 1) := by
      simp [U, Q, V, Johnson.univ_card]

noncomputable def badForContainer (m : ℕ)
    (C : Family (sampleRank m)) (t : ℕ) :
    Finset (Vertex (sampleRank m) → Fin (sampleAlphabet m)) := by
  classical
  exact Finset.univ.filter fun ω =>
    t ≤ (retainedFamily m ω ∩ C).card

theorem badForContainer_card_le (m : ℕ) (hm : 1 ≤ m)
    (C : Family (sampleRank m)) (t : ℕ) :
    (badForContainer m C t).card ≤
      C.card.choose t * (sampleAlphabet m) ^
        ((Johnson.univ (sampleRank m)).card - t) := by
  classical
  let V := Vertex (sampleRank m)
  let Q := sampleAlphabet m
  let U : Finset V := Johnson.univ (sampleRank m)
  have hQ : 0 < Q := by simp [Q, sampleAlphabet]
  letI : NeZero Q := ⟨Nat.ne_of_gt hQ⟩
  let cover : Finset (V → Fin Q) :=
    (C.powersetCard t).biUnion fun T => zeroOnAssignments Q T
  have hsubset : badForContainer m C t ⊆ cover := by
    intro ω hω
    have hbad : t ≤ (retainedFamily m ω ∩ C).card := by
      simpa [badForContainer] using (Finset.mem_filter.mp hω).2
    obtain ⟨T, hTsub, hTcard⟩ :=
      Finset.exists_subset_card_eq hbad
    have hTC : T ⊆ C := fun S hS =>
      (Finset.mem_inter.mp (hTsub hS)).2
    have hTW : T ⊆ retainedFamily m ω := fun S hS =>
      (Finset.mem_inter.mp (hTsub hS)).1
    apply Finset.mem_biUnion.mpr
    refine ⟨T, Finset.mem_powersetCard.mpr ⟨hTC, hTcard⟩, ?_⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    intro S hS
    exact mem_retainedFamily_iff.mp (hTW hS)
  calc
    (badForContainer m C t).card ≤ cover.card := Finset.card_le_card hsubset
    _ ≤ ∑ T ∈ C.powersetCard t, (zeroOnAssignments Q T).card :=
      Finset.card_biUnion_le
    _ = ∑ _T ∈ C.powersetCard t,
        Q ^ (Fintype.card V - t) := by
      apply Finset.sum_congr rfl
      intro T hT
      rw [zeroOnAssignments_card Q T]
      congr 2
      exact (Finset.mem_powersetCard.mp hT).2
    _ = C.card.choose t * Q ^ (Fintype.card V - t) := by simp
    _ = C.card.choose t * (sampleAlphabet m) ^
        ((Johnson.univ (sampleRank m)).card - t) := by
      simp [Q, V, Johnson.univ_card]

noncomputable def independenceThreshold (m : ℕ) : ℕ := 16 * fingerprintCap m

theorem choose_le_rank_pow {C t r : ℕ} (ht : 1 ≤ t)
    (hscaled : 3 * C ≤ t * r) : C.choose t ≤ r ^ t := by
  have hbound := choose_le_three_mul_div_pow C t ht
  have htpos : (0 : ℝ) < t := by exact_mod_cast ht
  have hbase : (3 * C : ℝ) / t ≤ r := by
    rw [div_le_iff₀ htpos]
    exact_mod_cast (show 3 * C ≤ r * t by simpa [Nat.mul_comm] using hscaled)
  have : (C.choose t : ℝ) ≤ (r : ℝ) ^ t :=
    hbound.trans (pow_le_pow_left₀ (by positivity) hbase t)
  exact_mod_cast this

theorem replayContainer_choose_threshold_le (m : ℕ) (hm : 1 ≤ m)
    {F : Family (sampleRank m)} (hF : F.card ≤ fingerprintCap m) :
    (replayContainer F).card.choose (independenceThreshold m) ≤
      (sampleRank m) ^ (independenceThreshold m) := by
  apply choose_le_rank_pow
  · have hL := fingerprintCap_pos m hm
    simp [independenceThreshold]
    omega
  · have hC := replayContainer_scaled_card_le m hm hF
    have hratio := fingerprintCap_ratio m hm
    dsimp [independenceThreshold]
    have hmul : 3 * (replayContainer F).card * sampleRank m ≤
        (16 * fingerprintCap m * sampleRank m) * sampleRank m := by
      calc
        3 * (replayContainer F).card * sampleRank m ≤
          3 * (4 * (Johnson.univ (sampleRank m)).card) := by
          simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
            Nat.mul_le_mul_left 3 hC
        _ ≤ 16 * (fingerprintCap m * (sampleRank m) ^ 2) := by
          nlinarith
        _ = (16 * fingerprintCap m * sampleRank m) * sampleRank m := by ring
    apply Nat.le_of_mul_le_mul_right (c := sampleRank m)
    · simpa [Nat.mul_assoc] using hmul
    · simp [sampleRank]

noncomputable def allBadAssignments (m : ℕ) :
    Finset (Vertex (sampleRank m) → Fin (sampleAlphabet m)) := by
  classical
  exact (smallSubsets (Johnson.univ (sampleRank m)) (fingerprintCap m)).biUnion
    fun F => badForContainer m (replayContainer F) (independenceThreshold m)

theorem allBadAssignments_card_le (m : ℕ) (hm : 1 ≤ m)
    (htN : independenceThreshold m ≤
      (Johnson.univ (sampleRank m)).card) :
    (allBadAssignments m).card ≤
      (sampleRank m) ^
          (3 * fingerprintCap m + independenceThreshold m) *
        (sampleAlphabet m) ^
          ((Johnson.univ (sampleRank m)).card - independenceThreshold m) := by
  classical
  let Fs := smallSubsets (Johnson.univ (sampleRank m)) (fingerprintCap m)
  let t := independenceThreshold m
  let r := sampleRank m
  let Q := sampleAlphabet m
  let N := (Johnson.univ r).card
  have hB := smallFingerprints_card_bound m hm
  have hfixed (F : Family r) (hF : F ∈ Fs) :
      (badForContainer m (replayContainer F) t).card ≤
        r ^ t * Q ^ (N - t) := by
    have hFcard : F.card ≤ fingerprintCap m := by
      simpa [Fs, smallSubsets] using (Finset.mem_filter.mp hF).2
    calc
      (badForContainer m (replayContainer F) t).card ≤
          (replayContainer F).card.choose t * Q ^ (N - t) := by
        simpa [t, Q, N, r] using
          badForContainer_card_le m hm (replayContainer F) t
      _ ≤ r ^ t * Q ^ (N - t) := by
        gcongr
        simpa [r, t] using replayContainer_choose_threshold_le m hm hFcard
  calc
    (allBadAssignments m).card ≤
        ∑ F ∈ Fs, (badForContainer m (replayContainer F) t).card := by
      simpa [allBadAssignments, Fs, t] using
        (Finset.card_biUnion_le :
          ((Fs.biUnion fun F => badForContainer m (replayContainer F) t).card ≤ _))
    _ ≤ ∑ _F ∈ Fs, r ^ t * Q ^ (N - t) := by
      exact Finset.sum_le_sum fun F hF => hfixed F hF
    _ = Fs.card * (r ^ t * Q ^ (N - t)) := by simp
    _ ≤ r ^ (3 * fingerprintCap m) *
        (r ^ t * Q ^ (N - t)) := by
      exact Nat.mul_le_mul_right _ (by simpa [Fs, r] using hB)
    _ = (sampleRank m) ^
          (3 * fingerprintCap m + independenceThreshold m) *
        (sampleAlphabet m) ^
          ((Johnson.univ (sampleRank m)).card - independenceThreshold m) := by
      simp [r, t, Q, N, pow_add]
      ring

theorem finset_eq_of_both_sdiff_eq {α : Type*} [DecidableEq α]
    {S U V : Finset α} (hrem : S \ U = S \ V)
    (hadd : U \ S = V \ S) : U = V := by
  ext x
  by_cases hxS : x ∈ S
  · have hU : x ∈ U ↔ x ∉ S \ U := by simp [hxS]
    have hV : x ∈ V ↔ x ∉ S \ V := by simp [hxS]
    rw [hU, hV, hrem]
  · have hU : x ∈ U ↔ x ∈ U \ S := by simp [hxS]
    have hV : x ∈ V ↔ x ∈ V \ S := by simp [hxS]
    rw [hU, hV, hadd]

/-- The Johnson neighborhood of a vertex is a rook graph: two of its
vertices are adjacent only if they use the same removed coordinate or the
same added coordinate. -/
theorem adjacent_neighbors_share_coordinate {r : ℕ}
    {S T U : Vertex r} (hST : Adjacent S T)
    (hSU : Adjacent S U) (hTU : Adjacent T U) :
    S.1 \ T.1 = S.1 \ U.1 ∨ T.1 \ S.1 = U.1 \ S.1 := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hST.1
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hST.2
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hSU.1
  obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hSU.2
  by_contra h
  push_neg at h
  have hac : a ≠ c := by
    intro heq
    apply h.1
    calc
      S.1 \ T.1 = {a} := ha
      _ = {c} := by simp [heq]
      _ = S.1 \ U.1 := hc.symm
  have hbd : b ≠ d := by
    intro heq
    apply h.2
    calc
      T.1 \ S.1 = {b} := hb
      _ = {d} := by simp [heq]
      _ = U.1 \ S.1 := hd.symm
  have haMem : a ∈ S.1 \ T.1 := by rw [ha]; simp
  have hbMem : b ∈ T.1 \ S.1 := by rw [hb]; simp
  have hcMem : c ∈ S.1 \ U.1 := by rw [hc]; simp
  have hdMem : d ∈ U.1 \ S.1 := by rw [hd]; simp
  have hcT : c ∈ T.1 := by
    have hcS : c ∈ S.1 := (Finset.mem_sdiff.mp hcMem).1
    by_contra hcnot
    have : c ∈ S.1 \ T.1 := Finset.mem_sdiff.mpr ⟨hcS, hcnot⟩
    have : c = a := by simpa [ha] using this
    exact hac this.symm
  have hbnotU : b ∉ U.1 := by
    intro hbU
    have hbnotS : b ∉ S.1 := (Finset.mem_sdiff.mp hbMem).2
    have : b ∈ U.1 \ S.1 := Finset.mem_sdiff.mpr ⟨hbU, hbnotS⟩
    have : b = d := by simpa [hd] using this
    exact hbd this
  have hcDiff : c ∈ T.1 \ U.1 :=
    Finset.mem_sdiff.mpr ⟨hcT, (Finset.mem_sdiff.mp hcMem).2⟩
  have hbDiff : b ∈ T.1 \ U.1 :=
    Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hbMem).1, hbnotU⟩
  have hcb : c ≠ b := by
    intro hcb
    subst b
    exact (Finset.mem_sdiff.mp hbMem).2 (Finset.mem_sdiff.mp hcMem).1
  have htwo : 2 ≤ (T.1 \ U.1).card := by
    have hsub : {c, b} ⊆ T.1 \ U.1 := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hcDiff
      · exact hbDiff
    have hcB : ({c, b} : Finset _).card = 2 := by simp [hcb]
    calc
      2 = ({c, b} : Finset _).card := hcB.symm
      _ ≤ (T.1 \ U.1).card := Finset.card_le_card hsub
  rw [hTU.1] at htwo
  omega

noncomputable def sameRemovedNeighbors {r : ℕ} (S T : Vertex r) :
    Family r := by
  classical
  exact (Johnson.univ r).filter fun U =>
    Adjacent S U ∧ S.1 \ T.1 = S.1 \ U.1

noncomputable def sameAddedNeighbors {r : ℕ} (S T : Vertex r) :
    Family r := by
  classical
  exact (Johnson.univ r).filter fun U =>
    Adjacent S U ∧ T.1 \ S.1 = U.1 \ S.1

noncomputable def commonNeighbors {r : ℕ} (S T : Vertex r) :
    Family r := by
  classical
  exact (Johnson.univ r).filter fun U => Adjacent S U ∧ Adjacent T U

theorem sameRemovedNeighbors_card_le {r : ℕ} (S T : Vertex r) :
    (sameRemovedNeighbors S T).card ≤ r := by
  classical
  let ground : Finset (Fin (2 * r)) := Finset.univ
  let targets := (ground \ S.1).powersetCard 1
  have hmap : Set.MapsTo (fun U : Vertex r => U.1 \ S.1)
      (sameRemovedNeighbors S T : Set (Vertex r)) (targets : Set _) := by
    intro U hU
    have hAdj : Adjacent S U := (Finset.mem_filter.mp hU).2.1
    apply Finset.mem_powersetCard.mpr
    refine ⟨?_, hAdj.2⟩
    intro x hx
    have hx' := Finset.mem_sdiff.mp hx
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx'.2⟩
  have hinj : Set.InjOn (fun U : Vertex r => U.1 \ S.1)
      (sameRemovedNeighbors S T : Set (Vertex r)) := by
    intro U hU V hV hEq
    apply Subtype.ext
    apply finset_eq_of_both_sdiff_eq
    · exact ((Finset.mem_filter.mp hU).2.2).symm.trans
        (Finset.mem_filter.mp hV).2.2
    · exact hEq
  have hcard := Finset.card_le_card_of_injOn
    (fun U : Vertex r => U.1 \ S.1) hmap hinj
  have hground : S.1 ⊆ ground := Finset.subset_univ _
  have htarget : targets.card = r := by
    rw [Finset.card_powersetCard]
    have hdiff : (ground \ S.1).card = r := by
      rw [Finset.card_sdiff_of_subset hground]
      simp only [ground, Finset.card_univ, Fintype.card_fin, S.2]
      omega
    rw [hdiff]
    simp
  simpa [htarget] using hcard

theorem sameAddedNeighbors_card_le {r : ℕ} (S T : Vertex r) :
    (sameAddedNeighbors S T).card ≤ r := by
  classical
  let targets := S.1.powersetCard 1
  have hmap : Set.MapsTo (fun U : Vertex r => S.1 \ U.1)
      (sameAddedNeighbors S T : Set (Vertex r)) (targets : Set _) := by
    intro U hU
    have hAdj : Adjacent S U := (Finset.mem_filter.mp hU).2.1
    exact Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset, hAdj.1⟩
  have hinj : Set.InjOn (fun U : Vertex r => S.1 \ U.1)
      (sameAddedNeighbors S T : Set (Vertex r)) := by
    intro U hU V hV hEq
    apply Subtype.ext
    apply finset_eq_of_both_sdiff_eq hEq
    exact ((Finset.mem_filter.mp hU).2.2).symm.trans
      (Finset.mem_filter.mp hV).2.2
  have hcard := Finset.card_le_card_of_injOn
    (fun U : Vertex r => S.1 \ U.1) hmap hinj
  have htarget : targets.card = r := by
    rw [Finset.card_powersetCard, S.2]
    simp
  simpa [htarget] using hcard

theorem commonNeighbors_card_le {r : ℕ} {S T : Vertex r}
    (hST : Adjacent S T) : (commonNeighbors S T).card ≤ 2 * r := by
  classical
  have hsub : commonNeighbors S T ⊆
      sameRemovedNeighbors S T ∪ sameAddedNeighbors S T := by
    intro U hU
    have h := (Finset.mem_filter.mp hU).2
    rcases adjacent_neighbors_share_coordinate hST h.1 h.2 with hrem | hadd
    · exact Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Johnson.mem_univ U, h.1, hrem⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Johnson.mem_univ U, h.1, hadd⟩)
  calc
    (commonNeighbors S T).card ≤
        (sameRemovedNeighbors S T ∪ sameAddedNeighbors S T).card :=
      Finset.card_le_card hsub
    _ ≤ (sameRemovedNeighbors S T).card +
        (sameAddedNeighbors S T).card := Finset.card_union_le _ _
    _ ≤ r + r := Nat.add_le_add
      (sameRemovedNeighbors_card_le S T) (sameAddedNeighbors_card_le S T)
    _ = 2 * r := by omega

theorem degree_univ_le_sq {r : ℕ} (S : Vertex r) :
    degree (Johnson.univ r) S ≤ r ^ 2 := by
  classical
  let ground : Finset (Fin (2 * r)) := Finset.univ
  let left := S.1.powersetCard 1
  let right := (ground \ S.1).powersetCard 1
  let targets := left ×ˢ right
  let neigh : Family r := (Johnson.univ r).filter fun U => Adjacent S U
  have hmap : Set.MapsTo
      (fun U : Vertex r => (S.1 \ U.1, U.1 \ S.1))
      (neigh : Set (Vertex r)) (targets : Set _) := by
    intro U hU
    have hAdj : Adjacent S U := (Finset.mem_filter.mp hU).2
    apply Finset.mem_product.mpr
    constructor
    · exact Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset, hAdj.1⟩
    · apply Finset.mem_powersetCard.mpr
      refine ⟨?_, hAdj.2⟩
      intro x hx
      have hx' := Finset.mem_sdiff.mp hx
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx'.2⟩
  have hinj : Set.InjOn
      (fun U : Vertex r => (S.1 \ U.1, U.1 \ S.1))
      (neigh : Set (Vertex r)) := by
    intro U hU V hV hEq
    apply Subtype.ext
    exact finset_eq_of_both_sdiff_eq (congrArg Prod.fst hEq)
      (congrArg Prod.snd hEq)
  have hcard := Finset.card_le_card_of_injOn
    (fun U : Vertex r => (S.1 \ U.1, U.1 \ S.1)) hmap hinj
  have hground : S.1 ⊆ ground := Finset.subset_univ _
  have hleft : left.card = r := by
    simp [left, S.2]
  have hright : right.card = r := by
    rw [Finset.card_powersetCard]
    have hdiff : (ground \ S.1).card = r := by
      rw [Finset.card_sdiff_of_subset hground]
      simp only [ground, Finset.card_univ, Fintype.card_fin, S.2]
      omega
    simp [hdiff]
  have htargets : targets.card = r ^ 2 := by
    simp [targets, hleft, hright, pow_two]
  change neigh.card ≤ r ^ 2
  simpa [htargets] using hcard

/-- Number of ordered triples spanning a Johnson triangle inside `F`. -/
noncomputable def orderedTriangleCount {r : ℕ} (F : Family r) : ℕ :=
  ∑ S ∈ F, ∑ T ∈ F,
    if Adjacent S T then
      (F.filter fun U => Adjacent S U ∧ Adjacent T U).card
    else 0

theorem orderedTriangleCount_univ_le (r : ℕ) :
    orderedTriangleCount (Johnson.univ r) ≤
      2 * (Johnson.univ r).card * r ^ 3 := by
  classical
  have hinner (S T : Vertex r) :
      (if Adjacent S T then
        ((Johnson.univ r).filter fun U =>
          Adjacent S U ∧ Adjacent T U).card else 0) ≤
        if Adjacent S T then 2 * r else 0 := by
    by_cases hST : Adjacent S T
    · simp only [hST, if_true]
      simpa [commonNeighbors] using commonNeighbors_card_le hST
    · simp [hST]
  calc
    orderedTriangleCount (Johnson.univ r) ≤
        ∑ S ∈ Johnson.univ r, ∑ T ∈ Johnson.univ r,
          if Adjacent S T then 2 * r else 0 := by
      apply Finset.sum_le_sum
      intro S hS
      apply Finset.sum_le_sum
      intro T hT
      exact hinner S T
    _ = ∑ S ∈ Johnson.univ r,
        degree (Johnson.univ r) S * (2 * r) := by
      apply Finset.sum_congr rfl
      intro S hS
      rw [degree_eq_sum]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro T hT
      by_cases hST : Adjacent S T <;> simp [hST]
    _ ≤ ∑ _S ∈ Johnson.univ r, r ^ 2 * (2 * r) := by
      exact Finset.sum_le_sum fun S hS =>
        Nat.mul_le_mul_right (2 * r) (degree_univ_le_sq S)
    _ = 2 * (Johnson.univ r).card * r ^ 3 := by
      simp
      ring

theorem orderedTriangleCount_eq_tripleSum {r : ℕ} (F : Family r) :
    orderedTriangleCount F =
      ∑ S ∈ F, ∑ T ∈ F, ∑ U ∈ F,
        if Adjacent S T ∧ Adjacent S U ∧ Adjacent T U then 1 else 0 := by
  classical
  unfold orderedTriangleCount
  apply Finset.sum_congr rfl
  intro S hS
  apply Finset.sum_congr rfl
  intro T hT
  by_cases hST : Adjacent S T
  · rw [if_pos hST]
    simp [Finset.sum_boole, hST, and_assoc]
  · rw [if_neg hST]
    simp [hST]

theorem orderedTriangleCount_retained_eq (m : ℕ)
    (ω : Vertex (sampleRank m) → Fin (sampleAlphabet m)) :
    orderedTriangleCount (retainedFamily m ω) =
      ∑ S ∈ Johnson.univ (sampleRank m),
      ∑ T ∈ Johnson.univ (sampleRank m),
      ∑ U ∈ Johnson.univ (sampleRank m),
        if Adjacent S T ∧ Adjacent S U ∧ Adjacent T U ∧
            ω S = 0 ∧ ω T = 0 ∧ ω U = 0 then 1 else 0 := by
  classical
  rw [orderedTriangleCount_eq_tripleSum]
  simp only [retainedFamily, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro S hS
  by_cases hωS : ω S = 0
  · simp only [hωS, if_true]
    apply Finset.sum_congr rfl
    intro T hT
    by_cases hωT : ω T = 0
    · simp only [hωT, if_true]
      apply Finset.sum_congr rfl
      intro U hU
      by_cases hωU : ω U = 0 <;> simp [hωS, hωT, hωU, and_assoc]
    · simp [hωS, hωT]
  · simp [hωS]

theorem sum_orderedTriangleCount_retained (m : ℕ) (hm : 1 ≤ m) :
    ∑ ω : Vertex (sampleRank m) → Fin (sampleAlphabet m),
        orderedTriangleCount (retainedFamily m ω) =
      orderedTriangleCount (Johnson.univ (sampleRank m)) *
        (sampleAlphabet m) ^
          ((Johnson.univ (sampleRank m)).card - 3) := by
  classical
  let V := Vertex (sampleRank m)
  let U : Finset V := Johnson.univ (sampleRank m)
  let Q := sampleAlphabet m
  let N := U.card
  have hQ : 0 < Q := by simp [Q, sampleAlphabet]
  letI : NeZero Q := ⟨Nat.ne_of_gt hQ⟩
  simp_rw [orderedTriangleCount_retained_eq]
  calc
    (∑ ω : V → Fin Q, ∑ S ∈ U, ∑ T ∈ U, ∑ W ∈ U,
        if Adjacent S T ∧ Adjacent S W ∧ Adjacent T W ∧
            ω S = 0 ∧ ω T = 0 ∧ ω W = 0 then 1 else 0) =
      ∑ S ∈ U, ∑ T ∈ U, ∑ W ∈ U, ∑ ω : V → Fin Q,
        if Adjacent S T ∧ Adjacent S W ∧ Adjacent T W ∧
            ω S = 0 ∧ ω T = 0 ∧ ω W = 0 then 1 else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro S hS
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro T hT
      rw [Finset.sum_comm]
    _ = ∑ S ∈ U, ∑ T ∈ U, ∑ W ∈ U,
        if Adjacent S T ∧ Adjacent S W ∧ Adjacent T W then
          Q ^ (N - 3) else 0 := by
      apply Finset.sum_congr rfl
      intro S hS
      apply Finset.sum_congr rfl
      intro T hT
      apply Finset.sum_congr rfl
      intro W hW
      by_cases htri : Adjacent S T ∧ Adjacent S W ∧ Adjacent T W
      · rw [if_pos htri]
        have hST : S ≠ T := ne_of_adjacent htri.1
        have hSW : S ≠ W := ne_of_adjacent htri.2.1
        have hTW : T ≠ W := ne_of_adjacent htri.2.2
        have hz := zeroOnAssignments_card Q {S, T, W}
        have hz' : (zeroOnAssignments Q {S, T, W}).card =
            Q ^ (N - 3) := by
          simpa [N, U, hST, hSW, hTW] using hz
        rw [← hz']
        simp [zeroOnAssignments, Finset.sum_boole, htri, hST, hSW, hTW,
          N, U]
      · rw [if_neg htri]
        apply Finset.sum_eq_zero
        intro ω hω
        rw [if_neg]
        intro hall
        exact htri ⟨hall.1, hall.2.1, hall.2.2.1⟩
    _ = orderedTriangleCount U * Q ^ (N - 3) := by
      rw [orderedTriangleCount_eq_tripleSum]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro S hS
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro T hT
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro W hW
      by_cases htri : Adjacent S T ∧ Adjacent S W ∧ Adjacent T W <;>
        simp [htri]
    _ = orderedTriangleCount (Johnson.univ (sampleRank m)) *
        (sampleAlphabet m) ^
          ((Johnson.univ (sampleRank m)).card - 3) := by
      simp [U, Q, N]

noncomputable def triangleVertices {r : ℕ} (F : Family r) : Family r := by
  classical
  exact F.filter fun S => ∃ T ∈ F, ∃ U ∈ F,
    Adjacent S T ∧ Adjacent S U ∧ Adjacent T U

noncomputable def pruneTriangles {r : ℕ} (F : Family r) : Family r := by
  classical
  exact F \ triangleVertices F

theorem triangleVertices_card_le_orderedTriangleCount {r : ℕ}
    (F : Family r) :
    (triangleVertices F).card ≤ orderedTriangleCount F := by
  classical
  have hpoint (S : Vertex r) (hS : S ∈ F) :
      (if ∃ T ∈ F, ∃ U ∈ F,
          Adjacent S T ∧ Adjacent S U ∧ Adjacent T U then 1 else 0) ≤
        ∑ T ∈ F, if Adjacent S T then
          (F.filter fun U => Adjacent S U ∧ Adjacent T U).card else 0 := by
    by_cases h : ∃ T ∈ F, ∃ U ∈ F,
        Adjacent S T ∧ Adjacent S U ∧ Adjacent T U
    · simp only [h, if_true]
      obtain ⟨T, hTF, U, hUF, hST, hSU, hTU⟩ := h
      have hterm : 1 ≤
          (if Adjacent S T then
            (F.filter fun W => Adjacent S W ∧ Adjacent T W).card else 0) := by
        rw [if_pos hST]
        exact Finset.card_pos.mpr ⟨U,
          Finset.mem_filter.mpr ⟨hUF, hSU, hTU⟩⟩
      have hsum := Finset.single_le_sum
        (s := F)
        (f := fun T => if Adjacent S T then
          (F.filter fun U => Adjacent S U ∧ Adjacent T U).card else 0)
        (fun _ _ => Nat.zero_le _) hTF
      exact hterm.trans hsum
    · rw [if_neg h]
      exact Nat.zero_le _
  calc
    (triangleVertices F).card =
        ∑ S ∈ F, if ∃ T ∈ F, ∃ U ∈ F,
          Adjacent S T ∧ Adjacent S U ∧ Adjacent T U then 1 else 0 := by
      simp [triangleVertices, Finset.sum_boole]
    _ ≤ ∑ S ∈ F, ∑ T ∈ F, if Adjacent S T then
          (F.filter fun U => Adjacent S U ∧ Adjacent T U).card else 0 := by
      exact Finset.sum_le_sum fun S hS => hpoint S hS
    _ = orderedTriangleCount F := rfl

theorem pruneTriangles_triangleFree {r : ℕ} (F : Family r) :
    TriangleFree (pruneTriangles F) := by
  intro S T U hS hT hU htri
  have hSF : S ∈ F := (Finset.mem_sdiff.mp hS).1
  have hTF : T ∈ F := (Finset.mem_sdiff.mp hT).1
  have hUF : U ∈ F := (Finset.mem_sdiff.mp hU).1
  have hSnot : S ∉ triangleVertices F := (Finset.mem_sdiff.mp hS).2
  apply hSnot
  apply Finset.mem_filter.mpr
  refine ⟨hSF, T, hTF, U, hUF, htri.1, ?_, htri.2.1⟩
  exact adjacent_symm htri.2.2

theorem card_le_prune_add_triangleCount {r : ℕ} (F : Family r) :
    F.card ≤ (pruneTriangles F).card + orderedTriangleCount F := by
  have hsub : triangleVertices F ⊆ F := Finset.filter_subset _ _
  have hcard : (pruneTriangles F).card + (triangleVertices F).card = F.card := by
    rw [pruneTriangles, Finset.card_sdiff_add_card]
    rw [Finset.union_eq_left.mpr hsub]
  have htri := triangleVertices_card_le_orderedTriangleCount F
  omega

theorem independent_card_lt_threshold_of_not_bad (m : ℕ) (hm : 1 ≤ m)
    {ω : Vertex (sampleRank m) → Fin (sampleAlphabet m)}
    (hgood : ω ∉ allBadAssignments m)
    {I : Family (sampleRank m)} (hI : Independent I)
    (hIW : I ⊆ retainedFamily m ω) :
    I.card < independenceThreshold m := by
  by_contra hnot
  have htI : independenceThreshold m ≤ I.card := by omega
  let F := (greedyContainer I).1
  have hFcard : F.card ≤ fingerprintCap m := by
    simpa [F] using greedyContainer_fingerprint_card_le_cap m hm I
  have hFsmall : F ∈
      smallSubsets (Johnson.univ (sampleRank m)) (fingerprintCap m) := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr ?_, hFcard⟩
    exact fun S hS => Johnson.mem_univ S
  have hIC : I ⊆ replayContainer F := by
    simpa [F] using independent_subset_replayContainer hI
  have hbadC : ω ∈ badForContainer m (replayContainer F)
      (independenceThreshold m) := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    apply htI.trans
    apply Finset.card_le_card
    intro S hS
    exact Finset.mem_inter.mpr ⟨hIW hS, hIC hS⟩
  apply hgood
  apply Finset.mem_biUnion.mpr
  exact ⟨F, hFsmall, hbadC⟩

theorem prune_independent_card_lt_threshold (m : ℕ) (hm : 1 ≤ m)
    {ω : Vertex (sampleRank m) → Fin (sampleAlphabet m)}
    (hgood : ω ∉ allBadAssignments m)
    {I : Family (sampleRank m)} (hI : Independent I)
    (hIF : I ⊆ pruneTriangles (retainedFamily m ω)) :
    I.card < independenceThreshold m := by
  apply independent_card_lt_threshold_of_not_bad m hm hgood hI
  exact hIF.trans Finset.sdiff_subset

theorem not_finiteColorable_of_small_independent {r k t : ℕ}
    {F : Family r} (hsize : k * t < F.card)
    (halpha : ∀ {I : Family r}, Independent I → I ⊆ F → I.card ≤ t) :
    ¬FiniteColorable F k := by
  classical
  rintro ⟨c, hc⟩
  have hpigeon : Fintype.card (Fin k) * t <
      Fintype.card {S : Vertex r // S ∈ F} := by
    simpa using hsize
  obtain ⟨y, hy⟩ :=
    Fintype.exists_lt_card_fiber_of_mul_lt_card (f := c) hpigeon
  let fiber : Finset {S : Vertex r // S ∈ F} :=
    Finset.univ.filter fun S => c S = y
  let emb : {S : Vertex r // S ∈ F} ↪ Vertex r :=
    ⟨Subtype.val, Subtype.val_injective⟩
  let I : Family r := fiber.map emb
  have hIfiber : I.card = fiber.card := by
    simp [I]
  have hIlarge : t < I.card := by
    rw [hIfiber]
    simpa [fiber] using hy
  have hIF : I ⊆ F := by
    intro S hS
    obtain ⟨X, hX, rfl⟩ := Finset.mem_map.mp hS
    exact X.2
  have hIind : Independent I := by
    intro S T hS hT hST
    obtain ⟨X, hX, hXS⟩ := Finset.mem_map.mp hS
    obtain ⟨Y, hY, hYT⟩ := Finset.mem_map.mp hT
    have hXcolor : c X = y := (Finset.mem_filter.mp hX).2
    have hYcolor : c Y = y := (Finset.mem_filter.mp hY).2
    subst S
    subst T
    apply hc (S := X) (T := Y)
    · exact hST
    · rw [hXcolor, hYcolor]
  exact (not_lt_of_ge (halpha hIind hIF)) hIlarge

theorem prune_not_colorable_of_size (m k : ℕ) (hm : 1 ≤ m)
    {ω : Vertex (sampleRank m) → Fin (sampleAlphabet m)}
    (hgood : ω ∉ allBadAssignments m)
    (hsize : k * independenceThreshold m <
      (pruneTriangles (retainedFamily m ω)).card) :
    ¬FiniteColorable (pruneTriangles (retainedFamily m ω)) k := by
  apply not_finiteColorable_of_small_independent hsize
  intro I hI hIF
  exact (prune_independent_card_lt_threshold m hm hgood hI hIF).le

theorem exists_good_large_prune_of_numeric (m k : ℕ) (hm : 1 ≤ m)
    (hnumeric :
      orderedTriangleCount (Johnson.univ (sampleRank m)) *
          (sampleAlphabet m) ^
            ((Johnson.univ (sampleRank m)).card - 3) +
        k * independenceThreshold m *
          (sampleAlphabet m) ^
            (Johnson.univ (sampleRank m)).card +
        (Johnson.univ (sampleRank m)).card *
          (allBadAssignments m).card <
        (Johnson.univ (sampleRank m)).card *
          (sampleAlphabet m) ^
            ((Johnson.univ (sampleRank m)).card - 1)) :
    ∃ ω : Vertex (sampleRank m) → Fin (sampleAlphabet m),
      ω ∉ allBadAssignments m ∧
      k * independenceThreshold m <
        (pruneTriangles (retainedFamily m ω)).card := by
  classical
  by_contra hnot
  push_neg at hnot
  let V := Vertex (sampleRank m)
  let Q := sampleAlphabet m
  let N := (Johnson.univ (sampleRank m)).card
  have hWsub (ω : V → Fin Q) :
      retainedFamily m ω ⊆ Johnson.univ (sampleRank m) :=
    Finset.filter_subset _ _
  have hpoint (ω : V → Fin Q) :
      (retainedFamily m ω).card ≤
        orderedTriangleCount (retainedFamily m ω) +
          k * independenceThreshold m +
          if ω ∈ allBadAssignments m then N else 0 := by
    by_cases hbad : ω ∈ allBadAssignments m
    · have hcard := Finset.card_le_card (hWsub ω)
      simp only [hbad, if_true]
      omega
    · have hprune : (pruneTriangles (retainedFamily m ω)).card ≤
          k * independenceThreshold m := by
        exact hnot ω hbad
      have hcard := card_le_prune_add_triangleCount (retainedFamily m ω)
      simp only [hbad, if_false, add_zero]
      omega
  have hsumPoint :
      (∑ ω : V → Fin Q, (retainedFamily m ω).card) ≤
        ∑ ω : V → Fin Q,
          (orderedTriangleCount (retainedFamily m ω) +
            k * independenceThreshold m +
            if ω ∈ allBadAssignments m then N else 0) :=
    Finset.sum_le_sum fun ω _ => hpoint ω
  have hbadSum :
      (∑ ω : V → Fin Q,
        if ω ∈ allBadAssignments m then N else 0) =
        N * (allBadAssignments m).card := by
    calc
      (∑ ω : V → Fin Q,
        if ω ∈ allBadAssignments m then N else 0) =
          ∑ ω ∈ allBadAssignments m, N := by
        simp [Finset.sum_filter]
      _ = N * (allBadAssignments m).card := by simp [Nat.mul_comm]
  have hOmega : Fintype.card (V → Fin Q) = Q ^ N := by
    simp [V, Q, N, Johnson.univ_card]
  have hupper :
      (∑ ω : V → Fin Q,
        (orderedTriangleCount (retainedFamily m ω) +
          k * independenceThreshold m +
          if ω ∈ allBadAssignments m then N else 0)) =
      orderedTriangleCount (Johnson.univ (sampleRank m)) *
          Q ^ (N - 3) +
        k * independenceThreshold m * Q ^ N +
        N * (allBadAssignments m).card := by
    simp_rw [Finset.sum_add_distrib]
    rw [sum_orderedTriangleCount_retained m hm, hbadSum]
    simp [hOmega, Q, N, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
  have hlower := sum_retainedFamily_card m hm
  rw [hupper] at hsumPoint
  rw [hlower] at hsumPoint
  exact (Nat.not_lt_of_ge hsumPoint) (by simpa [Q, N] using hnumeric)

theorem fifteenThirtySix_mul_le_two_pow_ten_mul (m : ℕ) (hm : 2 ≤ m) :
    1536 * m ≤ 2 ^ (10 * m) := by
  induction m with
  | zero => omega
  | succ m ih =>
      by_cases hm1 : m = 1
      · subst m
        norm_num
      · have hm2 : 2 ≤ m := by omega
        have hi := ih hm2
        rw [show 10 * (m + 1) = 10 * m + 10 by ring, pow_add]
        norm_num
        calc
          1536 * (m + 1) ≤ 1024 * (1536 * m) := by omega
          _ ≤ 1024 * 2 ^ (10 * m) := Nat.mul_le_mul_left 1024 hi
          _ = 2 ^ (10 * m) * 1024 := by omega

theorem independenceThreshold_le_half_univ (m : ℕ) (hm : 2 ≤ m) :
    2 * independenceThreshold m ≤
      (Johnson.univ (sampleRank m)).card := by
  let r := sampleRank m
  let N := (Johnson.univ r).card
  let L := fingerprintCap m
  let t := independenceThreshold m
  have hr : 0 < r := by
    dsimp [r, sampleRank]
    positivity
  have hB : 0 < r ^ 2 := pow_pos hr _
  have hLscaled : L * r ^ 2 ≤ 48 * m * N := by
    exact Nat.div_mul_le_self _ _
  have htscaled : (2 * t) * r ^ 2 ≤ (1536 * m) * N := by
    dsimp [t, independenceThreshold]
    nlinarith
  have hexp : 1536 * m ≤ r ^ 2 := by
    dsimp [r, sampleRank]
    rw [← pow_mul]
    simpa [show 5 * m * 2 = 10 * m by ring] using
      fifteenThirtySix_mul_le_two_pow_ten_mul m hm
  have hmul : (2 * t) * r ^ 2 ≤ N * r ^ 2 :=
    htscaled.trans <| (Nat.mul_le_mul_right N hexp).trans_eq (by ring)
  have hcancel := Nat.le_of_mul_le_mul_right hmul hB
  simpa [t, r, N] using hcancel

theorem self_sq_le_two_pow_two_mul (m : ℕ) : m ^ 2 ≤ 2 ^ (2 * m) := by
  have h : m ≤ 2 ^ m := (Nat.le_succ m).trans (one_add_le_two_pow m)
  calc
    m ^ 2 ≤ (2 ^ m) ^ 2 := Nat.pow_le_pow_left h 2
    _ = 2 ^ (2 * m) := by
      rw [show 2 * m = m * 2 by omega, pow_mul]

theorem sum_three_lt_of_four_mul_le {a b c total : ℕ}
    (htotal : 0 < total) (ha : 4 * a ≤ total)
    (hb : 4 * b ≤ total) (hc : 4 * c ≤ total) :
    a + b + c < total := by
  omega

set_option maxHeartbeats 4000000 in
theorem sampling_numeric (k : ℕ) :
    let m := 3072 * k + 3
    orderedTriangleCount (Johnson.univ (sampleRank m)) *
          (sampleAlphabet m) ^
            ((Johnson.univ (sampleRank m)).card - 3) +
        k * independenceThreshold m *
          (sampleAlphabet m) ^
            (Johnson.univ (sampleRank m)).card +
        (Johnson.univ (sampleRank m)).card *
          (allBadAssignments m).card <
        (Johnson.univ (sampleRank m)).card *
          (sampleAlphabet m) ^
            ((Johnson.univ (sampleRank m)).card - 1) := by
  let m := 3072 * k + 3
  let r := sampleRank m
  let Q := sampleAlphabet m
  let N := (Johnson.univ r).card
  let L := fingerprintCap m
  let t := independenceThreshold m
  have hm1 : 1 ≤ m := by omega
  have hm2 : 2 ≤ m := by omega
  have hm3 : 3 ≤ m := by omega
  have hr : 0 < r := by
    dsimp [r, sampleRank]
    positivity
  have hQ : 0 < Q := by
    dsimp [Q, sampleAlphabet]
    positivity
  have hN : 0 < N := by
    change 0 < (Johnson.univ r).card
    rw [Johnson.univ_card]
    exact Nat.choose_pos (by omega)
  have hN3 : 3 ≤ N := by
    have hsq := univ_card_ge_sq (r := r) (show 1 ≤ r by omega)
    have : 3 ≤ r ^ 2 := by
      have : 2 ≤ r := by
        dsimp [r, sampleRank]
        calc
          2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (5 * m) := Nat.pow_le_pow_right (by norm_num) (by omega)
      nlinarith
    omega
  have htpos : 1 ≤ t := by
    have hLpos := fingerprintCap_pos m hm1
    simp [t, independenceThreshold]
    omega
  have htN : t ≤ N := by
    have hhalf : 2 * t ≤ N := by
      simpa [t, N, r] using independenceThreshold_le_half_univ m hm2
    omega
  have hT := orderedTriangleCount_univ_le r
  have hbad := allBadAssignments_card_le m hm1 (by simpa [t, N, r] using htN)
  have hLscaled : L * r ^ 2 ≤ 48 * m * N := by
    exact Nat.div_mul_le_self _ _
  have htscaled : t * r ^ 2 ≤ 768 * m * N := by
    dsimp [t, independenceThreshold]
    nlinarith
  have hkpow : 3072 * k * m ≤ 2 ^ (2 * m) := by
    have hkm : 3072 * k ≤ m := by dsimp [m]; omega
    calc
      3072 * k * m ≤ m * m := Nat.mul_le_mul_right m hkm
      _ = m ^ 2 := by ring
      _ ≤ 2 ^ (2 * m) := self_sq_le_two_pow_two_mul m
  have hcolorScale : 3072 * k * m * Q ≤ r ^ 2 := by
    calc
      3072 * k * m * Q ≤ 2 ^ (2 * m) * Q :=
        Nat.mul_le_mul_right Q hkpow
      _ = r ^ 2 := by
        dsimp [Q, sampleAlphabet, r, sampleRank]
        rw [← pow_add, ← pow_mul]
        congr 1
        ring
  have hkt : 4 * k * t * Q ≤ N := by
    apply Nat.le_of_mul_le_mul_right (c := r ^ 2)
    · calc
        (4 * k * t * Q) * r ^ 2 =
            (4 * k * Q) * (t * r ^ 2) := by ring
        _ ≤ (4 * k * Q) * (768 * m * N) :=
          Nat.mul_le_mul_left (4 * k * Q) htscaled
        _ = (3072 * k * m * Q) * N := by ring
        _ ≤ (r ^ 2) * N := Nat.mul_le_mul_right N hcolorScale
        _ = N * r ^ 2 := by ring
    · positivity
  have htriScale : 8 * r ^ 3 ≤ Q ^ 2 := by
    have hexp : 3 + 15 * m ≤ 16 * m := by omega
    calc
      8 * r ^ 3 = 2 ^ (3 + 15 * m) := by
        dsimp [r, sampleRank]
        change 2 ^ 3 * (2 ^ (5 * m)) ^ 3 = _
        rw [← pow_mul, ← pow_add]
        congr 1
        ring
      _ ≤ 2 ^ (16 * m) := Nat.pow_le_pow_right (by norm_num) hexp
      _ = Q ^ 2 := by
        dsimp [Q, sampleAlphabet]
        rw [← pow_mul]
        congr 1
        ring
  have hbadExp : 2 + 5 * m * (3 * L + t) ≤ 8 * m * (t - 1) := by
    have hLpos : 1 ≤ L := fingerprintCap_pos m hm1
    have htEq : t = 16 * L := rfl
    rw [htEq]
    have hML : 2 ≤ m * L :=
      (show 2 ≤ 3 * 1 by norm_num).trans
        (Nat.mul_le_mul hm3 hLpos)
    have hleft : 2 + 5 * m * (3 * L + 16 * L) ≤ 120 * m * L := by
      calc
        2 + 5 * m * (3 * L + 16 * L) = 2 + 95 * (m * L) := by ring
        _ ≤ 120 * (m * L) := by omega
        _ = 120 * m * L := by ring
    have hsub : 15 * L ≤ 16 * L - 1 := by omega
    exact hleft.trans (by
      calc
        120 * m * L = (8 * m) * (15 * L) := by ring
        _ ≤ (8 * m) * (16 * L - 1) := Nat.mul_le_mul_left _ hsub)
  have hbadScale : 4 * r ^ (3 * L + t) ≤ Q ^ (t - 1) := by
    calc
      4 * r ^ (3 * L + t) = 2 ^ (2 + 5 * m * (3 * L + t)) := by
        dsimp [r, sampleRank]
        change 2 ^ 2 * (2 ^ (5 * m)) ^ (3 * L + t) = _
        rw [← pow_mul, ← pow_add]
      _ ≤ 2 ^ (8 * m * (t - 1)) :=
        Nat.pow_le_pow_right (by norm_num) hbadExp
      _ = Q ^ (t - 1) := by
        dsimp [Q, sampleAlphabet]
        rw [← pow_mul]
  let total := N * Q ^ (N - 1)
  let triTerm := orderedTriangleCount (Johnson.univ r) * Q ^ (N - 3)
  let colorTerm := k * t * Q ^ N
  let badTerm := N * (allBadAssignments m).card
  have htriQuarter : 4 * triTerm ≤ total := by
    calc
      4 * triTerm ≤ 4 * (2 * N * r ^ 3 * Q ^ (N - 3)) := by
        dsimp [triTerm]
        gcongr
      _ = N * Q ^ (N - 3) * (8 * r ^ 3) := by ring
      _ ≤ N * Q ^ (N - 3) * Q ^ 2 :=
        Nat.mul_le_mul_left (N * Q ^ (N - 3)) htriScale
      _ = total := by
        dsimp [total]
        calc
          N * Q ^ (N - 3) * Q ^ 2 =
              N * (Q ^ (N - 3) * Q ^ 2) := by ring
          _ = N * Q ^ ((N - 3) + 2) := by rw [pow_add]
          _ = N * Q ^ (N - 1) :=
            congrArg (fun e : ℕ => N * Q ^ e) (by omega)
  have hcolorQuarter : 4 * colorTerm ≤ total := by
    have hpowN : Q ^ N = Q * Q ^ (N - 1) := by
      calc
        Q ^ N = Q ^ (1 + (N - 1)) :=
          congrArg (fun e : ℕ => Q ^ e) (by omega)
        _ = Q * Q ^ (N - 1) := by rw [pow_add, pow_one]
    calc
      4 * colorTerm = (4 * k * t * Q) * Q ^ (N - 1) := by
        dsimp [colorTerm]
        rw [hpowN]
        ring
      _ ≤ N * Q ^ (N - 1) := Nat.mul_le_mul_right _ hkt
      _ = total := rfl
  have hbadQuarter : 4 * badTerm ≤ total := by
    calc
      4 * badTerm ≤ 4 * (N *
          (r ^ (3 * L + t) * Q ^ (N - t))) := by
        dsimp [badTerm]
        gcongr
      _ = N * (4 * r ^ (3 * L + t)) * Q ^ (N - t) := by ring
      _ ≤ N * Q ^ (t - 1) * Q ^ (N - t) :=
        Nat.mul_le_mul_right (Q ^ (N - t))
          (Nat.mul_le_mul_left N hbadScale)
      _ = total := by
        dsimp [total]
        calc
          N * Q ^ (t - 1) * Q ^ (N - t) =
              N * (Q ^ (t - 1) * Q ^ (N - t)) := by ring
          _ = N * Q ^ ((t - 1) + (N - t)) := by rw [pow_add]
          _ = N * Q ^ (N - 1) :=
            congrArg (fun e : ℕ => N * Q ^ e) (by omega)
  have htotal : 0 < total := by
    dsimp [total]
    exact Nat.mul_pos hN (pow_pos hQ _)
  change triTerm + colorTerm + badTerm < total
  exact sum_three_lt_of_four_mul_le htotal htriQuarter hcolorQuarter hbadQuarter

theorem greedyContainer_fingerprint_subset {r : ℕ} (I : Family r) :
    (greedyContainer I).1 ⊆ I :=
  greedyAux_fingerprint_subset I (Johnson.univ r) (Johnson.univ r).card

theorem greedyContainer_fingerprint_independent {r : ℕ} {I : Family r}
    (hI : Independent I) : Independent (greedyContainer I).1 := by
  intro S T hS hT
  exact hI (greedyContainer_fingerprint_subset I hS)
    (greedyContainer_fingerprint_subset I hT)

/-- Existence of a connected, triangle-free induced Johnson family which cannot
be colored with `k` colors. -/
def SeedExists (k : ℕ) : Prop :=
  ∃ r : ℕ, ∃ F : Family r,
    Connected F ∧ TriangleFree F ∧ ¬FiniteColorable F k

/-- Any triangle-free non-`k`-colorable induced Johnson family contains a seed:
pass to a connected component which remains non-`k`-colorable. -/
theorem seed_of_triangleFree_notColorable {k r : ℕ} {F : Family r}
    (htriangle : TriangleFree F) (hcolor : ¬FiniteColorable F k) : SeedExists k := by
  obtain ⟨G, hGF, hconnected, hGcolor⟩ :=
    Johnson.exists_connected_noncolorable_subfamily F hcolor
  exact ⟨r, G, hconnected, Johnson.triangleFree_mono hGF htriangle, hGcolor⟩

/-- The exact unconnected finite-family statement that suffices for the desired
connected seed theorem. -/
def SparseJohnsonFamilyExists : Prop :=
  ∀ k : ℕ, ∃ r : ℕ, ∃ F : Family r,
    TriangleFree F ∧ ¬FiniteColorable F k

/-- Finite triangle-free induced Johnson graphs have unbounded chromatic
number.  This is the fully quantified output of the deterministic-container
and finite-sampling argument above. -/
theorem sparseJohnsonFamilyExists : SparseJohnsonFamilyExists := by
  intro k
  let m := 3072 * k + 3
  have hm : 1 ≤ m := by omega
  have hnumeric := sampling_numeric k
  obtain ⟨ω, hgood, hlarge⟩ :=
    exists_good_large_prune_of_numeric m k hm (by
      simpa [m] using hnumeric)
  let F := pruneTriangles (retainedFamily m ω)
  refine ⟨sampleRank m, F, pruneTriangles_triangleFree _, ?_⟩
  exact prune_not_colorable_of_size m k hm hgood hlarge

theorem seeds_of_sparseJohnsonFamilyExists
    (h : SparseJohnsonFamilyExists) : ∀ k : ℕ, SeedExists k := by
  intro k
  obtain ⟨r, F, htriangle, hcolor⟩ := h k
  exact seed_of_triangleFree_notColorable htriangle hcolor

theorem seedExists_all (k : ℕ) : SeedExists k :=
  seeds_of_sparseJohnsonFamilyExists sparseJohnsonFamilyExists k

end Erdos130.SeedGraphs
