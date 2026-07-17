import Erdos130.Consequences
import Erdos130.Placement
import Mathlib.Tactic.Ring

/-!
# Bridge from the generic-placement coordinates to the main statement

`Erdos130.Placement` deliberately develops its polynomial calculation with
small local coordinate definitions.  This file proves that those definitions
are the actual Euclidean squared distance and the actual line/circle
determinants used by `Erdos130.Definitions`.
-/

namespace Erdos130.Placement

noncomputable section

theorem sqDist_eq_main (p q : Point) :
    Placement.sqDist p q = Erdos130.sqDist p q := by
  simp [Placement.sqDist, normSq, sub, Erdos130.sqDist]

theorem colDet_eq_main (p q r : Point) :
    colDet p q r = Erdos130.CollinearDet p q r := by
  simp [colDet, cross, sub, Erdos130.CollinearDet]

theorem circleDet_eq_main (p q r s : Point) :
    circleDet p q r s = -Erdos130.ConcyclicDet p q r s := by
  simp [circleDet, normSq, cross, sub, Erdos130.ConcyclicDet]
  ring

theorem fullGeneralPosition_iff_main (S : Set Point) :
    Placement.FullGeneralPosition S ↔ Erdos130.FullGeneralPosition S := by
  constructor
  · intro h
    constructor
    · intro p q r hp hq hr hdistinct hcol
      exact h.1 p hp q hq r hr hdistinct.1 hdistinct.2.1 hdistinct.2.2
        (by simpa [Erdos130.Collinear, colDet_eq_main] using hcol)
    · intro p q r s hp hq hr hs hdistinct hcircle
      exact h.2 p hp q hq r hr s hs
        hdistinct.1 hdistinct.2.1 hdistinct.2.2.1
        hdistinct.2.2.2.1 hdistinct.2.2.2.2.1 hdistinct.2.2.2.2.2
        (by simpa [Erdos130.Concyclic, circleDet_eq_main] using hcircle)
  · rintro ⟨hcol, hcircle⟩
    constructor
    · intro p hp q hq r hr hpq hpr hqr hzero
      exact hcol hp hq hr ⟨hpq, hpr, hqr⟩
        (by simpa [Erdos130.Collinear, colDet_eq_main] using hzero)
    · intro p hp q hq r hr s hs hpq hpr hps hqr hqs hrs hzero
      exact hcircle hp hq hr hs ⟨hpq, hpr, hps, hqr, hqs, hrs⟩
        (by simpa [Erdos130.Concyclic, circleDet_eq_main] using hzero)

private theorem sqDist_nonneg (p q : Point) : 0 ≤ Erdos130.sqDist p q := by
  simp [Erdos130.sqDist]
  positivity

theorem integerDistanceAdj_iff_sqDist {p q : Point} :
    Erdos130.IntegerDistanceAdj p q ↔
      p ≠ q ∧ ∃ n : ℕ, 0 < n ∧ Erdos130.sqDist p q = (n : ℝ) ^ 2 := by
  constructor
  · rintro ⟨hpq, n, hn, hdist⟩
    refine ⟨hpq, n, hn, ?_⟩
    have hsqrt_nonneg : 0 ≤ Real.sqrt (Erdos130.sqDist p q) := Real.sqrt_nonneg _
    have hnreal : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have := congrArg (fun x : ℝ => x ^ 2) hdist
    dsimp [Erdos130.euclideanDist] at this
    simpa [Real.sq_sqrt (sqDist_nonneg p q)] using this
  · rintro ⟨hpq, n, hn, hsq⟩
    refine ⟨hpq, n, hn, ?_⟩
    rw [Erdos130.euclideanDist, hsq, Real.sqrt_sq_eq_abs]
    exact abs_of_nonneg (Nat.cast_nonneg n)

theorem positiveIntegerDistance_iff_main {p q : Point} :
    PositiveIntegerDistance p q ↔
      p ≠ q ∧ Erdos130.IntegerDistanceAdj p q := by
  constructor
  · rintro ⟨n, hn, hsq⟩
    have hpq : p ≠ q := by
      intro hpq
      subst q
      simp [Placement.sqDist, normSq, sub] at hsq
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
      exact hn0 (sq_eq_zero_iff.mp hsq.symm)
    refine ⟨hpq, (integerDistanceAdj_iff_sqDist).2 ⟨hpq, n, hn, ?_⟩⟩
    simpa [sqDist_eq_main] using hsq
  · rintro ⟨hpq, hadj⟩
    obtain ⟨_, n, hn, hsq⟩ := (integerDistanceAdj_iff_sqDist).1 hadj
    exact ⟨n, hn, by simpa [sqDist_eq_main] using hsq⟩

theorem crossNonintegral_no_main_edge {P C : Set Point} {t : Point}
    (h : CrossNonintegral P C t) :
    ∀ p ∈ P, ∀ c ∈ C, ¬Erdos130.IntegerDistanceAdj p (translate t c) := by
  intro p hp c hc hadj
  obtain ⟨_, n, _hn, hsq⟩ := (integerDistanceAdj_iff_sqDist).1 hadj
  exact h p hp c hc n (by simpa [sqDist_eq_main] using hsq)

end

end Erdos130.Placement
