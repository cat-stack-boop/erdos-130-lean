import Erdos130.PlacementBridge
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Clearing denominators in a finite rational-distance configuration

The finite geometric construction first produces rational edge lengths and
rational nonsquare squared lengths at nonedges.  This file proves, without any
geometric shortcut, that one common positive integral dilation makes exactly
the edges integral while every nonedge remains nonintegral.
-/

namespace Erdos130.Scaling

open scoped BigOperators

noncomputable section

def dilate (d : ℕ) (p : Erdos130.Point) : Erdos130.Point :=
  ((d : ℝ) * p.1, (d : ℝ) * p.2)

theorem sqDist_dilate (d : ℕ) (p q : Erdos130.Point) :
    Erdos130.sqDist (dilate d p) (dilate d q) =
      (d : ℝ) ^ 2 * Erdos130.sqDist p q := by
  simp [dilate, Erdos130.sqDist]
  ring

theorem collinearDet_dilate (d : ℕ) (p q r : Erdos130.Point) :
    Erdos130.CollinearDet (dilate d p) (dilate d q) (dilate d r) =
      (d : ℝ) ^ 2 * Erdos130.CollinearDet p q r := by
  simp [dilate, Erdos130.CollinearDet]
  ring

theorem concyclicDet_dilate (d : ℕ) (p q r s : Erdos130.Point) :
    Erdos130.ConcyclicDet (dilate d p) (dilate d q) (dilate d r) (dilate d s) =
      (d : ℝ) ^ 4 * Erdos130.ConcyclicDet p q r s := by
  simp [dilate, Erdos130.ConcyclicDet]
  ring

theorem dilate_injective {d : ℕ} (hd : 0 < d) :
    Function.Injective (dilate d) := by
  intro p q hpq
  apply Prod.ext
  · have h := congrArg Prod.fst hpq
    dsimp [dilate] at h
    exact mul_left_cancel₀ (by positivity : (d : ℝ) ≠ 0) h
  · have h := congrArg Prod.snd hpq
    dsimp [dilate] at h
    exact mul_left_cancel₀ (by positivity : (d : ℝ) ≠ 0) h

theorem fullGeneralPosition_dilate {A : Set Erdos130.Point} {d : ℕ}
    (hd : 0 < d) (hgp : Erdos130.FullGeneralPosition A) :
    Erdos130.FullGeneralPosition (dilate d '' A) := by
  constructor
  · intro p' q' r' hp' hq' hr' hdistinct hzero
    obtain ⟨p, hp, rfl⟩ := hp'
    obtain ⟨q, hq, rfl⟩ := hq'
    obtain ⟨r, hr, rfl⟩ := hr'
    have hpq : p ≠ q := fun h => hdistinct.1 (congrArg (dilate d) h)
    have hpr : p ≠ r := fun h => hdistinct.2.1 (congrArg (dilate d) h)
    have hqr : q ≠ r := fun h => hdistinct.2.2 (congrArg (dilate d) h)
    rw [Erdos130.Collinear, collinearDet_dilate] at hzero
    apply hgp.1 hp hq hr ⟨hpq, hpr, hqr⟩
    rw [Erdos130.Collinear]
    exact (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero _ (by positivity))
  · intro p' q' r' s' hp' hq' hr' hs' hdistinct hzero
    obtain ⟨p, hp, rfl⟩ := hp'
    obtain ⟨q, hq, rfl⟩ := hq'
    obtain ⟨r, hr, rfl⟩ := hr'
    obtain ⟨s, hs, rfl⟩ := hs'
    have hpq : p ≠ q := fun h => hdistinct.1 (congrArg (dilate d) h)
    have hpr : p ≠ r := fun h => hdistinct.2.1 (congrArg (dilate d) h)
    have hps : p ≠ s := fun h => hdistinct.2.2.1 (congrArg (dilate d) h)
    have hqr : q ≠ r := fun h => hdistinct.2.2.2.1 (congrArg (dilate d) h)
    have hqs : q ≠ s := fun h => hdistinct.2.2.2.2.1 (congrArg (dilate d) h)
    have hrs : r ≠ s := fun h => hdistinct.2.2.2.2.2 (congrArg (dilate d) h)
    rw [Erdos130.Concyclic, concyclicDet_dilate] at hzero
    apply hgp.2 hp hq hr hs ⟨hpq, hpr, hps, hqr, hqs, hrs⟩
    rw [Erdos130.Concyclic]
    exact (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero _ (by positivity))

/-- A finite point configuration whose designated edges have positive rational
length, while each distinct designated nonedge has a rational nonsquare
squared length. -/
structure RationalConfig (V : Type*) [Fintype V] (Adj : V → V → Prop)
    [DecidableRel Adj] where
  point : V → Erdos130.Point
  adj_irrefl : ∀ u : V, ¬Adj u u
  point_injective : Function.Injective point
  full_general_position : Erdos130.FullGeneralPosition (Set.range point)
  edge_rational : ∀ u v : V, Adj u v →
    ∃ q : ℚ, 0 < q ∧ Erdos130.sqDist (point u) (point v) = (q : ℝ) ^ 2
  nonedge_nonsquare : ∀ u v : V, u ≠ v → ¬Adj u v →
    ∃ q : ℚ, Erdos130.sqDist (point u) (point v) = (q : ℝ) ∧ ¬IsSquare q

namespace RationalConfig

variable {V : Type*} [Fintype V] {Adj : V → V → Prop} [DecidableRel Adj]

noncomputable def edgeRat (C : RationalConfig V Adj) (u v : V) : ℚ :=
  if h : Adj u v then Classical.choose (C.edge_rational u v h) else 1

theorem edgeRat_spec (C : RationalConfig V Adj) {u v : V} (h : Adj u v) :
    0 < C.edgeRat u v ∧
      Erdos130.sqDist (C.point u) (C.point v) = (C.edgeRat u v : ℝ) ^ 2 := by
  simpa [edgeRat, h] using Classical.choose_spec (C.edge_rational u v h)

noncomputable def commonDenominator (C : RationalConfig V Adj) : ℕ :=
  ∏ u : V, ∏ v : V, (C.edgeRat u v).den

theorem commonDenominator_pos (C : RationalConfig V Adj) :
    0 < C.commonDenominator := by
  apply Finset.prod_pos
  intro u _
  apply Finset.prod_pos
  intro v _
  exact (C.edgeRat u v).den_pos

theorem edgeRat_den_dvd_commonDenominator (C : RationalConfig V Adj) (u v : V) :
    (C.edgeRat u v).den ∣ C.commonDenominator := by
  classical
  unfold commonDenominator
  apply dvd_trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ v))
  exact Finset.dvd_prod_of_mem (fun x => ∏ y : V, (C.edgeRat x y).den)
    (Finset.mem_univ u)

theorem exists_nat_eq_commonDenominator_mul_edgeRat
    (C : RationalConfig V Adj) {u v : V} (h : Adj u v) :
    ∃ n : ℕ, 0 < n ∧
      (n : ℚ) = (C.commonDenominator : ℚ) * C.edgeRat u v := by
  obtain ⟨e, he⟩ := C.edgeRat_den_dvd_commonDenominator u v
  have hqpos := (C.edgeRat_spec h).1
  have hnumpos : 0 < (C.edgeRat u v).num := Rat.num_pos.mpr hqpos
  have hepos : 0 < e := by
    have hD := C.commonDenominator_pos
    rw [he] at hD
    exact Nat.pos_of_mul_pos_left hD
  let n : ℕ := e * (C.edgeRat u v).num.toNat
  refine ⟨n, by
    dsimp [n]
    exact Nat.mul_pos hepos (Int.pos_iff_toNat_pos.mp hnumpos), ?_⟩
  have hnumcast : ((C.edgeRat u v).num.toNat : ℚ) =
      ((C.edgeRat u v).num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg hnumpos.le
  calc
    (n : ℚ) = (e : ℚ) * ((C.edgeRat u v).num : ℚ) := by
      simp only [n, Nat.cast_mul]
      rw [hnumcast]
    _ = (((C.edgeRat u v).den * e : ℕ) : ℚ) *
        (((C.edgeRat u v).num : ℚ) / ((C.edgeRat u v).den : ℚ)) := by
      field_simp
      norm_cast
      ring
    _ = (((C.edgeRat u v).den * e : ℕ) : ℚ) * C.edgeRat u v := by
      rw [Rat.num_div_den]
    _ = (C.commonDenominator : ℚ) * C.edgeRat u v := by rw [he]

def scaledPoint (C : RationalConfig V Adj) (u : V) : Erdos130.Point :=
  dilate C.commonDenominator (C.point u)

theorem scaledPoint_injective (C : RationalConfig V Adj) :
    Function.Injective C.scaledPoint :=
  (dilate_injective C.commonDenominator_pos).comp C.point_injective

theorem scaled_full_general_position (C : RationalConfig V Adj) :
    Erdos130.FullGeneralPosition (Set.range C.scaledPoint) := by
  have himage : Set.range C.scaledPoint =
      dilate C.commonDenominator '' Set.range C.point := by
    ext p
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨C.point u, ⟨u, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      exact ⟨u, rfl⟩
  rw [himage]
  exact fullGeneralPosition_dilate C.commonDenominator_pos C.full_general_position

theorem edge_becomes_integer (C : RationalConfig V Adj) {u v : V}
    (h : Adj u v) :
    Erdos130.IntegerDistanceAdj (C.scaledPoint u) (C.scaledPoint v) := by
  obtain ⟨n, hn, hnq⟩ := C.exists_nat_eq_commonDenominator_mul_edgeRat h
  apply Placement.integerDistanceAdj_iff_sqDist.mpr
  have huv : u ≠ v := by
    intro huv
    subst v
    exact C.adj_irrefl u h
  refine ⟨fun heq => huv (C.scaledPoint_injective heq), n, hn, ?_⟩
  rw [scaledPoint, scaledPoint, sqDist_dilate, (C.edgeRat_spec h).2]
  have hnreal : (n : ℝ) =
      (C.commonDenominator : ℝ) * (C.edgeRat u v : ℝ) := by
    exact_mod_cast hnq
  rw [hnreal]
  ring

theorem nonedge_stays_nonintegral (C : RationalConfig V Adj) {u v : V}
    (huv : u ≠ v) (h : ¬Adj u v) :
    ¬Erdos130.IntegerDistanceAdj (C.scaledPoint u) (C.scaledPoint v) := by
  intro hint
  obtain ⟨q, hsq, hnonsq⟩ := C.nonedge_nonsquare u v huv h
  obtain ⟨_, n, _hn, hscaled⟩ := Placement.integerDistanceAdj_iff_sqDist.mp hint
  rw [scaledPoint, scaledPoint, sqDist_dilate, hsq] at hscaled
  apply hnonsq
  refine ⟨(n : ℚ) / C.commonDenominator, ?_⟩
  have hDreal : (C.commonDenominator : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt C.commonDenominator_pos)
  have hcastdiv :
      ((((n : ℚ) / (C.commonDenominator : ℚ)) : ℚ) : ℝ) =
        (n : ℝ) / (C.commonDenominator : ℝ) := by
    norm_num
  have hqreal : (q : ℝ) =
      ((n : ℚ) / C.commonDenominator : ℚ) ^ 2 := by
    rw [hcastdiv]
    apply mul_left_cancel₀ (pow_ne_zero 2 hDreal)
    calc
      (C.commonDenominator : ℝ) ^ 2 * (q : ℝ) = (n : ℝ) ^ 2 := hscaled
      _ = (C.commonDenominator : ℝ) ^ 2 *
          ((n : ℝ) / C.commonDenominator) ^ 2 := by
            field_simp
  have hqrat : q = ((n : ℚ) / C.commonDenominator) ^ 2 := by
    exact_mod_cast hqreal
  simpa [pow_two] using hqrat

theorem scaled_faithful (C : RationalConfig V Adj) {u v : V} :
    Erdos130.IntegerDistanceAdj (C.scaledPoint u) (C.scaledPoint v) ↔ Adj u v := by
  constructor
  · intro h
    by_contra hnon
    have huv : u ≠ v := by
      intro huv
      subst v
      exact h.1 rfl
    exact C.nonedge_stays_nonintegral huv hnon h
  · exact C.edge_becomes_integer

end RationalConfig

end

end Erdos130.Scaling
