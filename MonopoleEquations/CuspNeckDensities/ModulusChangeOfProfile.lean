import MonopoleEquations.CuspNeckDensities.LatticeTransplantNeckRescaleComp
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.RadialNeckRescaleTransplant
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

variable {G Gi : ℝ → ℝ}

def modulusChangeOfProfile (G Gi : ℝ → ℝ) (l l' : ℝ) : ℂ → ℂ := stripNeckRescale G Gi l l' ∘ latticeTransplant l (radialNeckMap G Gi l l')

lemma modulusChangeOfProfile_apply (l l' : ℝ) (z : ℂ) : modulusChangeOfProfile G Gi l l' z = stripNeckRescale G Gi l l' (latticeTransplant l (radialNeckMap G Gi l l') z) := rfl

section
variable (hN : NeckRescalingFamilyProperties) (hG : IsNeckCoordinate G Gi) (hA : TwoArtanhHalfProperties) (hD : SmoothDiffeoFamilyClosure) (hL : LatticeTransplantSmoothFamily)
include hN hG hA hD hL

lemma latticeTransplant_radialNeckRescale_neg_conj {L a b : ℝ} (hL' : 10 < L) (ha : 10 < a) (hb : 10 < b) (z : ℂ) :
    latticeTransplant L (radialNeckMap G Gi a b) (-conj z) = -conj (latticeTransplant L (radialNeckMap G Gi a b) z) ∧
    latticeTransplant L (radialNeckMap G Gi a b) (-z) = -latticeTransplant L (radialNeckMap G Gi a b) z := by
  have hL4 : (4:ℝ) ≤ L := by linarith
  have a0 : 0 < a := by linarith
  have b0 : 0 < b := by linarith
  by_cases h : ∃ j k, ‖z - rectangularLatticePoint L j k‖ < 1 / 2
  · obtain ⟨j, k, hjk⟩ := h
    have hd := (latticeTransplant_radialNeckRescale_spec hN hG hD hL hL4 ha hb z).2.1 j k (by linarith)
    have e1 : -conj z - rectangularLatticePoint L (-j) k = -conj (z - rectangularLatticePoint L j k) := by
      rw [← neg_conj_latticePoint, map_sub]; ring
    have e2 : -z - rectangularLatticePoint L (-j) (-k) = -(z - rectangularLatticePoint L j k) := by
      rw [← neg_latticePoint]; ring
    have hd1 := (latticeTransplant_radialNeckRescale_spec hN hG hD hL hL4 ha hb (-conj z)).2.1 (-j) k
      (by rw [e1, norm_neg, Complex.norm_conj]; linarith)
    have hd2 := (latticeTransplant_radialNeckRescale_spec hN hG hD hL hL4 ha hb (-z)).2.1 (-j) (-k) (by rw [e2, norm_neg]; linarith)
    have hζ : ‖localCoordAtOne (exp (z - rectangularLatticePoint L j k))‖ < 2 := norm_localCoordAtOne_exp_lt_two hN hG hA hD hL (by linarith)
    have hη : ‖radialNeckMap G Gi a b (localCoordAtOne (exp (z - rectangularLatticePoint L j k)))‖ < 2 := norm_radialNeckRescale_lt_two hN hG a0 b0 hζ
    constructor
    · rw [hd1.1, hd.1, e1, (hA.localCoord_exp_neg_and_conj _).1, (hA.localCoord_exp_neg_and_conj _).2, (radialNeckRescale_neg_conj hN hG a0 b0 _).1,
        (hA.map_neg_map_conj_re_pos_iff _ (by rwa [Complex.norm_conj])).1, (hA.map_neg_map_conj_re_pos_iff _ hη).2.1, map_add, neg_add, neg_conj_latticePoint]
    · rw [hd2.1, hd.1, e2, (hA.localCoord_exp_neg_and_conj _).1, (radialNeckRescale_neg_conj hN hG a0 b0 _).2, (hA.map_neg_map_conj_re_pos_iff _ hη).1, neg_add,
        neg_latticePoint]
  · simp only [not_exists, not_lt] at h
    constructor
    · rw [latticeTransplant_eq_self_of_forall_half_le_norm_sub h, latticeTransplant_eq_self_of_forall_half_le_norm_sub]
      intro j k
      have e := neg_conj_latticePoint L (-j) k
      rw [neg_neg] at e
      have : -conj z - rectangularLatticePoint L j k = -conj (z - rectangularLatticePoint L (-j) k) := by rw [map_sub, ← e]; ring
      rw [this, norm_neg, Complex.norm_conj]; exact h _ _
    · rw [latticeTransplant_eq_self_of_forall_half_le_norm_sub h, latticeTransplant_eq_self_of_forall_half_le_norm_sub]
      intro j k
      have e := neg_latticePoint L (-j) (-k)
      rw [neg_neg, neg_neg] at e
      have : -z - rectangularLatticePoint L j k = -(z - rectangularLatticePoint L (-j) (-k)) := by rw [← e]; ring
      rw [this, norm_neg]; exact h _ _

variable {l l' : ℝ} (hl : 10 < l) (hl' : 10 < l')
include hl hl'

lemma modulusChangeOfProfile_comp {l'' : ℝ} (hl'' : 10 < l'') (z : ℂ) : modulusChangeOfProfile G Gi l' l'' (modulusChangeOfProfile G Gi l l' z) = modulusChangeOfProfile G Gi l l'' z := by
  rw [modulusChangeOfProfile_apply, modulusChangeOfProfile_apply, modulusChangeOfProfile_apply, latticeTransplant_stripNeckRescale_comm hN hG hA hD hL hl hl' hl' hl'',
    stripNeckRescale_comp hN hG (by linarith) (by linarith) (by linarith), latticeTransplant_radialNeckRescale_comp hN hG hA hD hL hl hl hl' hl'']

lemma modulusChangeOfProfile_self (z : ℂ) : modulusChangeOfProfile G Gi l l z = z := by
  rw [modulusChangeOfProfile_apply, latticeTransplant_radialNeckRescale_self hN hG hA hD hL hl hl, stripNeckRescale_self hN hG (by linarith)]

lemma modulusChangeOfProfile_swap_apply_apply (z : ℂ) : modulusChangeOfProfile G Gi l' l (modulusChangeOfProfile G Gi l l' z) = z := by
  rw [modulusChangeOfProfile_comp hN hG hA hD hL hl hl' hl, modulusChangeOfProfile_self hN hG hA hD hL hl hl]

lemma modulusChangeOfProfile_add_latticePoint (z : ℂ) (j k : ℤ) : modulusChangeOfProfile G Gi l l' (z + rectangularLatticePoint l j k) = modulusChangeOfProfile G Gi l l' z + rectangularLatticePoint l' j k := by
  rw [modulusChangeOfProfile_apply, modulusChangeOfProfile_apply, (latticeTransplant_radialNeckRescale_spec hN hG hD hL (by linarith) hl hl' z).1 j k,
    stripNeckRescale_add_latticePoint hN hG (by linarith) (by linarith)]

lemma modulusChangeOfProfile_of_norm_sub_latticePoint_lt_one {z : ℂ} {j k : ℤ} (h : ‖z - rectangularLatticePoint l j k‖ < 1) :
    modulusChangeOfProfile G Gi l l' z = rectangularLatticePoint l' j k + twoArtanhHalf (radialNeckMap G Gi l l' (localCoordAtOne (exp (z - rectangularLatticePoint l j k)))) ∧
      ‖modulusChangeOfProfile G Gi l l' z - rectangularLatticePoint l' j k‖ < 1 ∧
      localCoordAtOne (exp (modulusChangeOfProfile G Gi l l' z - rectangularLatticePoint l' j k)) = radialNeckMap G Gi l l' (localCoordAtOne (exp (z - rectangularLatticePoint l j k))) := by
  have l0 : 0 < l := by linarith
  have l0' : 0 < l' := by linarith
  have hm : 10 < min l l' := lt_min hl hl'
  have hd := (latticeTransplant_radialNeckRescale_spec hN hG hD hL (by linarith) hl hl' z).2.1 j k h
  have ha : ‖twoArtanhHalf (radialNeckMap G Gi l l' (localCoordAtOne (exp (z - rectangularLatticePoint l j k))))‖ < 1 := by
    have := hd.2; rwa [hd.1, add_sub_cancel_left] at this
  have e : modulusChangeOfProfile G Gi l l' z = rectangularLatticePoint l' j k + twoArtanhHalf (radialNeckMap G Gi l l' (localCoordAtOne (exp (z - rectangularLatticePoint l j k)))) := by
    rw [modulusChangeOfProfile_apply, hd.1, add_comm, stripNeckRescale_add_latticePoint hN hG l0 l0', stripNeckRescale_eq_self_of_abs_re_le hN hG l0 l0'
      (le_trans (Complex.abs_re_le_norm _) (by linarith)), add_comm]
  refine ⟨e, by rwa [e, add_sub_cancel_left], ?_⟩
  rw [e, add_sub_cancel_left]
  exact (hA.localCoord_exp_twoArtanhHalf _ (norm_radialNeckRescale_lt_two hN hG l0 l0' (norm_localCoordAtOne_exp_lt_two hN hG hA hD hL h))).1

lemma modulusChangeOfProfile_eq_stripNeckRescale_of_le_norm {z : ℂ} (h : 1 / 10 ≤ ‖latticeReduce l z‖) :
    modulusChangeOfProfile G Gi l l' z = stripNeckRescale G Gi l l' z ∧ 1 / 10 ≤ ‖latticeReduce l' (modulusChangeOfProfile G Gi l l' z)‖ := by
  have hm : 10 < min l l' := lt_min hl hl'
  have e : modulusChangeOfProfile G Gi l l' z = stripNeckRescale G Gi l l' z := by
    rw [modulusChangeOfProfile_apply, (latticeTransplant_radialNeckRescale_spec hN hG hD hL (by linarith) hl hl' z).2.2.1 h]
  refine ⟨e, ?_⟩
  rw [e, (latticeReduce_stripNeckRescale hN hG hA hl hl' z).2.2]
  rcases stripNeckRescale_eq_self_or_lt_norm hN hG (l := l) (l' := l') (by linarith) (by linarith) (latticeReduce l z) with h' | h'
  · rw [h']; exact h
  · linarith [h'.2]

lemma latticeIndex_modulusChangeOfProfile (z : ℂ) : realLatticeIndex l' (modulusChangeOfProfile G Gi l l' z) = realLatticeIndex l z ∧ imagLatticeIndex (modulusChangeOfProfile G Gi l l' z) = imagLatticeIndex z ∧
    latticeReduce l' (modulusChangeOfProfile G Gi l l' z) = modulusChangeOfProfile G Gi l l' (latticeReduce l z) := by
  obtain ⟨h1, h2, h3⟩ := latticeIndex_latticeTransplant_radialNeckRescale hN hG hA hD hL hl hl hl' z
  obtain ⟨k1, k2, k3⟩ := latticeReduce_stripNeckRescale hN hG hA hl hl' (latticeTransplant l (radialNeckMap G Gi l l') z)
  rw [modulusChangeOfProfile_apply, modulusChangeOfProfile_apply, k1, k2, k3, h1, h2, h3]
  exact ⟨rfl, rfl, rfl⟩

end

end MonopoleEquations.RadialNeckRescaleTransplant
