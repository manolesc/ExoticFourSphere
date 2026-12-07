import MonopoleEquations.NeckSplicingLimits.AffineChartForest
import Mathlib
open scoped Topology
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.ConcentrationRadiusSelection

lemma measureReal_ball_le_mul (z : RealFourSpace) {t t0 : ℝ} (ht : t ≤ t0) (ht0 : 0 < t0) (ht1 : t0 ≤ 1) :
    volume.real (ball z t) ≤ t0 * volume.real (ball (0 : RealFourSpace) 1) := by
  have hV : 0 ≤ volume.real (ball (0 : RealFourSpace) 1) := measureReal_nonneg
  rcases le_or_gt t 0 with h | h
  · rw [ball_eq_empty.2 h]; simp; positivity
  · rw [measureReal_def, Measure.addHaar_ball_of_pos volume z h, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace, Fintype.card_fin, ← measureReal_def]
    have h4 : t ^ 4 ≤ t := pow_le_of_le_one h.le (ht.trans ht1) (by norm_num)
    exact mul_le_mul_of_nonneg_right (h4.trans ht) hV

lemma exists_pos_lt_setIntegral_diff_ball (f : RealFourSpace → ℝ) (c : RealFourSpace) {r ε : ℝ} (hf : ContinuousOn f (closedBall c r))
    (hI : ε < ∫ x in ball c r, f x) :
    ∃ t0 > 0, ∀ t ≤ t0, ∀ z, ε < ∫ x in ball c r \ ball z t, f x := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall c r).exists_bound_of_continuousOn hf
  have hint : IntegrableOn f (ball c r) :=
    (hf.integrableOn_compact (isCompact_closedBall c r)).mono_set ball_subset_closedBall
  have hvol_nonneg : 0 ≤ volume.real (ball (0 : RealFourSpace) 1) := measureReal_nonneg
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  have hK0 : 0 < max C 0 * volume.real (ball (0 : RealFourSpace) 1) + 1 := by positivity
  have hg : 0 < (∫ x in ball c r, f x) - ε := by linarith
  set K := max C 0 * volume.real (ball (0 : RealFourSpace) 1) + 1 with hK
  set gap := (∫ x in ball c r, f x) - ε with hgap
  have ht0 : 0 < min 1 (gap / (2 * K)) := by positivity
  refine ⟨min 1 (gap / (2 * K)), ht0, fun t ht z => ?_⟩
  have hsplit := integral_inter_add_sdiff (μ := volume) (s := ball c r) (t := ball z t) (f := f)
    measurableSet_ball hint
  have hfin : volume (ball c r ∩ ball z t) < ⊤ :=
    (measure_mono inter_subset_left).trans_lt measure_ball_lt_top
  have hb : ‖∫ x in ball c r ∩ ball z t, f x‖ ≤ max C 0 * volume.real (ball c r ∩ ball z t) :=
    norm_setIntegral_le_of_norm_le_const hfin
      (fun x hx => (hC x (ball_subset_closedBall hx.1)).trans (le_max_left _ _))
  rw [Real.norm_eq_abs] at hb
  have h3 := (le_abs_self _).trans hb
  have hv : volume.real (ball c r ∩ ball z t) ≤ volume.real (ball z t) :=
    measureReal_mono inter_subset_right measure_ball_lt_top.ne
  have hv2 := measureReal_ball_le_mul z ht ht0 (min_le_left _ _)
  have h1 : max C 0 * volume.real (ball c r ∩ ball z t) ≤ K * min 1 (gap / (2 * K)) := by
    calc max C 0 * volume.real (ball c r ∩ ball z t)
        ≤ max C 0 * (min 1 (gap / (2 * K)) * volume.real (ball (0 : RealFourSpace) 1)) :=
          mul_le_mul_of_nonneg_left (hv.trans hv2) hC0
      _ = (max C 0 * volume.real (ball (0 : RealFourSpace) 1)) * min 1 (gap / (2 * K)) := by ring
      _ ≤ K * min 1 (gap / (2 * K)) := mul_le_mul_of_nonneg_right (by linarith) ht0.le
  have h2 : K * min 1 (gap / (2 * K)) ≤ gap / 2 := by
    calc K * min 1 (gap / (2 * K)) ≤ K * (gap / (2 * K)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hK0.le
      _ = gap / 2 := by field_simp
  linarith

lemma exists_minimal_radius_setIntegral_diff_ball_le (f : RealFourSpace → ℝ) (c : RealFourSpace) {r ε : ℝ} (hε : 0 ≤ ε) (hf : ContinuousOn f (closedBall c r))
    (hI : ε < ∫ x in ball c r, f x) :
    ∃ lam : ℝ, ∃ z : RealFourSpace, 0 < lam ∧ (∫ x in ball c r \ ball z lam, f x) ≤ ε ∧
      ∀ t z', (∫ x in ball c r \ ball z' t, f x) ≤ ε → lam < 2 * t := by
  obtain ⟨t0, ht0, hout⟩ := exists_pos_lt_setIntegral_diff_ball f c hf hI
  set S : Set ℝ := {t | ∃ z, (∫ x in ball c r \ ball z t, f x) ≤ ε} with hS
  have hne : S.Nonempty := ⟨r, c, by simp [hε]⟩
  have hlow : ∀ t ∈ S, t0 < t := by
    rintro t ⟨z, hz⟩
    by_contra h
    push Not at h
    exact absurd hz (not_le.2 (hout t h z))
  have hbdd : BddBelow S := ⟨t0, fun t ht => (hlow t ht).le⟩
  have hs0 : t0 ≤ sInf S := le_csInf hne (fun t ht => (hlow t ht).le)
  obtain ⟨lam, ⟨z, hz⟩, hlt⟩ := exists_lt_of_csInf_lt hne (show sInf S < 2 * sInf S by linarith)
  refine ⟨lam, z, by linarith [hlow lam ⟨z, hz⟩], hz, fun t z' h => ?_⟩
  have := csInf_le hbdd (show t ∈ S from ⟨z', h⟩)
  linarith

lemma closedBall_subset_ball_of_dist_lt {y z₀ : RealFourSpace} {τ δ ρ : ℝ} (hy : dist y z₀ < τ / 4) (hρ1 : ρ ≤ 1) (hδ : 0 < δ)
    (hδτ : δ ≤ τ / 2) : closedBall y (δ * ρ) ⊆ ball z₀ τ := by
  intro x hx
  rw [mem_closedBall] at hx
  rw [mem_ball]
  have : δ * ρ ≤ δ := mul_le_of_le_one_right hδ.le hρ1
  linarith [dist_triangle x y z₀]

lemma lt_two_mul_and_norm_sub_lt_add_of_minimal (f : RealFourSpace → ℝ) (c z : RealFourSpace) {R r lam ε M : ℝ} (hrR : r ≤ R)
    (hf : ContinuousOn f (closedBall c R)) (hnn : ∀ x ∈ closedBall c R, 0 ≤ f x)
    (hR : |(∫ x in ball c R, f x) - M| ≤ ε / 4) (hr' : |(∫ x in ball c r, f x) - M| ≤ ε / 4)
    (hε : 0 < ε) (hM : 4 * ε ≤ M)
    (hz : (∫ x in ball c R \ ball z lam, f x) ≤ ε)
    (hmin : ∀ t z', (∫ x in ball c R \ ball z' t, f x) ≤ ε → lam < 2 * t) :
    lam < 2 * r ∧ ‖z - c‖ < lam + r := by
  have hint : IntegrableOn f (ball c R) :=
    (hf.integrableOn_compact (isCompact_closedBall c R)).mono_set ball_subset_closedBall
  have hsub : ball c r ⊆ ball c R := ball_subset_ball hrR
  constructor
  · apply hmin r c
    rw [setIntegral_sdiff measurableSet_ball hint hsub]
    linarith [abs_le.1 hR, abs_le.1 hr']
  · by_contra h
    push Not at h
    rw [← dist_eq_norm] at h
    have hsub2 : ball c r ⊆ ball c R \ ball z lam := by
      intro x hx
      refine ⟨hsub hx, fun hxz => ?_⟩
      rw [mem_ball] at hx hxz
      linarith [dist_triangle z x c, dist_comm x z]
    have hmono : (∫ x in ball c r, f x) ≤ ∫ x in ball c R \ ball z lam, f x :=
      setIntegral_mono_set (hint.mono_set sdiff_subset)
        (ae_restrict_of_forall_mem (measurableSet_ball.diff measurableSet_ball)
          fun x hx => hnn x (ball_subset_closedBall hx.1))
        hsub2.eventuallyLE
    linarith [abs_le.1 hr']

end MonopoleEquations.ConcentrationRadiusSelection
