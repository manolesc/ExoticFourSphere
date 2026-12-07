import MonopoleEquations.ThinTubeGluing.CutoffModelSolutions
import MonopoleEquations.ThinTubeGluing.MeanFibreDerivative
import MonopoleEquations.RadialAndCylinderGauges.FieldGaugeScaledDerivativeBounds
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace CutoffGaugeExtension
open PlanarFieldEquations

section
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

theorem exists_contDiff_clm_apply_self_of_map_zero {G : X → Y} (hG : ContDiff ℝ ∞ G) (h0 : G 0 = 0) :
    ∃ M : X → X →L[ℝ] Y, ContDiff ℝ ∞ M ∧ ∀ w, G w = M w w := by
  set N : RealFourSpace × X → Y := fun p => G p.2 with hN
  have hNs : ContDiffOn ℝ ∞ N (univ ×ˢ univ) := (hG.comp contDiff_snd).contDiffOn
  obtain ⟨h1, h2, -⟩ := NonlinearCompositionEstimate.contDiffOn_meanFibreDeriv_and_expansion isOpen_univ hNs
  refine ⟨fun w => NonlinearCompositionEstimate.meanFibreDeriv N (0, w), ?_, fun w => ?_⟩
  · have : ContDiff ℝ ∞ (NonlinearCompositionEstimate.meanFibreDeriv N) := by
      rw [← contDiffOn_univ, ← univ_prod_univ]; exact h1
    exact this.comp (contDiff_const.prodMk contDiff_id)
  · have := h2 0 (mem_univ _) w
    simp only [hN, h0, zero_add] at this
    exact this

variable [Fact AwayFromOriginCalculus]

theorem allDerivsWeightedL2AwayFromOrigin_comp {G : X → Y} (hG : ContDiff ℝ ∞ G) (h0 : G 0 = 0) {f : ℂ → X} (hs : ContDiffOn ℝ ∞ f puncturedPlane)
    (hf : AllDerivsWeightedL2AwayFromOrigin f) : AllDerivsWeightedL2AwayFromOrigin fun z => G (f z) := by
  obtain ⟨M, hM, hGM⟩ := exists_contDiff_clm_apply_self_of_map_zero hG h0
  have hb : AllDerivsBoundedAwayFromOrigin fun z => M (f z) := FieldGaugeAction.allDerivsBoundedAwayFromOrigin_comp_contDiff hs (FieldGaugeAction.allDerivsBoundedAwayFromOrigin_of_weightedL2 hs hf) hM
  have := FieldGaugeAction.allDerivsWeightedL2AwayFromOrigin_bilinear_of_bounded hs hf (hM.comp_contDiffOn hs) hb (ContinuousLinearMap.apply ℝ Y)
  simpa [hGM] using this

end

theorem allDerivsBoundedAwayFromOrigin_of_hasCompactSupport {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {f : ℂ → A}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) : AllDerivsBoundedAwayFromOrigin f := by
  intro j
  obtain ⟨C, hC⟩ := (hf.continuous_iteratedFDeriv (by exact_mod_cast le_top)).bounded_above_of_compact_support
    (hc.iteratedFDeriv j)
  exact ⟨C, fun z _ => hC z⟩

end CutoffGaugeExtension
namespace CutoffGaugeExtension
open PlanarFieldEquations

theorem one_le_coshWeight (z : ℂ) : 1 ≤ coshWeight z := by
  unfold coshWeight; nlinarith [Real.one_le_cosh z.re, Real.one_le_cosh z.im]

theorem exists_setIntegral_tail_lt {g : ℂ → ℝ} (hg : IntegrableOn g {z : ℂ | 1 / 2 ≤ ‖z‖}) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∫ z in {z : ℂ | (n : ℝ) + 1 ≤ ‖z‖}, g z < ε := by
  have hsm : ∀ n : ℕ, MeasurableSet {z : ℂ | (n : ℝ) + 1 ≤ ‖z‖} := fun n =>
    measurableSet_le measurable_const measurable_norm
  have hanti : Antitone fun n : ℕ => {z : ℂ | (n : ℝ) + 1 ≤ ‖z‖} := by
    intro m n hmn z hz
    simp only [mem_setOf_eq] at *
    have : (m : ℝ) ≤ n := by exact_mod_cast hmn
    linarith
  have hint : ∃ n : ℕ, IntegrableOn g {z : ℂ | (n : ℝ) + 1 ≤ ‖z‖} :=
    ⟨0, hg.mono_set (fun z hz => by simp only [mem_setOf_eq, Nat.cast_zero] at *; linarith)⟩
  have ht := tendsto_setIntegral_of_antitone hsm hanti hint
  have hempty : (⋂ n : ℕ, {z : ℂ | (n : ℝ) + 1 ≤ ‖z‖}) = ∅ := by
    ext z
    simp only [mem_iInter, mem_setOf_eq, mem_empty_iff_false, iff_false, not_forall, not_le]
    obtain ⟨n, hn⟩ := exists_nat_gt ‖z‖
    exact ⟨n, by linarith⟩
  rw [hempty, Measure.restrict_empty, integral_zero_measure] at ht
  exact eventually_atTop.1 ((tendsto_order.1 ht).2 ε hε)

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem isOpen_puncturedPlane : IsOpen puncturedPlane := isOpen_compl_singleton

theorem exists_radius_iteratedFDerivNorm_le_and_integral_le [Fact DiscSupInterpolationBounds] {f : ℂ → E} (hs : ContDiffOn ℝ ∞ f puncturedPlane) (hf : AllDerivsWeightedL2AwayFromOrigin f) (j : ℕ) (θ : ℝ)
    (hθ : 0 < θ) : ∃ r₀ ≥ (2 : ℝ), (∀ z : ℂ, r₀ ≤ ‖z‖ → iteratedFDerivNorm j f z ≤ θ) ∧
    IntegrableOn (fun z => coshWeight z * iteratedFDerivNorm j f z ^ 2) {z | r₀ ≤ ‖z‖} ∧
    ∫ z in {z : ℂ | r₀ ≤ ‖z‖}, coshWeight z * iteratedFDerivNorm j f z ^ 2 ≤ θ := by
  obtain ⟨C, hC⟩ := (Fact.out : DiscSupInterpolationBounds).1
  have hI : ∀ i, IntegrableOn (fun z => coshWeight z * iteratedFDerivNorm i f z ^ 2) {z : ℂ | 1 / 2 ≤ ‖z‖} := by
    intro i
    obtain ⟨C', h1, -⟩ := hf i
    simpa using h1
  set C' := |C| + 1 with hC'
  have hC'pos : 0 < C' := by positivity
  set ε := min θ (θ ^ 2 / (3 * C')) with hε
  have hεpos : 0 < ε := lt_min hθ (by positivity)
  obtain ⟨N0, hN0⟩ := exists_setIntegral_tail_lt (hI j) hεpos
  obtain ⟨N1, hN1⟩ := exists_setIntegral_tail_lt (hI (j + 1)) hεpos
  obtain ⟨N2, hN2⟩ := exists_setIntegral_tail_lt (hI (j + 2)) hεpos
  set N := max N0 (max N1 N2)
  have hN0' := hN0 N (le_max_left _ _)
  have hN1' := hN1 N ((le_max_left _ _).trans (le_max_right _ _))
  have hN2' := hN2 N ((le_max_right _ _).trans (le_max_right _ _))
  set S : Set ℂ := {z : ℂ | (N : ℝ) + 1 ≤ ‖z‖} with hS
  have hSsub : S ⊆ {z : ℂ | 1 / 2 ≤ ‖z‖} := fun z hz => by
    simp only [hS, mem_setOf_eq] at *; have : (0 : ℝ) ≤ N := Nat.cast_nonneg N; linarith
  have hmeasS : MeasurableSet S := measurableSet_le measurable_const measurable_norm
  have hnn : ∀ i, ∀ z, 0 ≤ coshWeight z * iteratedFDerivNorm i f z ^ 2 := fun i z =>
    mul_nonneg (le_trans zero_le_one (one_le_coshWeight z)) (sq_nonneg _)
  refine ⟨(N : ℝ) + 2, by have : (0 : ℝ) ≤ N := Nat.cast_nonneg N; linarith, ?_, ?_, ?_⟩
  · intro z₀ hz₀
    have hball : ball z₀ (1 / 4) ⊆ S := by
      intro z hz
      simp only [hS, mem_setOf_eq, mem_ball, dist_eq_norm] at *
      have := norm_sub_norm_le z₀ z
      rw [norm_sub_rev] at hz
      linarith
    have hballOm : ball z₀ (1 / 4) ⊆ puncturedPlane := fun z hz h0 => by
      have := hSsub (hball hz)
      simp only [mem_setOf_eq, mem_singleton_iff.1 h0, norm_zero] at this; linarith
    have hcont : ∀ i, ContinuousOn (fun z => iteratedFDerivNorm i f z ^ 2) (ball z₀ (1 / 4)) := fun i z hz =>
      (((hs.contDiffAt (isOpen_puncturedPlane.mem_nhds (hballOm hz))).continuousAt_iteratedFDeriv (k := i)
        (by exact_mod_cast le_top)).norm.pow 2).continuousWithinAt
    have hIb : ∀ i, IntegrableOn (fun z => coshWeight z * iteratedFDerivNorm i f z ^ 2) (ball z₀ (1 / 4)) := fun i =>
      (hI i).mono_set (hball.trans hSsub)
    have hIb' : ∀ i, IntegrableOn (fun z => iteratedFDerivNorm i f z ^ 2) (ball z₀ (1 / 4)) := by
      intro i
      refine Integrable.mono' (hIb i) ((hcont i).aestronglyMeasurable measurableSet_ball) ?_
      refine ae_of_all _ fun z => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact le_mul_of_one_le_left (sq_nonneg _) (one_le_coshWeight z)
    have hbd : ∀ i, ∫ z in ball z₀ (1 / 4), iteratedFDerivNorm i f z ^ 2 ≤ ∫ z in S, coshWeight z * iteratedFDerivNorm i f z ^ 2 := by
      intro i
      refine le_trans (setIntegral_mono_on (hIb' i) (hIb i) measurableSet_ball fun z _ =>
        le_mul_of_one_le_left (sq_nonneg _) (one_le_coshWeight z)) ?_
      exact setIntegral_mono_set ((hI i).mono_set hSsub) (ae_of_all _ fun z => hnn i z)
        hball.eventuallyLE
    have hsob := hC E z₀ f j (hs.mono hballOm) (fun i _ => hIb' i)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero] at hsob
    have h0 := hbd j; have h1 := hbd (j + 1); have h2 := hbd (j + 2)
    have hsum : (∫ z in ball z₀ (1 / 4), iteratedFDerivNorm j f z ^ 2) + (∫ z in ball z₀ (1 / 4), iteratedFDerivNorm (j + 1) f z ^ 2) +
        (∫ z in ball z₀ (1 / 4), iteratedFDerivNorm (j + 2) f z ^ 2) ≤ 3 * ε := by linarith
    have hsnn : 0 ≤ (∫ z in ball z₀ (1 / 4), iteratedFDerivNorm j f z ^ 2) + (∫ z in ball z₀ (1 / 4), iteratedFDerivNorm (j + 1) f z ^ 2) +
        (∫ z in ball z₀ (1 / 4), iteratedFDerivNorm (j + 2) f z ^ 2) := by
      have := fun i => setIntegral_nonneg (μ := volume) (measurableSet_ball (x := z₀) (ε := 1 / 4))
        (fun z _ => sq_nonneg (iteratedFDerivNorm i f z))
      linarith [this j, this (j + 1), this (j + 2)]
    have hε2 : ε ≤ θ ^ 2 / (3 * C') := min_le_right _ _
    have hkey : iteratedFDerivNorm j f z₀ ^ 2 ≤ θ ^ 2 := by
      have e1 : C * ((∫ z in ball z₀ (1 / 4), iteratedFDerivNorm j f z ^ 2) + (∫ z in ball z₀ (1 / 4), iteratedFDerivNorm (j + 1) f z ^ 2) +
          (∫ z in ball z₀ (1 / 4), iteratedFDerivNorm (j + 2) f z ^ 2)) ≤ C' * (3 * ε) := by
        have : C ≤ C' := by rw [hC']; linarith [le_abs_self C]
        calc _ ≤ C' * ((∫ z in ball z₀ (1 / 4), iteratedFDerivNorm j f z ^ 2) + (∫ z in ball z₀ (1 / 4), iteratedFDerivNorm (j + 1) f z ^ 2) +
              (∫ z in ball z₀ (1 / 4), iteratedFDerivNorm (j + 2) f z ^ 2)) := mul_le_mul_of_nonneg_right this hsnn
          _ ≤ C' * (3 * ε) := mul_le_mul_of_nonneg_left hsum hC'pos.le
      have e2 : C' * (3 * ε) ≤ θ ^ 2 := by
        have := mul_le_mul_of_nonneg_left hε2 (by positivity : (0 : ℝ) ≤ 3 * C')
        rw [mul_div_cancel₀ _ (by positivity : (3 * C' : ℝ) ≠ 0)] at this
        linarith
      have : iteratedFDerivNorm j f z₀ ^ 2 ≤ C * ((∫ z in ball z₀ (1 / 4), iteratedFDerivNorm j f z ^ 2) +
          (∫ z in ball z₀ (1 / 4), iteratedFDerivNorm (j + 1) f z ^ 2) + (∫ z in ball z₀ (1 / 4), iteratedFDerivNorm (j + 2) f z ^ 2)) := by
        simpa [add_assoc] using hsob
      linarith
    have hD : 0 ≤ iteratedFDerivNorm j f z₀ := norm_nonneg _
    nlinarith
  · refine (hI j).mono_set fun z hz => ?_
    simp only [mem_setOf_eq] at *; have : (0 : ℝ) ≤ N := Nat.cast_nonneg N; linarith
  · have hsub : {z : ℂ | (N : ℝ) + 2 ≤ ‖z‖} ⊆ S := fun z hz => by
      simp only [hS, mem_setOf_eq] at *; linarith
    calc _ ≤ ∫ z in S, coshWeight z * iteratedFDerivNorm j f z ^ 2 :=
          setIntegral_mono_set ((hI j).mono_set hSsub) (ae_of_all _ fun z => hnn j z) hsub.eventuallyLE
      _ ≤ θ := hN0'.le.trans (min_le_left _ _)
end

end CutoffGaugeExtension
end MonopoleEquations
