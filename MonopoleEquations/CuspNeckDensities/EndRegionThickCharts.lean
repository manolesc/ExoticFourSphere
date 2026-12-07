import MonopoleEquations.CuspNeckDensities.EndRegionNeckCharts
import MonopoleEquations.CuspNeckDensities.EndRegionThickChartBounds
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.EndRegionCharts
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

set_option maxHeartbeats 1600000 in
theorem hasEndThickCharts [Fact SmoothDiffeoFamilyClosure] [Fact TraceSecondDerivRules] [Fact CarriesHolomorphicallySpec] [Fact UniformRescaledDiscBounds] [Fact UniformDerivBoundsClosedUnderAlgebra] [Fact UniformDerivBoundsClosedUnderComp]
    [Fact UniformDerivBoundsSpecialFunctions] (P : LengthIndependentData) (hP : P.StandardHypotheses) (hE : P.HasLocalEndModel) : P.HasEndThickCharts := by
  intro b
  obtain ⟨F, be', S', O, hS'o, hS'Y, hbe's, hOo, hFs, hOS, hcpt, hpos, hrel⟩ := hE
  have hl0 := hundred_lt_baseModulus P hP
  have hss := hP.isAdmissible.one_le_neckShift
  have hA := hP.isAdmissible.one_le_lengthOffset
  have hB0 : 0 < P.baseBound := by have := hP.isAdmissible.ten_mul_radius_le_stretchThreshold; simp only [LengthIndependentData.bumpRadius] at this; linarith
  have hAB0 : 0 < P.collarLength P.baseBound := by simp only [LengthIndependentData.collarLength, LengthIndependentData.halfBaseModulus]; linarith
  have hbe'0 : ∀ Y ∈ S', 0 ≤ be' Y := by
    intro Y hY
    obtain ⟨Zi0, -, -, hR0, -⟩ := exists_contDiff_inverse_complexCoordinate_six P hP (le_refl P.baseBound)
    have hx : P.complexCoordinate 6 P.baseBound (Zi0 (Y + ((P.baseBound / 2 : ℝ) : ℂ))) - ((P.baseBound / 2 : ℝ) : ℂ) = Y := by rw [hR0]; ring
    have h4 := hrel P.baseBound le_rfl (Zi0 (Y + ((P.baseBound / 2 : ℝ) : ℂ))) (by rw [hx]; exact hS'Y hY)
    rw [hx] at h4
    have hsf := h4.1.2 hY
    rw [← (h4.2 hsf).1]; exact hP.cuspDepthProperties.cuspDepth_nonneg _
  let Kb := {Y ∈ S' | Y ∈ closure (P.thickStrip 3) ∧ |Y.im| ≤ 2 * π ∧ be' Y ≤ b}
  let Kt : Set ℝ := Icc 0 (scaleOfModulus P.constants P.baseModulus) ∩ {t | t * (P.constants.lengthOffset + b + 1) ≤ 1 / 2}
  let K : Set ((ℝ × ℝ) × ℂ) := (Icc 0 (P.collarLength P.baseBound)⁻¹ ×ˢ Kt) ×ˢ Kb
  have hKt : IsCompact Kt :=
    isCompact_Icc.inter_right (isClosed_le (continuous_id.mul continuous_const) continuous_const)
  have hKc : IsCompact K := (isCompact_Icc.prod hKt).prod (hcpt b)
  have hKp : ∀ q ∈ K, q ∈ O ∧ 0 < traceSecondDeriv (fun y => F (q.1, y)) q.2 := by
    rintro ⟨⟨τ', t⟩, Y⟩ ⟨⟨⟨hτ0, hτ1⟩, ⟨ht0, ht1⟩, ht2⟩, hY, -, -, hYb⟩
    apply hpos τ' t hτ0 hτ1 ⟨ht0, ht1⟩ Y hY
    have h1 : t * (P.constants.lengthOffset + be' Y) ≤ t * (P.constants.lengthOffset + b) := mul_le_mul_of_nonneg_left (by linarith) ht0
    have ht2' : t * (P.constants.lengthOffset + b + 1) ≤ 1 / 2 := ht2
    nlinarith
  have hFB := @Fact.out UniformRescaledDiscBounds _
  unfold UniformRescaledDiscBounds at hFB
  have hbO : ContDiffOn ℝ ∞ (fun p : (ℝ × ℝ) × ℂ => be' p.2) O :=
    hbe's.comp contDiffOn_snd (fun q hq => hOS q hq)
  have hfO : ContDiffOn ℝ ∞ (fun p : (ℝ × ℝ) × ℂ => (F p, be' p.2)) O := hFs.prodMk hbO
  obtain ⟨r, CF, hr0, hr1, hCF1, hK⟩ := @hFB (ℝ × ℝ) (ℝ × ℝ) _ _ _ _ _ O K
    (fun p => (F p, be' p.2)) F (fun p => be' p.2) 1 (1 / 100) hOo hKc (fun q hq => (hKp q hq).1) hfO hFs hbO
    (fun q hq => (hKp q hq).2) one_pos (by norm_num)
  obtain ⟨CT, hCT1, hCT⟩ := exists_jetBoundedOn_thickChart K F be' r CF P.constants.lengthOffset b (by linarith) hA (fun q hq => (hK q hq).2)
    (fun q hq ξ hξ => hbe'0 _ (hOS _ ((hK q hq).1 ξ (ball_subset_closedBall hξ)).1))
    (fun q hq => ⟨hbe'0 _ hq.2.1, hq.2.2.2.2⟩)
  obtain ⟨CZ, hCZ1, hCZ⟩ := exists_jetBoundedOn_of_hasUniformDerivBounds (hasUniformDerivBounds_affine 15 (fun _ : Unit => ({0} : Set ℝ) ×ˢ ball (0 : ℂ) 1)
    (fun _ => (0 : ℂ)) (fun _ => ContinuousLinearMap.snd ℝ ℝ ℂ) 1
    (fun _ => ⟨ContinuousLinearMap.norm_snd_le _ _ _, fun x hx => by
      simpa using (le_of_lt (mem_ball_zero_iff.1 hx.2))⟩))
  have hZh : JetBoundedOn 15 CZ (({0} : Set ℝ) ×ˢ ball (0 : ℂ) 1) (fun p : ℝ × ℂ => p.2) := by
    have := hCZ (); simpa using this
  set C : ℝ := max (max CT CZ) (max CF 2) with hC
  have hC1 : 1 ≤ C := le_max_of_le_left (le_max_of_le_left hCT1)
  have hCT' : CT ≤ C := le_max_of_le_left (le_max_left _ _)
  have hCZ' : CZ ≤ C := le_max_of_le_left (le_max_right _ _)
  have hCF' : CF ≤ C := le_max_of_le_right (le_max_left _ _)
  have hC2 : 2 ≤ C := le_max_of_le_right (le_max_right _ _)
  refine ⟨C, hC1, ?_⟩
  intro t ht htb B hB x0 hx0 hbx hY3 him
  obtain ⟨Zi, hZic, hZc, hR, hL⟩ := exists_contDiff_inverse_complexCoordinate_six P hP hB
  have hAB : P.collarLength P.baseBound ≤ P.collarLength B := by simp only [LengthIndependentData.collarLength]; linarith
  have hY4 : P.complexCoordinate 6 B x0 - ((B / 2 : ℝ) : ℂ) ∈ P.thickStrip 4 := by
    simp only [LengthIndependentData.thickStrip, Set.mem_setOf_eq] at hY3 ⊢; constructor <;> linarith [hY3.1, hY3.2]
  have hrel0 := hrel B hB x0 hY4
  have hY0S : P.complexCoordinate 6 B x0 - ((B / 2 : ℝ) : ℂ) ∈ S' := hrel0.1.1 hx0
  have hqK : ((((P.collarLength B)⁻¹, t), P.complexCoordinate 6 B x0 - ((B / 2 : ℝ) : ℂ)) : (ℝ × ℝ) × ℂ) ∈ K := by
    refine ⟨⟨⟨inv_nonneg.2 (by linarith), inv_anti₀ hAB0 hAB⟩, ⟨ht.1, ht.2⟩, htb⟩, hY0S, subset_closure hY3,
      ?_, ?_⟩
    · simpa using him
    · rw [← (hrel0.2 hx0).1]; exact hbx
  obtain ⟨q, hq⟩ : ∃ q : (ℝ × ℝ) × ℂ, q = (((P.collarLength B)⁻¹, t), P.complexCoordinate 6 B x0 - ((B / 2 : ℝ) : ℂ)) := ⟨_, rfl⟩
  have hq1 : q.1 = ((P.collarLength B)⁻¹, t) := by rw [hq]
  have hq2 : q.2 = P.complexCoordinate 6 B x0 - ((B / 2 : ℝ) : ℂ) := by rw [hq]
  rw [← hq] at hqK
  have hbq : P.cuspDepthOfData x0 = be' q.2 := by rw [hq2]; exact (hrel0.2 hx0).1
  obtain ⟨hKb, -⟩ := hK q hqK
  set Z0 := P.complexCoordinate 6 B x0 with hZ0
  have hψZ : ∀ ξ : ℂ, P.complexCoordinate 6 B (Zi (Z0 + (r : ℂ) * ξ)) - ((B / 2 : ℝ) : ℂ) = q.2 + r * ξ := by
    intro ξ; rw [hR, hq2]; ring
  have hin : ∀ ξ ∈ ball (0 : ℂ) 1, Zi (Z0 + (r : ℂ) * ξ) ∈ offPunctures P.baseModulus ∧
      P.cuspDepthOfData (Zi (Z0 + (r : ℂ) * ξ)) = be' (q.2 + r * ξ) ∧
      ∀ t', P.density t' 6 B (Zi (Z0 + (r : ℂ) * ξ)) = F (((P.collarLength B)⁻¹, t'), q.2 + r * ξ) := by
    intro ξ hξ
    have hS := hOS _ (hKb ξ (ball_subset_closedBall hξ)).1
    have h := hrel B hB (Zi (Z0 + (r : ℂ) * ξ)) (by rw [hψZ]; exact hS'Y hS)
    rw [hψZ] at h
    have hsf := h.1.2 hS
    exact ⟨hsf, (h.2 hsf).1, (h.2 hsf).2⟩
  have hball : ∀ ξ ∈ ball (0 : ℂ) 1, ∀ᶠ y in 𝓝 ξ, y ∈ ball (0 : ℂ) 1 := fun ξ hξ =>
    isOpen_ball.mem_nhds hξ
  have hx0ψ : Zi (Z0 + (r : ℂ) * 0) = x0 := by simp [hL, Z0]
  have hψd : ∀ y, DifferentiableAt ℝ (fun y : ℂ => Zi (Z0 + (r : ℂ) * y)) y := fun y =>
    ((hZic.comp (contDiff_const.add (contDiff_const.mul contDiff_id))).differentiable (by simp)).differentiableAt
  refine ⟨fun ξ => Zi (Z0 + (r : ℂ) * ξ), fun p => p.2, fun p => (((-(be' (q.2 + r * p.2)) / 2 : ℝ) : ℂ)),
    fun p => F (q.1, q.2 + r * p.2) + 2 * Real.log r, fun p => be' (q.2 + r * p.2), fun _ => 0, ?_⟩
  refine ⟨hx0ψ, fun ξ hξ => (hin ξ hξ).1, contDiffOn_const, fun ξ _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨jetBoundedOn_mono hZh hCZ', jetBoundedOn_mono (hCT q hqK).2.2.1 hCT', jetBoundedOn_mono (hCT q hqK).1 hCT',
      jetBoundedOn_mono (hCT q hqK).2.1 hCT'⟩
  · intro σ _ ξ _ v
    show ‖v‖ ≤ C * ‖fderiv ℝ (fun y : ℂ => y) ξ v‖
    rw [fderiv_fun_id]
    simp only [ContinuousLinearMap.coe_id', id_eq]
    nlinarith [norm_nonneg v]
  · intro σ _ ξ hξ
    refine carriesHolomorphicallyAt_rescaled_of_eventuallyEq (D' := P.fibreData t 6 B) hZic hR hr0 ?_ ?_
    · filter_upwards [hball ξ hξ] with y hy
      rw [fibreData_logDensity, (hin y hy).2.2 t, hq1]
    · filter_upwards [hball ξ hξ] with y hy
      rw [fibreData_phaseDifferential, phaseForm_six_eq_fderiv_cuspDepth]
      let Gf : ℂ → ℂ := fun x => ((-(be' (P.complexCoordinate 6 B x - ((B / 2 : ℝ) : ℂ))) / 2 : ℝ) : ℂ)
      have hVo : IsOpen {x | P.complexCoordinate 6 B x - ((B / 2 : ℝ) : ℂ) ∈ S'} :=
        hS'o.preimage (hZc.continuous.sub continuous_const)
      have hmem : Zi (Z0 + (r : ℂ) * y) ∈ {x | P.complexCoordinate 6 B x - ((B / 2 : ℝ) : ℂ) ∈ S'} := by
        show _ ∈ S'; rw [hψZ]; exact hOS _ (hKb y (ball_subset_closedBall hy)).1
      have hev : (fun x => ((-(P.cuspDepthOfData x) / 2 : ℝ) : ℂ)) =ᶠ[𝓝 (Zi (Z0 + (r : ℂ) * y))] Gf :=
        Filter.eventually_of_mem (hVo.mem_nhds hmem) fun x hx => by
          have h := hrel B hB x (hS'Y hx)
          have hsf := h.1.2 hx
          simp only [Gf, (h.2 hsf).1]
      rw [hev.fderiv_eq]
      have hbd : DifferentiableAt ℝ be' (P.complexCoordinate 6 B (Zi (Z0 + (r : ℂ) * y)) - ((B / 2 : ℝ) : ℂ)) :=
        (hbe's.contDiffAt (hS'o.mem_nhds hmem)).differentiableAt (by simp)
      have hZd : DifferentiableAt ℝ (fun x => P.complexCoordinate 6 B x - ((B / 2 : ℝ) : ℂ)) (Zi (Z0 + (r : ℂ) * y)) :=
        ((hZc.differentiable (by simp)).differentiableAt).sub_const _
      have hg1 : DifferentiableAt ℝ (fun x => be' (P.complexCoordinate 6 B x - ((B / 2 : ℝ) : ℂ))) (Zi (Z0 + (r : ℂ) * y)) :=
        DifferentiableAt.comp (g := be') (f := fun x => P.complexCoordinate 6 B x - ((B / 2 : ℝ) : ℂ)) _ hbd hZd
      have hg2 : DifferentiableAt ℝ (fun x => -(be' (P.complexCoordinate 6 B x - ((B / 2 : ℝ) : ℂ))) / 2)
          (Zi (Z0 + (r : ℂ) * y)) := by
        have h := hg1.const_mul (-(2 : ℝ)⁻¹)
        have e : (fun x => -(be' (P.complexCoordinate 6 B x - ((B / 2 : ℝ) : ℂ))) / 2) =
            fun x => (-(2 : ℝ)⁻¹) * be' (P.complexCoordinate 6 B x - ((B / 2 : ℝ) : ℂ)) := by
          funext x; ring
        rw [e]; exact h
      have hGe : Gf = Complex.ofRealCLM ∘ (fun x => -(be' (P.complexCoordinate 6 B x - ((B / 2 : ℝ) : ℂ))) / 2) := by
        funext x; simp [Gf]
      have hGd : DifferentiableAt ℝ Gf (Zi (Z0 + (r : ℂ) * y)) := by
        rw [hGe]; exact Complex.ofRealCLM.differentiableAt.comp _ hg2
      rw [← fderiv_comp y hGd (hψd y)]
      congr 1
      funext y'
      simp only [Function.comp, Gf, hR]
      have : Z0 + (r : ℂ) * y' - ((B / 2 : ℝ) : ℂ) = q.2 + r * y' := by rw [hq2]; ring
      rw [this]; simp
  · intro σ _ ξ hξ
    have hsmF : IsSmoothNear (fun y : ℂ => F (q.1, q.2 + r * y)) ξ := by
      filter_upwards [hball ξ hξ] with y hy
      exact (hFs.contDiffAt (hOo.mem_nhds (hKb y (ball_subset_closedBall hy)).1)).comp y
        (contDiffAt_const.prodMk (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)))
    have hsm : IsSmoothNear (fun y : ℂ => F (q.1, q.2 + r * y) + 2 * Real.log r) ξ := by
      filter_upwards [hsmF] with y hy; exact hy.add contDiffAt_const
    refine ⟨fun y => F (q.1, q.2 + r * y) + 2 * Real.log r, hsm, Filter.Eventually.of_forall fun _ => rfl, ?_⟩
    show C⁻¹ ≤ Laplacian.laplacian (fun y : ℂ => F (q.1, q.2 + r * y) + 2 * Real.log r) ξ
    have L := (Fact.out : TraceSecondDerivRules)
    rw [(Fact.out : CarriesHolomorphicallySpec).traceIteratedFDeriv_eq_traceSecondDeriv, (L.traceSecondDeriv_add_sub hsmF (isSmoothNear_of_contDiff contDiff_const ξ)).1, L.traceSecondDeriv_const, add_zero]
    have h1 : CF⁻¹ ≤ traceSecondDeriv (fun y : ℂ => F (q.1, q.2 + r * y)) ξ := (hKb ξ (ball_subset_closedBall hξ)).2.1
    have h2 : C⁻¹ ≤ CF⁻¹ := inv_anti₀ (by linarith) hCF'
    linarith
  · intro σ _ ξ hξ
    refine ⟨fun _ => 0, analyticAt_const, ?_⟩
    filter_upwards [hball ξ hξ] with y hy
    rw [(hin y hy).2.1]; simp
  · constructor
    · refine jetBoundedOn_congr_eventuallyEq (jetBoundedOn_mono (hCT q hqK).2.2.2 hCT') (fun ξ hξ => ?_)
      filter_upwards [hball ξ hξ] with y hy
      rw [(hin y hy).2.1, hbq]
    · intro ξ hξ
      have hev : (fun ξ => Real.log (P.constants.lengthOffset + P.cuspDepthOfData (Zi (Z0 + (r : ℂ) * ξ)))) =ᶠ[𝓝 ξ]
          fun ξ => Real.log (P.constants.lengthOffset + be' (q.2 + r * ξ)) := by
        filter_upwards [hball ξ hξ] with y hy; rw [(hin y hy).2.1]
      rw [hev.fderiv_eq]
      have hS := hOS _ (hKb ξ (ball_subset_closedBall hξ)).1
      have hgd : DifferentiableAt ℝ (fun ξ : ℂ => be' (q.2 + r * ξ)) ξ :=
        ((hbe's.contDiffAt (hS'o.mem_nhds hS)).differentiableAt (by simp)).comp ξ
          ((differentiableAt_id.const_mul (r : ℂ)).const_add q.2)
      have hnn : 0 ≤ be' (q.2 + r * ξ) := hbe'0 _ hS
      have hne : P.constants.lengthOffset + be' (q.2 + r * ξ) ≠ 0 := by linarith
      rw [((hgd.hasFDerivAt.const_add P.constants.lengthOffset).log hne).fderiv, norm_smul]
      have hb : ‖fderiv ℝ (fun ξ : ℂ => be' (q.2 + r * ξ)) ξ‖ ≤ 1 / 100 :=
        (hKb ξ (ball_subset_closedBall hξ)).2.2
      have hi : ‖(P.constants.lengthOffset + be' (q.2 + r * ξ))⁻¹‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_of_pos (by positivity)]; apply inv_le_one_of_one_le₀; linarith
      calc _ ≤ 1 * (1 / 100) := mul_le_mul hi hb (norm_nonneg _) zero_le_one
        _ = 1 / 100 := by ring
  · intro ξ
    have hr2 : 2 * r < P.baseModulus / 2 + B := by
      have : 0 < B := by linarith
      linarith
    obtain ⟨T, hT, hT'⟩ := exists_finset_card_le_of_preimage_latticePoint P hP hB Zi hR Z0 hr0 hr2 ξ
    refine ⟨T, ?_, hT'⟩
    have hpi : r / π ≤ 1 := by
      rw [div_le_one Real.pi_pos]; linarith [Real.pi_gt_three]
    linarith

end MonopoleEquations.EndRegionCharts
