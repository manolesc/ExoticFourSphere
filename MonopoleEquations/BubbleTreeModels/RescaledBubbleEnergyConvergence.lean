import MonopoleEquations.BubbleTreeModels.RescaledEnergyDensityIntegral
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion Uniformity
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace EnergyMeasureConvergence

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X]
  [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜} {hB : GaugeEquivalentOffFinite B B} {𝒟 : DeformationPath B} {p : ThickeningChoice 𝒜 r s V} {ε₀ : ℝ} {k : ℕ} {ι : Type}
  {l : Filter ι} {z : ι → StabilizedConfiguration 𝒜 r s V p.numWords} {χ : ι → Fin k → ThickenedTargetSpace 𝒜 V p.numWords} {T : BubbleTree B p.numWords k} {S : Finset X}
  {g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} {m : X → GaugeFactor r s → ℕ} {lam : Fin T.numVertices → ι → ℝ} {ch : Fin 𝒜.numCharts → Fin T.numVertices → Fin 𝒜.numCharts}
  {zv : Fin 𝒜.numCharts → Fin T.numVertices → ι → RealFourSpace} {gv : Fin 𝒜.numCharts → Fin T.numVertices → ι → RealFourSpace → GaugeAmbientAlgebra r s} {C : ChartCutoffs 𝒜}

theorem tendsto_energyFunctional_rescaled_bubble [Fact HasSmoothOperations] [Fact AtlasPropertiesHold] [Fact LeftRightMulIsDoubleCover] [l.NeBot] (hv : P.IsQuaternionicUnitary)
    (H : TendstoBubbleTreeInAllCharts (P := P) l hB 𝒟 p ε₀ z χ T S g m lam ch zv gv) (a : Fin 𝒜.numCharts) (v : Fin T.numVertices)
    (ξ : ι → BubbleParameters r s) (ξ₀ : BubbleParameters r s) (φ : RealFourSpace → ℝ) (hφ : IsContinuousTestFunction φ) (hρ : ∀ᶠ n in l, C.innerCutoff a (ξ n).1 ≠ 0)
    (hpt : T.basePoint v ∈ (𝒜.chart a).source) (h0 : 0 < ξ₀.2.1) (Y : ι → RealFourSpace)
    (hY : ∀ᶠ n in l, (ξ n).1 = rescalingMap ((𝒟.metric (z n).time).frame a) (zv a v n) (lam v n) ((T.changeCharts (ch a)).spinFrame v) (Y n))
    (hYc : Tendsto (fun n => (Y n, (ξ n).2.1 / lam v n)) l (𝓝 (ξ₀.1, ξ₀.2.1))) :
    Tendsto (fun n => let Λ := (BubbleTree.ofStabilizedConfiguration (⟨B, hB⟩ : LiftedPrincipalBundle.EquivalentOffFinite B) (z n) (χ n)).localModel 𝒟.metric C a none
      Λ.energyFunctional fun u => φ (Λ.rescaledCoord (ξ n).1 (ξ n).2.1 u)) l
      (𝓝 (let Λ := T.localModel 𝒟.metric C a (some v); Λ.energyFunctional fun u => φ (Λ.rescaledCoord ξ₀.1 ξ₀.2.1 u))) := by
  classical
  have hA : 𝒜.IsAdmissible := (‹Fact AtlasPropertiesHold›).out 𝒜
  obtain ⟨hp1, hp2, hpq1, hpq2⟩ := norm_spinFrame_changeCharts_eq_one H hpt
  set pq := (T.changeCharts (ch a)).spinFrame v with hpq
  set O := leftRightMulCLM (star pq.1) (star pq.2) with hO
  have hs1 : ‖star pq.1‖ = 1 := by rw [norm_star]; exact hp1
  have hs2 : ‖star pq.2‖ = 1 := by rw [norm_star]; exact hp2
  have hOiso : ∀ w, ‖O w‖ = ‖w‖ := norm_leftRightMulCLM_apply hs1 hs2
  have hOdet : O.det = 1 := leftRightMulCLM_det hs1 hs2
  have hinv : (leftRightMulCLM pq.1 pq.2).inverse = O := leftRightMulCLM_inverse hp1 hp2
  set x0 := 𝒜.chart a (T.basePoint v) with hx0
  have hx0U : x0 ∈ 𝒜.chartTarget a := (𝒜.chart a).map_source hpt
  have e : ch a v = a := (H.chartChoice_spec a).2 v hpt
  have hZ : Tendsto (zv a v) l (𝓝 x0) := by
    have h := ((H.tendsto_changeCharts a).scale_pos_and_tendsto v).2.2
    simpa [BubbleTree.changeCharts, e] using h
  have hlpos : ∀ n, 0 < lam v n := ((H.tendsto_changeCharts a).scale_pos_and_tendsto v).1
  have hl0 : Tendsto (lam v) l (𝓝 0) := ((H.tendsto_changeCharts a).scale_pos_and_tendsto v).2.1
  have ht : Tendsto (fun n => (z n).time) l (𝓝 T.configuration.time) := (H.tendsto_changeCharts a).tendsto_base.tendsto_time
  have hEZ : Tendsto (fun n => (𝒟.metric (z n).time).frame a (zv a v n)) l (𝓝 ((𝒟.metric T.configuration.time).frame a x0)) :=
    tendsto_metric_frame_apply ht hZ hx0U
  have hYt : Tendsto Y l (𝓝 ξ₀.1) := (continuous_fst.tendsto (ξ₀.1, ξ₀.2.1)).comp hYc
  have hml : Tendsto (fun n => (ξ n).2.1 / lam v n) l (𝓝 ξ₀.2.1) :=
    (continuous_snd.tendsto (ξ₀.1, ξ₀.2.1)).comp hYc
  have hc : Tendsto (fun n => (ξ n).2.1⁻¹ * lam v n) l (𝓝 ξ₀.2.1⁻¹) :=
    (hml.inv₀ h0.ne').congr fun n => by rw [inv_div, div_eq_inv_mul]
  have hRn : ∀ {κ : Type} {l' : Filter κ} (nn : κ → ι) (ww : κ → RealFourSpace) (w0 : RealFourSpace), Tendsto nn l' l →
      Tendsto ww l' (𝓝 w0) →
      Tendsto (fun q => rescalingMap ((𝒟.metric (z (nn q)).time).frame a) (zv a v (nn q)) (lam v (nn q)) pq (ww q)) l' (𝓝 x0) := by
    intro κ l' nn ww w0 hn hw
    have h1 := (hZ.comp hn).add ((hl0.comp hn).smul
      (tendsto_apply_of_tendsto (hEZ.comp hn) ((O.continuous.tendsto w0).comp hw)))
    rw [zero_smul, add_zero] at h1
    exact h1
  have hy : Tendsto (fun n => (ξ n).1) l (𝓝 x0) :=
    (hRn id Y ξ₀.1 tendsto_id hYt).congr' (hY.mono fun n h => h.symm)
  have hx0ρ : x0 ∈ tsupport (C.innerCutoff a) := mem_closure_of_tendsto hy hρ
  have hrt1 := eventually_outerCutoff_eq_one (C := C) a hx0ρ
  have hEy := tendsto_metric_frame_apply (𝒟 := 𝒟) ht hy hx0U
  have hE0 : ((𝒟.metric T.configuration.time).frame a x0).IsInvertible := metric_frame_isInvertible T.configuration.time hx0U
  have hEyi := tendsto_inverse_of_isInvertible hEy hE0
  have hd0 : ((𝒟.metric T.configuration.time).frame a x0).det ≠ 0 := det_ne_zero_of_isInvertible hE0
  set G : ι → RealFourSpace →L[ℝ] RealFourSpace := fun n => ((ξ n).2.1⁻¹ * lam v n) • (((𝒟.metric (z n).time).frame a (ξ n).1).inverse.comp
    (((𝒟.metric (z n).time).frame a (zv a v n)).comp O)) with hGdef
  set R : ι → RealFourSpace → RealFourSpace := fun n w => rescalingMap ((𝒟.metric (z n).time).frame a) (zv a v n) (lam v n) pq w with hRdef
  set Θ : ι → RealFourSpace → ℝ := fun n w => φ (G n (w - Y n)) * C.outerCutoff a (R n w) * ((𝒟.metric (z n).time).frame a).volumeDensity (R n w) *
    |((𝒟.metric (z n).time).frame a (zv a v n)).det| with hΘ
  set F : ι → RealFourSpace → ℝ := fun n w => lam v n ^ 4 * antiSelfDualEnergyDensity ((𝒟.metric (z n).time).frame a) ((z n).configuration.potential a) (R n w) with hF
  set ψ0 : RealFourSpace → ℝ := fun w => φ (ξ₀.2.1⁻¹ • O (w - ξ₀.1)) with hψ0
  have hR : ∀ n w, R n w = zv a v n + lam v n • (𝒟.metric (z n).time).frame a (zv a v n) (O w) := fun n w => rfl
  have hGa : ∀ n w, G n w = ((ξ n).2.1⁻¹ * lam v n) •
      ((𝒟.metric (z n).time).frame a (ξ n).1).inverse ((𝒟.metric (z n).time).frame a (zv a v n) (O w)) := fun n w => rfl
  have hψ0c : Continuous ψ0 := hφ.1.comp (by fun_prop)
  have hG : Tendsto G l (𝓝 (ξ₀.2.1⁻¹ • (((𝒟.metric T.configuration.time).frame a x0).inverse.comp (((𝒟.metric T.configuration.time).frame a x0).comp O)))) :=
    hc.smul (tendsto_comp_of_tendsto hEyi (tendsto_comp_of_tendsto hEZ tendsto_const_nhds))
  have hG0 : ∀ w, (ξ₀.2.1⁻¹ • (((𝒟.metric T.configuration.time).frame a x0).inverse.comp (((𝒟.metric T.configuration.time).frame a x0).comp O))) w =
      ξ₀.2.1⁻¹ • O w := by
    intro w
    rw [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      (hE0.inverse_apply_eq).2 rfl]
  have hcc : ∀ w0, Tendsto (fun q : ι × RealFourSpace => Θ q.1 q.2) (l ×ˢ 𝓝 w0) (𝓝 (ψ0 w0)) := by
    intro w0
    have hRq := hRn Prod.fst Prod.snd w0 tendsto_fst tendsto_snd
    have h1 : Tendsto (fun q : ι × RealFourSpace => G q.1 (q.2 - Y q.1)) (l ×ˢ 𝓝 w0) (𝓝 (ξ₀.2.1⁻¹ • O (w0 - ξ₀.1))) := by
      rw [← hG0]
      exact tendsto_apply_of_tendsto (hG.comp tendsto_fst) (tendsto_snd.sub (hYt.comp tendsto_fst))
    have h2 : Tendsto (fun q : ι × RealFourSpace => C.outerCutoff a (R q.1 q.2)) (l ×ˢ 𝓝 w0) (𝓝 1) := by
      rw [← hrt1.self_of_nhds]; exact ((C.contDiff_innerCutoff_outerCutoff a).2.continuous.tendsto _).comp hRq
    have h3 : Tendsto (fun q : ι × RealFourSpace => ((𝒟.metric (z q.1).time).frame a).volumeDensity (R q.1 q.2)) (l ×ˢ 𝓝 w0)
        (𝓝 |((𝒟.metric T.configuration.time).frame a x0).det|⁻¹) :=
      (((ContinuousLinearMap.continuous_det.tendsto _).comp
        (tendsto_metric_frame_apply (ht.comp tendsto_fst) hRq hx0U)).abs).inv₀ (abs_ne_zero.2 hd0)
    have h4 : Tendsto (fun q : ι × RealFourSpace => |((𝒟.metric (z q.1).time).frame a (zv a v q.1)).det|) (l ×ˢ 𝓝 w0)
        (𝓝 |((𝒟.metric T.configuration.time).frame a x0).det|) :=
      ((ContinuousLinearMap.continuous_det.tendsto _).comp (hEZ.comp tendsto_fst)).abs
    have h5 := ((((hφ.1.tendsto _).comp h1).mul h2).mul h3).mul h4
    rw [mul_one, inv_mul_cancel_right₀ (abs_ne_zero.2 hd0)] at h5
    exact h5
  obtain ⟨Rφ0, hRφ0⟩ := hφ.2.isCompact.isBounded.subset_closedBall (0 : RealFourSpace)
  set Rφ := max Rφ0 0 with hRφ
  have hRφnn : 0 ≤ Rφ := le_max_right _ _
  have hφz : ∀ x, Rφ < ‖x‖ → φ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport fun h => by
    have := hRφ0 h
    rw [mem_closedBall, dist_zero_right] at this
    linarith [le_max_left Rφ0 0]
  set ρ := ‖ξ₀.1‖ + 1 + 2 * ξ₀.2.1 * Rφ with hρdef
  have hμR : 0 ≤ ξ₀.2.1 * Rφ := mul_nonneg h0.le hRφnn
  have hψ0z : ∀ w, ρ < ‖w‖ → ψ0 w = 0 := by
    intro w hw
    apply hφz
    rw [norm_smul, hOiso, Real.norm_eq_abs, abs_inv, abs_of_pos h0, lt_inv_mul_iff₀ h0]
    have := norm_sub_norm_le w ξ₀.1
    linarith
  have hψ0cpt : HasCompactSupport ψ0 :=
    HasCompactSupport.intro (isCompact_closedBall (0 : RealFourSpace) ρ) fun w hw => hψ0z w (by simpa using hw)
  have hlow := eventually_half_mul_norm_le_norm_apply (inv_pos.2 h0) hG fun w => by
    rw [hG0, norm_smul, hOiso, Real.norm_eq_abs, abs_inv, abs_of_pos h0]
  have hΘz : ∀ᶠ n in l, ∀ w, ρ < ‖w‖ → Θ n w = 0 := by
    filter_upwards [hlow, hYt.eventually (Metric.ball_mem_nhds ξ₀.1 one_pos)] with n hn hYn w hw
    have hφ0 : φ (G n (w - Y n)) = 0 := by
      apply hφz
      have h1 := hn (w - Y n)
      rw [dist_eq_norm] at hYn
      have h2 := norm_sub_norm_le w (Y n)
      have h3 := norm_sub_norm_le (Y n) ξ₀.1
      have h4 : 2 * ξ₀.2.1 * Rφ < ‖w - Y n‖ := by linarith
      have h5 : ξ₀.2.1⁻¹ / 2 * (2 * ξ₀.2.1 * Rφ) = Rφ := by field_simp
      have h6 : ξ₀.2.1⁻¹ / 2 * (2 * ξ₀.2.1 * Rφ) < ξ₀.2.1⁻¹ / 2 * ‖w - Y n‖ :=
        mul_lt_mul_of_pos_left h4 (by positivity)
      linarith
    simp only [hΘ, hφ0, zero_mul]
  obtain ⟨δ, hδ, hδr⟩ := Metric.eventually_nhds_iff.1 hrt1
  have hRball : ∀ᶠ n in l, ∀ w, ‖w‖ ≤ ρ + 1 → C.outerCutoff a (R n w) = 1 := by
    have ht0 : Tendsto (fun n => ‖zv a v n - x0‖ + lam v n * ‖(𝒟.metric (z n).time).frame a (zv a v n)‖ * (ρ + 1)) l
        (𝓝 0) := by
      have := ((hZ.sub_const x0).norm).add ((hl0.mul hEZ.norm).mul_const (ρ + 1))
      simpa using this
    filter_upwards [ht0.eventually (gt_mem_nhds hδ)] with n hn w hw
    apply hδr
    rw [dist_eq_norm, hR]
    have h1 : ‖lam v n • (𝒟.metric (z n).time).frame a (zv a v n) (O w)‖ ≤
        lam v n * ‖(𝒟.metric (z n).time).frame a (zv a v n)‖ * (ρ + 1) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hlpos n), mul_assoc]
      refine mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans ?_) (hlpos n).le
      rw [hOiso]; exact mul_le_mul_of_nonneg_left hw (norm_nonneg _)
    calc ‖zv a v n + lam v n • (𝒟.metric (z n).time).frame a (zv a v n) (O w) - x0‖
        = ‖(zv a v n - x0) + lam v n • (𝒟.metric (z n).time).frame a (zv a v n) (O w)‖ := by congr 1; abel
      _ ≤ ‖zv a v n - x0‖ + ‖lam v n • (𝒟.metric (z n).time).frame a (zv a v n) (O w)‖ := norm_add_le _ _
      _ < δ := by linarith
  have hpot : ∀ᶠ n in l, (LiftedPrincipalBundle.EquivalentOffFinite.metric (⟨B, hB⟩ : B.EquivalentOffFinite) 𝒟.metric (z n).time).IsConnection (z n).configuration.potential :=
    H.eventually_trivialTree_isAdmissible.mono fun n hn => hn.isSolution.isSmoothConfiguration.isConnection
  have hrtc : Continuous (C.outerCutoff a) := (C.contDiff_innerCutoff_outerCutoff a).2.continuous
  have hsub : tsupport (C.outerCutoff a) ⊆ 𝒜.chartTarget a := (C.hasCompactSupport_outerCutoff a).2
  have hRc : ∀ n, Continuous (R n) := fun n => by
    have : Continuous fun w => zv a v n + lam v n • (𝒟.metric (z n).time).frame a (zv a v n) (O w) := by fun_prop
    exact this.congr fun w => (hR n w).symm
  have hHc : ∀ᶠ n in l, Continuous (fun u => C.outerCutoff a u * (antiSelfDualEnergyDensity ((𝒟.metric (z n).time).frame a) ((z n).configuration.potential a) u *
      ((𝒟.metric (z n).time).frame a).volumeDensity u)) := hpot.mono fun n hn =>
    continuous_mul_of_tsupport_subset (hA.isOpen_chartTarget a) hrtc hsub
      ((continuousOn_antiSelfDualEnergyDensity hv _ hn a).mul (continuousOn_volumeDensity ((𝒟.metric (z n).time).frame_isSmoothOn a)))
  have hGc : ∀ᶠ n in l, Continuous (fun u => C.outerCutoff a u * antiSelfDualEnergyDensity ((𝒟.metric (z n).time).frame a) ((z n).configuration.potential a) u) :=
    hpot.mono fun n hn => continuous_mul_of_tsupport_subset (hA.isOpen_chartTarget a) hrtc hsub (continuousOn_antiSelfDualEnergyDensity hv _ hn a)
  have hI1 : ∀ᶠ n in l, Integrable (fun w => Θ n w * F n w) := by
    filter_upwards [hHc, hΘz] with n hn hz
    have hcont : Continuous (fun w => Θ n w * F n w) := by
      have : Continuous (fun w => φ (G n (w - Y n)) * |((𝒟.metric (z n).time).frame a (zv a v n)).det| * lam v n ^ 4 *
          (C.outerCutoff a (R n w) * (antiSelfDualEnergyDensity ((𝒟.metric (z n).time).frame a) ((z n).configuration.potential a) (R n w) *
            ((𝒟.metric (z n).time).frame a).volumeDensity (R n w)))) :=
        (((hφ.1.comp ((G n).continuous.comp (continuous_id.sub continuous_const))).mul
          continuous_const).mul continuous_const).mul (hn.comp (hRc n))
      refine this.congr fun w => ?_
      simp only [hΘ, hF]; ring
    refine hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_closedBall (0 : RealFourSpace) ρ) fun w hw => ?_)
    rw [hz w (by simpa using hw), zero_mul]
  have hI2 : ∀ {β : RealFourSpace → ℝ}, Continuous β → (∀ w, ρ + 1 < ‖w‖ → β w = 0) →
      ∀ᶠ n in l, Integrable (fun w => β w * F n w) := by
    intro β hβ hβz
    filter_upwards [hGc, hRball] with n hn hb
    have hcont : Continuous (fun w => β w * (lam v n ^ 4 *
        (C.outerCutoff a (R n w) * antiSelfDualEnergyDensity ((𝒟.metric (z n).time).frame a) ((z n).configuration.potential a) (R n w)))) :=
      hβ.mul (continuous_const.mul (hn.comp (hRc n)))
    have heq : (fun w => β w * F n w) = fun w => β w * (lam v n ^ 4 *
        (C.outerCutoff a (R n w) * antiSelfDualEnergyDensity ((𝒟.metric (z n).time).frame a) ((z n).configuration.potential a) (R n w))) := by
      funext w
      by_cases hw : ‖w‖ ≤ ρ + 1
      · rw [hb w hw, one_mul]
      · rw [hβz w (by linarith), zero_mul, zero_mul]
    rw [heq]
    refine hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_closedBall (0 : RealFourSpace) (ρ + 1)) fun w hw => ?_)
    rw [hβz w (by simpa using hw), zero_mul]
  have hU0 := forall_eventually_abs_sub_le_of_tendsto_prod (K := closedBall (0 : RealFourSpace) ρ) (isCompact_closedBall _ _) hψ0c (fun x _ => hcc x)
  have hU : ∀ ε > 0, ∀ᶠ n in l, ∀ w, |Θ n w - ψ0 w| ≤ ε * plateauFunction ρ w := by
    intro ε hε
    filter_upwards [hU0 ε hε, hΘz] with n hn hz w
    by_cases hw : ‖w‖ ≤ ρ
    · rw [plateauFunction_eq_one_of_norm_le ρ hw, mul_one]; exact hn w (by simpa using hw)
    · push Not at hw
      rw [hz w hw, hψ0z w hw, sub_zero, abs_zero]
      exact mul_nonneg hε.le (plateauFunction_nonneg ρ w)
  have main := tendsto_integral_mul_of_uniform_approx (Θ := Θ) (F := F) (ψ := ψ0) (β := plateauFunction ρ)
    (Eventually.of_forall fun n w => mul_nonneg (pow_nonneg (hlpos n).le 4) (antiSelfDualEnergyDensity_nonneg _ _ _)) hU hI1
    (hI2 hψ0c fun w hw => hψ0z w (by linarith)) (hI2 (continuous_plateauFunction ρ) fun w hw => plateauFunction_eq_zero_of_lt_norm ρ hw)
    (tendsto_integral_mul_rescaled_energyDensity H hpt ψ0 hψ0c hψ0cpt) (tendsto_integral_mul_rescaled_energyDensity H hpt (plateauFunction ρ) (continuous_plateauFunction ρ) (hasCompactSupport_plateauFunction ρ))
  have hZU : ∀ᶠ n in l, zv a v n ∈ 𝒜.chartTarget a := hZ.eventually ((hA.isOpen_chartTarget a).mem_nhds hx0U)
  have hL : ∀ᶠ n in l, (let Λ := (BubbleTree.ofStabilizedConfiguration (⟨B, hB⟩ : LiftedPrincipalBundle.EquivalentOffFinite B) (z n) (χ n)).localModel 𝒟.metric C a none
      Λ.energyFunctional fun u => φ (Λ.rescaledCoord (ξ n).1 (ξ n).2.1 u)) = ∫ w, Θ n w * F n w := by
    filter_upwards [hY, hZU] with n hYn hZn
    simp only [BubbleTree.localModel, ChartPotentialData.rescaledCoord, BubbleTree.ofStabilizedConfiguration]
    rw [Finset.sum_eq_zero fun x _ => Fin.elim0 x, add_zero]
    have hdet : (lam v n • ((𝒟.metric (z n).time).frame a (zv a v n)).comp O).det ≠ 0 := by
      rw [det_smul_comp, hOdet, mul_one]
      exact mul_ne_zero (pow_ne_zero _ (hlpos n).ne') (det_ne_zero_of_isInvertible (metric_frame_isInvertible _ hZn))
    refine (integral_eq_abs_det_mul_integral_comp _ hdet (zv a v n) _).trans ?_
    rw [det_smul_comp, hOdet, mul_one, abs_mul, abs_pow, abs_of_pos (hlpos n), ← integral_const_mul]
    apply integral_congr_ae
    refine Eventually.of_forall fun w => ?_
    have hsub : R n w - (ξ n).1 = lam v n • (𝒟.metric (z n).time).frame a (zv a v n) (O (w - Y n)) := by
      rw [hYn]; exact rescalingMap_sub _ _ _ _ _ _
    have harg : (ξ n).2.1⁻¹ • ((𝒟.metric (z n).time).frame a (ξ n).1).inverse (R n w - (ξ n).1) = G n (w - Y n) := by
      rw [hsub, map_smul, smul_smul]; rfl
    show lam v n ^ 4 * |((𝒟.metric (z n).time).frame a (zv a v n)).det| *
      (φ ((ξ n).2.1⁻¹ • ((𝒟.metric (z n).time).frame a (ξ n).1).inverse (R n w - (ξ n).1)) *
        (C.outerCutoff a (R n w) * antiSelfDualEnergyDensity ((𝒟.metric (z n).time).frame a) ((z n).configuration.potential a) (R n w) * ((𝒟.metric (z n).time).frame a).volumeDensity (R n w))) =
      Θ n w * F n w
    rw [harg]
    simp only [hΘ, hF]
    ring
  have hRHS : (let Λ := T.localModel 𝒟.metric C a (some v); Λ.energyFunctional fun u => φ (Λ.rescaledCoord ξ₀.1 ξ₀.2.1 u)) =
      (∫ y, ψ0 y * (T.bubble v).energyDensity y) + ∑ c, if T.parent c = some v then T.descendantEnergy c * ψ0 (T.attachingPoint c) else 0 := by
    have hfr : leftRightMulCLM ((T.spinFrame v).1 * (T.chartTransition a v).1) ((T.spinFrame v).2 * (T.chartTransition a v).2.1) = leftRightMulCLM pq.1 pq.2 := by
      rw [hpq1, hpq2]
    simp only [BubbleTree.localModel, ChartPotentialData.rescaledCoord, hfr, hinv]
    rfl
  rw [hRHS]
  exact main.congr' (hL.mono fun n h => h.symm)

end EnergyMeasureConvergence
end MonopoleEquations
