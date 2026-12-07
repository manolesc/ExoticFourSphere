import MonopoleEquations.NeckMetricEstimates.OrientationReversingLoop
import MonopoleEquations.NeckMetricEstimates.FrameChangePullback
import MonopoleEquations.ConnectionsAndCurvature.LocalIsometryConnectionNaturality
import MonopoleEquations.ConnectionsAndCurvature.FiniteAtlasSmoothGluing
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology ENNReal
open MeasureTheory Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace ComplexStructureSignTransport
open FrameChangePullback

theorem inverse_apply_self {A : RealFourSpace →L[ℝ] RealFourSpace} (h : A.IsInvertible) (v : RealFourSpace) : A.inverse (A v) = v := by
  obtain ⟨E, rfl⟩ := h
  simp [ContinuousLinearMap.inverse_equiv]

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {r s : ℕ} {V : Type}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}
  {Ω : Set X} {W : Set RealFourSpace} {ψ : RealFourSpace → X} {e : Frame} {O : Fin 𝒜.numCharts → RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)}

theorem coframe_fderiv_chart_comp (M : CompatibleMetric B) (hL : M.frameGeometry.IsLocalIsometry Ω W ψ e O) {a : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ W)
    (ha : ψ x ∈ (𝒜.chart a).source) (w : RealFourSpace) :
    (M.frame a).coframe (𝒜.chart a (ψ x)) (fderiv ℝ (𝒜.chart a ∘ ψ) x w) = O a x (e.coframe x w) := by
  have hxa : x ∈ W ∩ ψ ⁻¹' (𝒜.chart a).source := ⟨hx, ha⟩
  have hI := hL.isLocalIsometry_chart a
  have hinv : (M.frame a (𝒜.chart a (ψ x))).IsInvertible := hI.target_smoothOn.isInvertible _ (hI.mapsTo hxa)
  have hinve : (e x).IsInvertible := hL.frame_isSmoothOn.isInvertible x hx
  have e1 := DFunLike.congr_fun (hI.fderiv_comp_frame_eq x hxa) (e.coframe x w)
  have e2 : e x (e.coframe x w) = w := apply_inverse_apply_of_isInvertible hinve w
  simp only [ContinuousLinearMap.comp_apply, Function.comp_apply] at e1
  rw [e2] at e1
  rw [e1]
  exact inverse_apply_self hinv _

theorem isControlledMap_of_isLocalIsometry (M : CompatibleMetric B) (hL : M.frameGeometry.IsLocalIsometry Ω W ψ e O) {ζ : X → ℝ} {K : Set RealFourSpace} {C : ℝ}
    (hK : K ⊆ W) (hmaps : ∀ z ∈ W, ψ z ∈ Ω) (hone : ∀ z ∈ K, ζ (ψ z) = 1)
    (hco : ∀ z ∈ K, ‖e.coframe z‖ ≤ C) : M.IsControlledMap Ω ζ ψ W K C where
  isOpen := hL.frame_isSmoothOn.isOpen
  subset := hK
  continuousOn := hL.continuousOn
  mapsTo := hmaps
  cutoff_eq_one := hone
  contDiffOn_chart_comp a := (hL.isLocalIsometry_chart a).contDiffOn.of_le (by norm_num)
  norm_coframe_fderiv_le a z hz ha v := by
    rw [coframe_fderiv_chart_comp M hL (hK hz) ha v, (hL.isLocalIsometry_chart a).norm_frameChange_apply z ⟨hK hz, ha⟩]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hco z hz) (norm_nonneg _))

theorem isControlledMap_curve (M : CompatibleMetric B) (hL : M.frameGeometry.IsLocalIsometry Ω W ψ e O) {ζ : X → ℝ} {D : Set RealFourSpace} {C H : ℝ}
    {c : ℝ → RealFourSpace} (hDW : D ⊆ W) (hmaps : ∀ z ∈ W, ψ z ∈ Ω) (hc : ContDiffOn ℝ 1 c (Ioo 0 H))
    (hline : ∀ h ∈ Ioo (0 : ℝ) H, c h ∈ D ∧ ζ (ψ (c h)) = 1 ∧ ‖e.coframe (c h) (deriv c h)‖ ≤ C) :
    M.IsControlledMap Ω ζ (fun h => ψ (c h)) (Ioo 0 H) (Ioo 0 H) C where
  isOpen := isOpen_Ioo
  subset := subset_rfl
  continuousOn := hL.continuousOn.comp hc.continuousOn (fun h hh => hDW (hline h hh).1)
  mapsTo h hh := hmaps _ (hDW (hline h hh).1)
  cutoff_eq_one h hh := (hline h hh).2.1
  contDiffOn_chart_comp a := by
    have h1 : ContDiffOn ℝ 1 (𝒜.chart a ∘ ψ) (W ∩ ψ ⁻¹' (𝒜.chart a).source) :=
      (hL.isLocalIsometry_chart a).contDiffOn.of_le (by norm_num)
    exact h1.comp (hc.mono inter_subset_left) (fun h hh => ⟨hDW (hline h hh.1).1, hh.2⟩)
  norm_coframe_fderiv_le a h hh ha v := by
    have hx : c h ∈ W ∩ ψ ⁻¹' (𝒜.chart a).source := ⟨hDW (hline h hh).1, ha⟩
    have hd1 : DifferentiableAt ℝ (𝒜.chart a ∘ ψ) (c h) :=
      ((hL.isLocalIsometry_chart a).contDiffOn.contDiffAt ((isOpen_inter_preimage hL hL.frame_isSmoothOn.isOpen (𝒜.chart a).open_source).mem_nhds hx)).differentiableAt
        (by norm_num)
    have hd2 : DifferentiableAt ℝ c h := (hc.contDiffAt (isOpen_Ioo.mem_nhds hh)).differentiableAt (by norm_num)
    have hfd : fderiv ℝ (𝒜.chart a ∘ fun h => ψ (c h)) h = fderiv ℝ (𝒜.chart a ∘ ψ) (c h) ∘L fderiv ℝ c h :=
      fderiv_comp h hd1 hd2
    have hv : fderiv ℝ c h v = v • deriv c h := by
      calc fderiv ℝ c h v = fderiv ℝ c h (v • (1 : ℝ)) := by rw [smul_eq_mul, mul_one]
        _ = v • deriv c h := map_smul _ _ _
    rw [hfd, ContinuousLinearMap.comp_apply, hv, map_smul, map_smul, coframe_fderiv_chart_comp M hL hx.1 ha, norm_smul,
      (hL.isLocalIsometry_chart a).norm_frameChange_apply _ hx, mul_comm]
    exact mul_le_mul_of_nonneg_right (hline h hh).2.2 (norm_nonneg v)

theorem complexStructureSign_transition [Fact OrthogonalComplexStructureFacts] (hA : 𝒜.IsAdmissible) (M : CompatibleMetric B) (hL : M.frameGeometry.IsLocalIsometry Ω W ψ e O)
    (hN : B.NormalizesImagIOn Ω) {y : RealFourSpace} (hy : y ∈ W) (hΩ : ψ y ∈ Ω) {a b : Fin 𝒜.numCharts}
    (ha : ψ y ∈ (𝒜.chart a).source) (hb : ψ y ∈ (𝒜.chart b).source) :
    complexStructureSign (O b y) = complexStructureSign (O a y) * conjImagISign (B.liftedTransition a b (𝒜.chart a (ψ y))).1 := by
  have hz : 𝒜.chart a (ψ y) ∈ 𝒜.overlap a b ∩ 𝒜.chartTargetOver Ω a := by
    refine ⟨⟨(𝒜.chart a).map_source ha, ?_⟩, chart_mem_chartTargetOver hΩ ha⟩
    show (𝒜.chart a).symm (𝒜.chart a (ψ y)) ∈ (𝒜.chart b).source
    rw [(𝒜.chart a).left_inv ha]; exact hb
  have hc := frameChange_eq_transitionRotation_comp hA hL hL.frame_isSmoothOn.isOpen hy ha hb
  obtain ⟨hlin, hsg⟩ := isOrientedOrthogonal_and_sign_leftRightMulCLM_star (B.liftedTransition_mem_unitary a b _ hz.1) (hN a b _ hz)
  rw [hc]
  exact ((Fact.out : OrthogonalComplexStructureFacts).complexStructureSign_comp hlin (isOrientedOrthogonalNormalizingIf_of_isLocalIsometry hL hy ha hΩ)).trans (by rw [hsg, mul_comm])

theorem isContinuousSignBranch [Fact OrthogonalComplexStructureFacts] (hA : 𝒜.IsAdmissible) (M : CompatibleMetric B) (hL : M.frameGeometry.IsLocalIsometry Ω W ψ e O)
    (hN : B.NormalizesImagIOn Ω) {Z : Type} [TopologicalSpace Z] (f : Z → RealFourSpace) {Q : Set Z}
    (hf : ContinuousOn f Q) (hQ : MapsTo f Q W) (hmaps : ∀ z ∈ Q, ψ (f z) ∈ Ω) {sg : ℝ}
    (hsg : sg = 1 ∨ sg = -1) :
    B.IsContinuousSignBranch (fun z => ψ (f z)) Q (fun a z => sg * complexStructureSign (O a (f z))) where
  eq_one_or_eq_neg_one a z hz ha := by
    rcases complexStructureSign_eq_one_or_neg_one (isOrientedOrthogonalNormalizingIf_of_isLocalIsometry hL (hQ hz) ha (hmaps z hz)) with h | h <;> rcases hsg with h' | h' <;>
      simp only [h, h'] <;> norm_num
  continuousOn a := by
    have hO : ContinuousOn (O a) (W ∩ ψ ⁻¹' (𝒜.chart a).source) :=
      ((Fact.out : LocalIsometryNaturality).contDiffOn_frameChange (hL.isLocalIsometry_chart a)).continuousOn
    exact continuousOn_const.mul (continuous_complexStructureSign.comp_continuousOn
      (hO.comp (hf.mono inter_subset_left) (fun z hz => ⟨hQ hz.1, hz.2⟩)))
  eq_mul_conjImagISign a b z hz ha hb := by
    show sg * complexStructureSign (O b (f z)) = sg * complexStructureSign (O a (f z)) * _
    rw [complexStructureSign_transition hA M hL hN (hQ hz) (hmaps z hz) ha hb]; ring

theorem complexStructureSign_eq_mul_frameChangeDerivative [Fact OrthogonalComplexStructureFacts] (M : CompatibleMetric B) (hL : M.frameGeometry.IsLocalIsometry Ω W ψ e O) {W' : Set RealFourSpace} {ι : RealFourSpace → X}
    {e' : Frame} {O' : Fin 𝒜.numCharts → RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)} (hL' : M.frameGeometry.IsLocalIsometry Ω W' ι e' O') {x : RealFourSpace}
    (hx : x ∈ W) (hΩ : ψ x ∈ Ω) {φ : RealFourSpace → RealFourSpace} (hφx : φ x ∈ W') (hsm : IsSmoothNear φ x)
    (hev : ι ∘ φ =ᶠ[𝓝 x] ψ) {a : Fin 𝒜.numCharts} (ha : ψ x ∈ (𝒜.chart a).source) :
    complexStructureSign (O a x) = complexStructureSign (O' a (φ x)) * complexStructureSign (frameChangeDerivative e e' φ x) := by
  have hc := frameChange_eq_comp_frameChangeDerivative hL hL' hL'.frame_isSmoothOn.isOpen (fun y hy => hL'.frame_isSmoothOn.isInvertible y hy) hx hφx hsm hev ha
  have hpx : ι (φ x) = ψ x := hev.self_of_nhds
  have hlj := isOrientedOrthogonalNormalizingIf_of_isLocalIsometry hL' hφx (by rw [hpx]; exact ha) (by rw [hpx]; exact hΩ)
  have hli := isOrientedOrthogonalNormalizingIf_of_isLocalIsometry hL hx ha hΩ
  have hinv := (Fact.out : OrthogonalComplexStructureFacts).isOrientedOrthogonalNormalizingIf_inverse hlj
  have hlc : IsOrientedOrthogonalNormalizingIf (frameChangeDerivative e e' φ x) True := by
    have : frameChangeDerivative e e' φ x = (O' a (φ x)).inverse ∘L O a x := by rw [hc, inverse_comp_comp_of_isInvertible hinv.1]
    rw [this]; exact (Fact.out : OrthogonalComplexStructureFacts).isOrientedOrthogonalNormalizingIf_comp hinv.2 hli
  rw [hc, (Fact.out : OrthogonalComplexStructureFacts).complexStructureSign_comp hlj hlc]
end

end ComplexStructureSignTransport
end MonopoleEquations
