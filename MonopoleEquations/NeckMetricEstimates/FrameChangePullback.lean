import MonopoleEquations.NeckMetricEstimates.ChartAndCurvatureHypotheses
import MonopoleEquations.PhaseTransitionEnergy.PhaseTransitionCutoffData
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
import MonopoleEquations.ConnectionsAndCurvature.LocalIsometryConnectionNaturality
import MonopoleEquations.ConnectionsAndCurvature.FiniteAtlasSmoothGluing
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology ENNReal
open MeasureTheory Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace FrameChangePullback

theorem comp_left_cancel_of_isInvertible {L A C : RealFourSpace →L[ℝ] RealFourSpace} (hL : L.IsInvertible) (h : L ∘L A = L ∘L C) : A = C := by
  obtain ⟨L', rfl⟩ := hL
  ext1 v
  have h1 := congrArg (fun T : RealFourSpace →L[ℝ] RealFourSpace => T v) h
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at h1
  exact L'.injective h1

theorem inverse_comp_comp_of_isInvertible {A C : RealFourSpace →L[ℝ] RealFourSpace} (h : A.IsInvertible) : A.inverse ∘L (A ∘L C) = C := by
  obtain ⟨E, rfl⟩ := h
  ext1 v; simp [ContinuousLinearMap.inverse_equiv]

theorem apply_inverse_apply_of_isInvertible {A : RealFourSpace →L[ℝ] RealFourSpace} (h : A.IsInvertible) (v : RealFourSpace) : A (A.inverse v) = v := by
  obtain ⟨E, rfl⟩ := h
  simp [ContinuousLinearMap.inverse_equiv]

theorem continuous_complexStructureSign : Continuous complexStructureSign := by
  unfold complexStructureSign complexStructure
  have h1 : Continuous fun O : RealFourSpace →L[ℝ] RealFourSpace => O (leftRightMulCLM (imaginaryUnits 0) 1 (EuclideanSpace.single 0 1)) :=
    continuous_id.clm_apply continuous_const
  have h2 : Continuous fun O : RealFourSpace →L[ℝ] RealFourSpace => leftRightMulCLM (imaginaryUnits 0) 1 (O (EuclideanSpace.single 0 1)) :=
    (leftRightMulCLM (imaginaryUnits 0) 1).continuous.comp (continuous_id.clm_apply continuous_const)
  exact h1.inner h2

theorem complexStructureSign_eq_one_or_neg_one [Fact OrthogonalComplexStructureFacts] {O : RealFourSpace →L[ℝ] RealFourSpace} (h : IsOrientedOrthogonalNormalizingIf O True) : complexStructureSign O = 1 ∨ complexStructureSign O = -1 :=
  ((Fact.out : OrthogonalComplexStructureFacts).commute_or_anticommute_complexStructure h).imp (·.1) (·.1)

theorem norm_eq_one_of_star_mul_self_eq_one {q : ℍ} (h : star q * q = 1) : ‖q‖ = 1 := by
  rw [Quaternion.star_mul_self] at h
  have h2 : Quaternion.normSq q = 1 := by
    have := congrArg (fun z : ℍ => z.re) h; simpa using this
  rw [Quaternion.normSq_eq_norm_mul_self] at h2
  exact (mul_self_eq_one_iff.mp h2).resolve_right (by linarith [norm_nonneg q])

theorem isOrientedOrthogonal_and_sign_leftRightMulCLM_star [Fact OrthogonalComplexStructureFacts] {r s : ℕ} {k : SpinGaugeMonoid r s} (hk : k ∈ unitary (SpinGaugeMonoid r s)) (hN : NormalizesImagI k.1) :
    IsOrientedOrthogonalNormalizingIf (leftRightMulCLM (star k.1) (star k.2.1)) True ∧ complexStructureSign (leftRightMulCLM (star k.1) (star k.2.1)) = conjImagISign k.1 := by
  have hu := Unitary.star_mul_self_of_mem hk
  have h1 : star k.1 * k.1 = 1 := by
    have := congrArg (fun q : SpinGaugeMonoid r s => q.1) hu; simpa using this
  have h2 : star k.2.1 * k.2.1 = 1 := by
    have := congrArg (fun q : SpinGaugeMonoid r s => q.2.1) hu; simpa using this
  have n1 : ‖star k.1‖ = 1 := by rw [norm_star]; exact norm_eq_one_of_star_mul_self_eq_one h1
  have n2 : ‖star k.2.1‖ = 1 := by rw [norm_star]; exact norm_eq_one_of_star_mul_self_eq_one h2
  obtain ⟨hlin, hJ, hst, hsg⟩ := (Fact.out : OrthogonalComplexStructureFacts).isOrientedOrthogonalNormalizingIf_quaternionAction (star k.1) (star k.2.1) n1 n2
  have hN' : NormalizesImagI (star k.1) := hst.mpr (by rw [star_star]; exact hN)
  obtain ⟨e1, e2⟩ := hsg hN'
  rw [star_star] at e2
  exact ⟨⟨hlin.1, hlin.2.1, fun _ => hJ.mpr hN'⟩, e1.trans e2.symm⟩

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {G : OrthonormalFrameMetric 𝒜} {Ω : Set X}
  {W : Set RealFourSpace} {ψ : RealFourSpace → X} {e : Frame} {O : Fin 𝒜.numCharts → RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)}

theorem chart_mem_chartTargetOver {p : X} (hp : p ∈ Ω) {a : Fin 𝒜.numCharts} (ha : p ∈ (𝒜.chart a).source) :
    𝒜.chart a p ∈ 𝒜.chartTargetOver Ω a := by
  refine ⟨(𝒜.chart a).map_source ha, ?_⟩
  show (𝒜.chart a).symm (𝒜.chart a p) ∈ Ω
  rw [(𝒜.chart a).left_inv ha]; exact hp

theorem isOpen_inter_preimage (hL : G.IsLocalIsometry Ω W ψ e O) (hW : IsOpen W) {S : Set X} (hS : IsOpen S) :
    IsOpen (W ∩ ψ ⁻¹' S) := hL.continuousOn.isOpen_inter_preimage hW hS

theorem isOrientedOrthogonalNormalizingIf_of_isLocalIsometry (hL : G.IsLocalIsometry Ω W ψ e O) {b : Fin 𝒜.numCharts} {y : RealFourSpace} (hy : y ∈ W)
    (hb : ψ y ∈ (𝒜.chart b).source) (hΩ : ψ y ∈ Ω) : IsOrientedOrthogonalNormalizingIf (O b y) True :=
  ⟨(hL.isLocalIsometry_chart b).norm_frameChange_apply y ⟨hy, hb⟩, hL.det_pos b y ⟨hy, hb⟩, fun _ => hL.normalizesComplexStructure b y ⟨hy, hb, hΩ⟩⟩

theorem frameChange_eq_transitionRotation_comp (hA : 𝒜.IsAdmissible) (hL : G.IsLocalIsometry Ω W ψ e O) (hW : IsOpen W) {a b : Fin 𝒜.numCharts} {y : RealFourSpace}
    (hy : y ∈ W) (ha : ψ y ∈ (𝒜.chart a).source) (hb : ψ y ∈ (𝒜.chart b).source) :
    O b y = G.transitionRotation a b (𝒜.chart a (ψ y)) ∘L O a y := by
  have hSa := isOpen_inter_preimage hL hW (𝒜.chart a).open_source
  have hya : y ∈ W ∩ ψ ⁻¹' (𝒜.chart a).source := ⟨hy, ha⟩
  have hyb : y ∈ W ∩ ψ ⁻¹' (𝒜.chart b).source := ⟨hy, hb⟩
  have hz : 𝒜.chart a (ψ y) ∈ 𝒜.overlap a b := by
    refine ⟨(𝒜.chart a).map_source ha, ?_⟩
    show (𝒜.chart a).symm (𝒜.chart a (ψ y)) ∈ (𝒜.chart b).source
    rw [(𝒜.chart a).left_inv ha]; exact hb
  have hev : (𝒜.chart b ∘ ψ) =ᶠ[𝓝 y] 𝒜.transition a b ∘ (𝒜.chart a ∘ ψ) := by
    filter_upwards [hSa.mem_nhds hya] with y' hy'
    simp only [Function.comp_apply, FiniteAtlas.transition, (𝒜.chart a).left_inv hy'.2]
  have hd1 : DifferentiableAt ℝ (𝒜.transition a b) ((𝒜.chart a ∘ ψ) y) :=
    ((hA.contDiffOn_transition a b).contDiffAt ((hA.isOpen_overlap a b).mem_nhds hz)).differentiableAt (by simp)
  have hd2 : DifferentiableAt ℝ (𝒜.chart a ∘ ψ) y :=
    ((hL.isLocalIsometry_chart a).contDiffOn.contDiffAt (hSa.mem_nhds hya)).differentiableAt (by simp)
  have hfd : fderiv ℝ (𝒜.chart b ∘ ψ) y = fderiv ℝ (𝒜.transition a b) (𝒜.chart a (ψ y)) ∘L fderiv ℝ (𝒜.chart a ∘ ψ) y := by
    rw [hev.fderiv_eq]; exact fderiv_comp y hd1 hd2
  have hψz : 𝒜.transition a b (𝒜.chart a (ψ y)) = 𝒜.chart b (ψ y) := by
    simp only [FiniteAtlas.transition, Function.comp_apply, (𝒜.chart a).left_inv ha]
  have hinv : (G.frame b (𝒜.chart b (ψ y))).IsInvertible := (G.frame_isSmoothOn b).isInvertible _ ((𝒜.chart b).map_source hb)
  apply comp_left_cancel_of_isInvertible hinv
  ext1 v
  have e1 := DFunLike.congr_fun ((hL.isLocalIsometry_chart b).fderiv_comp_frame_eq y hyb) v
  have e2 := DFunLike.congr_fun ((hL.isLocalIsometry_chart a).fderiv_comp_frame_eq y hya) v
  have e3 := DFunLike.congr_fun ((G.frame_isLocalIsometry a b).fderiv_comp_frame_eq _ hz) (O a y v)
  simp only [ContinuousLinearMap.comp_apply, Function.comp_apply] at e1 e2 e3 ⊢
  rw [hψz] at e3
  rw [← e1, hfd, ContinuousLinearMap.comp_apply, e2, e3]

theorem frameChange_eq_comp_frameChangeDerivative {Wj : Set RealFourSpace} {ψj : RealFourSpace → X} {ej : Frame} {Oj : Fin 𝒜.numCharts → RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)}
    (hL : G.IsLocalIsometry Ω W ψ e O) (hLj : G.IsLocalIsometry Ω Wj ψj ej Oj) (hWj : IsOpen Wj)
    (hinvj : ∀ y ∈ Wj, (ej y).IsInvertible) {x : RealFourSpace} (hx : x ∈ W) {φ : RealFourSpace → RealFourSpace} (hφx : φ x ∈ Wj)
    (hsm : IsSmoothNear φ x) (hev : ψj ∘ φ =ᶠ[𝓝 x] ψ) {b : Fin 𝒜.numCharts} (hb : ψ x ∈ (𝒜.chart b).source) :
    O b x = Oj b (φ x) ∘L frameChangeDerivative e ej φ x := by
  have hpx : ψj (φ x) = ψ x := hev.self_of_nhds
  have hSj := isOpen_inter_preimage hLj hWj (𝒜.chart b).open_source
  have hxb : x ∈ W ∩ ψ ⁻¹' (𝒜.chart b).source := ⟨hx, hb⟩
  have hyb : φ x ∈ Wj ∩ ψj ⁻¹' (𝒜.chart b).source := by
    refine ⟨hφx, ?_⟩; show ψj (φ x) ∈ (𝒜.chart b).source; rw [hpx]; exact hb
  have hev2 : 𝒜.chart b ∘ ψ =ᶠ[𝓝 x] (𝒜.chart b ∘ ψj) ∘ φ := by
    filter_upwards [hev] with y hy
    simp only [Function.comp_apply] at hy ⊢; rw [hy]
  have hdφ : DifferentiableAt ℝ φ x := hsm.self_of_nhds.differentiableAt (by simp)
  have hdj : DifferentiableAt ℝ (𝒜.chart b ∘ ψj) (φ x) :=
    ((hLj.isLocalIsometry_chart b).contDiffOn.contDiffAt (hSj.mem_nhds hyb)).differentiableAt (by simp)
  have hfd : fderiv ℝ (𝒜.chart b ∘ ψ) x = fderiv ℝ (𝒜.chart b ∘ ψj) (φ x) ∘L fderiv ℝ φ x := by
    rw [hev2.fderiv_eq]; exact fderiv_comp x hdj hdφ
  have hinv : (G.frame b (𝒜.chart b (ψ x))).IsInvertible := (G.frame_isSmoothOn b).isInvertible _ ((𝒜.chart b).map_source hb)
  apply comp_left_cancel_of_isInvertible hinv
  ext1 v
  have e1 := DFunLike.congr_fun ((hL.isLocalIsometry_chart b).fderiv_comp_frame_eq x hxb) v
  have e2 := DFunLike.congr_fun ((hLj.isLocalIsometry_chart b).fderiv_comp_frame_eq (φ x) hyb) (ej.coframe (φ x) (fderiv ℝ φ x (e x v)))
  simp only [ContinuousLinearMap.comp_apply, Function.comp_apply] at e1 e2 ⊢
  rw [hpx] at e2
  rw [← e1, hfd, ContinuousLinearMap.comp_apply, frameChangeDerivative, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ← e2, Frame.coframe, apply_inverse_apply_of_isInvertible (hinvj _ hφx)]
end

end FrameChangePullback
end MonopoleEquations
