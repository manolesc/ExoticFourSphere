import MonopoleEquations.NeckMetricEstimates.ChartAndCurvatureHypotheses
import MonopoleEquations.ConnectionsAndCurvature.ChartMeasure
import MonopoleEquations.ConnectionsAndCurvature.DisjointPieceVolume
import MonopoleEquations.ConnectionsAndCurvature.LocalIsometryConnectionNaturality
import MonopoleEquations.ConnectionsAndCurvature.LocalIsometryPullbackMetric
open scoped ContDiff Manifold Topology ENNReal NNReal
open MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace ChartVolumeDecomposition

open Classical in
def inverseStabilityRadius (A : RealFourSpace →L[ℝ] RealFourSpace) : ℝ≥0 :=
  if h : A.IsInvertible then ‖((h.choose.symm : RealFourSpace ≃L[ℝ] RealFourSpace) : RealFourSpace →L[ℝ] RealFourSpace)‖₊⁻¹ / 2 else 1

theorem nnnorm_symm_ne_zero (L : RealFourSpace ≃L[ℝ] RealFourSpace) : ‖(L.symm : RealFourSpace →L[ℝ] RealFourSpace)‖₊ ≠ 0 := by
  intro h
  rw [nnnorm_eq_zero] at h
  have := congrArg (fun g : RealFourSpace →L[ℝ] RealFourSpace => g (L (EuclideanSpace.single 0 1))) h
  simp at this

theorem inverseStabilityRadius_ne_zero (A : RealFourSpace →L[ℝ] RealFourSpace) : inverseStabilityRadius A ≠ 0 := by
  unfold inverseStabilityRadius; split_ifs with h
  · exact div_ne_zero (inv_ne_zero (nnnorm_symm_ne_zero _)) two_ne_zero
  · exact one_ne_zero

theorem injOn_of_approximatesLinearOn {f : RealFourSpace → RealFourSpace} {A : RealFourSpace →L[ℝ] RealFourSpace} {s : Set RealFourSpace} (hA : A.IsInvertible)
    (h : ApproximatesLinearOn f A s (inverseStabilityRadius A)) : InjOn f s := by
  have hL := hA.choose_spec
  set L := hA.choose
  have h2 : ApproximatesLinearOn f (L : RealFourSpace →L[ℝ] RealFourSpace) s (inverseStabilityRadius A) := by rw [hL]; exact h
  refine h2.injOn (Or.inr ?_)
  have hr : inverseStabilityRadius A = ‖(L.symm : RealFourSpace →L[ℝ] RealFourSpace)‖₊⁻¹ / 2 := by unfold inverseStabilityRadius; rw [dif_pos hA]
  rw [hr]
  exact NNReal.half_lt_self (inv_ne_zero (nnnorm_symm_ne_zero L))

theorem isInvertible_of_det_ne_zero {L : RealFourSpace →L[ℝ] RealFourSpace} (h : L.det ≠ 0) : L.IsInvertible :=
  ⟨(LinearMap.equivOfDetNeZero (L : RealFourSpace →ₗ[ℝ] RealFourSpace) h).toContinuousLinearEquiv, by ext; rfl⟩

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]

theorem measurableSet_inter_preimage [MeasurableSpace X] [BorelSpace X] {W : Set RealFourSpace} {ψ : RealFourSpace → X} (hW : IsOpen W)
    (hψ : ContinuousOn ψ W) {S : Set X} (hS : MeasurableSet S) : MeasurableSet (W ∩ ψ ⁻¹' S) := by
  have hc : Continuous (fun x : W => ψ x) := hψ.domRestrict
  have hm : MeasurableSet ((fun x : W => ψ x) ⁻¹' S) := hc.measurable hS
  have := MeasurableSet.subtype_image hW.measurableSet hm
  convert this using 1
  ext x
  constructor
  · rintro ⟨hx, hxS⟩; exact ⟨⟨x, hx⟩, hxS, rfl⟩
  · rintro ⟨⟨y, hy⟩, hyS, rfl⟩; exact ⟨hy, hyS⟩

section
variable {𝒜 : FiniteAtlas X} {G : OrthonormalFrameMetric 𝒜} {Ω : Set X} {W : Set RealFourSpace} {ψ : RealFourSpace → X} {e : Frame}
  {O : Fin 𝒜.numCharts → RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)}

theorem hasFDerivAt_chart_comp (hL : G.IsLocalIsometry Ω W ψ e O) (b : Fin 𝒜.numCharts) {x : RealFourSpace} (hx : x ∈ W ∩ ψ ⁻¹' (𝒜.chart b).source) :
    HasFDerivAt (𝒜.chart b ∘ ψ) (fderiv ℝ (𝒜.chart b ∘ ψ) x) x :=
  ((hL.isLocalIsometry_chart b).source_smoothOn.differentiableAt (hL.isLocalIsometry_chart b).contDiffOn hx).hasFDerivAt

theorem fderiv_chart_comp_isInvertible (hL : G.IsLocalIsometry Ω W ψ e O) (b : Fin 𝒜.numCharts) {x : RealFourSpace} (hx : x ∈ W ∩ ψ ⁻¹' (𝒜.chart b).source) :
    (fderiv ℝ (𝒜.chart b ∘ ψ) x).IsInvertible := by
  have hI := hL.isLocalIsometry_chart b
  refine isInvertible_of_det_ne_zero fun h0 => ?_
  have hd := LocalIsometryFrameChange.det_fderiv_mul_det_eq hI hx
  rw [h0, zero_mul] at hd
  have h1 := hI.target_smoothOn.det_ne_zero (hI.mapsTo hx)
  have h2 : (O b x).det ≠ 0 := by
    intro h; have := LocalIsometryFrameChange.abs_det_eq_one_of_norm_map (hI.norm_frameChange_apply x hx); rw [h] at this; simp at this
  exact mul_ne_zero h1 h2 hd.symm

theorem volumeDensity_eq_abs_det_mul (hL : G.IsLocalIsometry Ω W ψ e O) (b : Fin 𝒜.numCharts) {x : RealFourSpace} (hx : x ∈ W ∩ ψ ⁻¹' (𝒜.chart b).source) :
    e.volumeDensity x = |(fderiv ℝ (𝒜.chart b ∘ ψ) x).det| * (G.frame b).volumeDensity ((𝒜.chart b ∘ ψ) x) :=
  LocalIsometryFrameChange.volumeDensity_eq_abs_det_mul (hL.isLocalIsometry_chart b) hx

end
end ChartVolumeDecomposition
end MonopoleEquations
