import MonopoleEquations.NeckSplicingLimits.RescaledFrameFlatConvergence
open scoped ContDiff Topology Quaternion
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BlowUpFlatLimit

theorem shrinkingAffineChart_and_tendsto_of_isBlowUpSequenceAt [Fact ConnectionContinuousDependence] [Fact TendstoSmoothLocallyClosureProperties] [Fact TendstoSmoothLocallyProperties] [Fact BlowUpFrameTendstoFlat] [Fact LeftRightMulIsDoubleCover]
    [Fact RescalingNaturality] {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (P : QuaternionicRepresentation r s V) (τ : GaugeFactor r s → ℝ) (hP : P.IsQuaternionicUnitary)
    (ι : Type) (l : Ultrafilter ι) (U : Set RealFourSpace) (e : ι → Frame) (e' : Frame)
    (A : ι → GaugePotential r s) (z : ι → RealFourSpace) (lam : ι → ℝ) (pq : ℍ × ℍ) (x₀ : RealFourSpace) (he' : e'.IsSmoothOn U)
    (hx₀ : x₀ ∈ U) (he : TendstoSmoothLocally (l : Filter ι) U e e')
    (hA : ∀ᶠ n in (l : Filter ι), ContDiffOn ℝ ∞ (A n) U) (hs : IsBlowUpSequenceAt (l : Filter ι) z lam pq x₀) :
    ShrinkingAffineChart (l : Filter ι) z lam (fun n => frameLeftRightMulConj (e n) (z n) pq) x₀ (frameLeftRightMulConj e' x₀ pq) ∧
    |(frameLeftRightMulConj e' x₀ pq).det| * e'.volumeDensity x₀ = 1 ∧
    TendstoSmoothLocally (l : Filter ι) univ (fun n => rescaledFrame (e n) (z n) (lam n) pq) Frame.flat ∧
    (∀ ρ > 0, ∀ R : ℝ, ∀ᶠ n in (l : Filter ι), (e n (z n)).IsInvertible ∧
      MapsTo (rescalingMap (e n) (z n) (lam n) pq) (ball 0 R) (ball x₀ ρ)) ∧
    ∀ g K A', TendstoRescaledPotentialAwayFrom (l : Filter ι) e A z lam pq g K A' ↔
      TendstoGaugedAffinePullback (l : Filter ι) (fun n => coordinatePotential (e n) (A n)) z lam (fun n => frameLeftRightMulConj (e n) (z n) pq) g Kᶜ A' := by
  obtain ⟨hinvO, -, hdetO⟩ := leftRightMulCLM_star_isInvertible_isometry_det pq.1 pq.2 hs.norm_rotation_eq_one.1 hs.norm_rotation_eq_one.2
  have hB := tendstoSmoothLocally_rescaledFrame_flat_and_mapsTo he' hx₀ he hs
  have hR : ∀ W : Set RealFourSpace, IsOpen W →
      TendstoSmoothLocally (l : Filter ι) W (fun n => rescaledFrame (e n) (z n) (lam n) pq) Frame.flat := fun W hW =>
    (((Fact.out : TendstoSmoothLocallyProperties) ι RealFourSpace (RealFourSpace →L[ℝ] RealFourSpace) univ _ Frame.flat).1 l hB.1).2.2.2.2 W
      (subset_univ _) hW
  refine ⟨⟨hs.scale_pos, hs.tendsto_scale_zero, hs.tendsto_center, ?_, (he'.isInvertible x₀ hx₀).comp hinvO⟩, ?_, hB.1, hB.2,
    fun g K A' => ⟨fun hV => ?_, fun hF => ?_⟩⟩
  · have h1 : Tendsto (fun n => e n (z n)) l (𝓝 (e' x₀)) :=
      ((Fact.out : TendstoSmoothLocallyClosureProperties) ι RealFourSpace (RealFourSpace →L[ℝ] RealFourSpace) (RealFourSpace →L[ℝ] RealFourSpace) (RealFourSpace →L[ℝ] RealFourSpace) l U).2.2.2.2.2.2.2.2.2
        e e' z x₀ he hx₀ hs.tendsto_center
    exact (((ContinuousLinearMap.compL ℝ RealFourSpace RealFourSpace RealFourSpace).flip
      (leftRightMulCLM (star pq.1) (star pq.2))).continuous.tendsto _).comp h1
  · have hd := det_mul_det_coframe_eq_one e' x₀ (he'.isInvertible x₀ hx₀)
    have hne : (e' x₀).det ≠ 0 := left_ne_zero_of_mul_eq_one hd
    show |((e' x₀) ∘L leftRightMulCLM (star pq.1) (star pq.2)).det| * |(e' x₀).det|⁻¹ = 1
    rw [show ((e' x₀) ∘L leftRightMulCLM (star pq.1) (star pq.2)).det =
      (e' x₀).det * (leftRightMulCLM (star pq.1) (star pq.2)).det from LinearMap.det_comp _ _, hdetO, mul_one]
    exact mul_inv_cancel₀ (abs_ne_zero.2 hne)
  · have hW : IsOpen Kᶜ := hV.tendstoSmoothLocally_gaugeTransform.isOpen
    have hc := ((Fact.out : ConnectionContinuousDependence) r s V P τ hP ι l Kᶜ _ Frame.flat _ A' (flat_isSmoothOn _ hW)
      (hR _ hW) hV.tendstoSmoothLocally_gaugeTransform).2.2.2.2.1
    refine ⟨hV.eventuallyUnitaryLocally_gauge, ((Fact.out : TendstoSmoothLocallyClosureProperties) ι RealFourSpace (CotangentTensor (InfinitesimalGaugeAlgebra r s)) (CotangentTensor (InfinitesimalGaugeAlgebra r s)) (CotangentTensor (InfinitesimalGaugeAlgebra r s))
      l Kᶜ).1 _ _ _ _ hc (fun x _ => (coordinatePotential_flat A' x).symm) ?_⟩
    intro y hy
    obtain ⟨ρ, hρ, hev⟩ := eventually_coordinatePotential_rescaledPotential_eq P τ hP he' hx₀ he hA hs hV.eventuallyUnitaryLocally_gauge y hy
    exact ⟨ρ, hρ, hev.mono fun n hn y' hy' => (hn y' hy').2.symm⟩
  · have hW : IsOpen Kᶜ := hF.2.isOpen
    have hb := (((Fact.out : TendstoSmoothLocallyClosureProperties) ι RealFourSpace (RealFourSpace →L[ℝ] RealFourSpace) (CotangentTensor (InfinitesimalGaugeAlgebra r s)) (CotangentTensor (InfinitesimalGaugeAlgebra r s))
      l Kᶜ).2.2.2.1 _ _ _ _ (hR _ hW) hF.2).2 (cotangentTensorMapLeftCLM (InfinitesimalGaugeAlgebra r s))
    refine ⟨hF.1, ((Fact.out : TendstoSmoothLocallyClosureProperties) ι RealFourSpace (CotangentTensor (InfinitesimalGaugeAlgebra r s)) (CotangentTensor (InfinitesimalGaugeAlgebra r s)) (CotangentTensor (InfinitesimalGaugeAlgebra r s))
      l Kᶜ).1 _ _ _ _ hb (fun x _ => ?_) ?_⟩
    · show A' x = pullbackTensorMap (ContinuousLinearMap.id ℝ RealFourSpace) (ContinuousLinearMap.id ℝ _) (A' x)
      rw [cotangentTensorMap_id]
    intro y hy
    obtain ⟨ρ, hρ, hev⟩ := eventually_coordinatePotential_rescaledPotential_eq P τ hP he' hx₀ he hA hs hF.1 y hy
    refine ⟨ρ, hρ, hev.mono fun n hn y' hy' => ?_⟩
    simp only [cotangentTensorMapLeftCLM_apply]
    rw [← (hn y' hy').2]
    exact (cotangentTensorMap_cotangentTensorMap_inverse _ (hn y' hy').1 _).symm

end BlowUpFlatLimit

open BlowUpFlatLimit in
theorem coordinatePotentialComparison_holds [Fact FieldStrengthPullbackNaturality] [Fact GaugeConnectionIdentities] [Fact TwoFormDecomposition] [Fact ConnectionContinuousDependence] [Fact TendstoSmoothLocallyClosureProperties]
    [Fact TendstoSmoothLocallyProperties] [Fact BlowUpFrameTendstoFlat] [Fact LeftRightMulIsDoubleCover] [Fact RescalingNaturality] : CoordinatePotentialComparison :=
  ⟨fun r s K => exists_coordinatePotential_bounds r s K, fun r s V _ _ _ P τ hP ι l U e e' A z lam pq x₀ he' hx₀ he hA hs =>
    shrinkingAffineChart_and_tendsto_of_isBlowUpSequenceAt P τ hP ι l U e e' A z lam pq x₀ he' hx₀ he hA hs⟩

instance instFactCoordinatePotentialComparison
    [Fact FieldStrengthPullbackNaturality] [Fact GaugeConnectionIdentities] [Fact TwoFormDecomposition] [Fact ConnectionContinuousDependence] [Fact TendstoSmoothLocallyClosureProperties]
    [Fact TendstoSmoothLocallyProperties] [Fact BlowUpFrameTendstoFlat] [Fact LeftRightMulIsDoubleCover] [Fact RescalingNaturality] : Fact CoordinatePotentialComparison := ⟨coordinatePotentialComparison_holds⟩

end MonopoleEquations
