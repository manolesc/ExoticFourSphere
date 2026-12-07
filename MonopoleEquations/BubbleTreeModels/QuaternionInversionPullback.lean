import MonopoleEquations.BubbleTreeModels.BubbleTreeIsomorphism
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace QuaternionInversionPullback

theorem toQuaternion_add (x y : RealFourSpace) : toQuaternion (x + y) = toQuaternion x + toQuaternion y := by ext <;> simp [toQuaternion]
theorem toQuaternion_smul (c : ℝ) (x : RealFourSpace) : toQuaternion (c • x) = c • toQuaternion x := by ext <;> simp [toQuaternion]
def toQuaternionCLM : RealFourSpace →L[ℝ] ℍ := LinearMap.toContinuousLinearMap ⟨⟨toQuaternion, toQuaternion_add⟩, toQuaternion_smul⟩
@[simp] theorem toQuaternionCLM_apply (y : RealFourSpace) : toQuaternionCLM y = toQuaternion y := rfl
theorem ofQuaternion_add (p q : ℍ) : ofQuaternion (p + q) = ofQuaternion p + ofQuaternion q := by
  ext i; fin_cases i <;> simp [ofQuaternion, quaternionCoords]
theorem ofQuaternion_smul (c : ℝ) (p : ℍ) : ofQuaternion (c • p) = c • ofQuaternion p := by
  ext i; fin_cases i <;> simp [ofQuaternion, quaternionCoords]
def ofQuaternionCLM : ℍ →L[ℝ] RealFourSpace := LinearMap.toContinuousLinearMap ⟨⟨ofQuaternion, ofQuaternion_add⟩, ofQuaternion_smul⟩
@[simp] theorem ofQuaternionCLM_apply (p : ℍ) : ofQuaternionCLM p = ofQuaternion p := rfl
@[simp] theorem toQuaternion_ofQuaternion (p : ℍ) : toQuaternion (ofQuaternion p) = p := by ext <;> simp [toQuaternion, ofQuaternion, quaternionCoords]
@[simp] theorem ofQuaternion_toQuaternion (y : RealFourSpace) : ofQuaternion (toQuaternion y) = y := by ext i; fin_cases i <;> simp [toQuaternion, ofQuaternion, quaternionCoords]
theorem norm_toQuaternion (y : RealFourSpace) : ‖toQuaternion y‖ = ‖y‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), sq, ← Quaternion.normSq_eq_norm_mul_self,
    EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Quaternion.normSq_def']
  simp [toQuaternion, Fin.sum_univ_four]
theorem norm_ofQuaternion (p : ℍ) : ‖ofQuaternion p‖ = ‖p‖ := by rw [← norm_toQuaternion, toQuaternion_ofQuaternion]
theorem norm_quaternionNegInv (y : RealFourSpace) : ‖quaternionNegInv y‖ = ‖y‖⁻¹ := by simp [quaternionNegInv, norm_ofQuaternion, norm_toQuaternion]
theorem quaternionNegInv_eq_comp : quaternionNegInv = ofQuaternionCLM ∘ (fun q : ℍ => -q⁻¹) ∘ toQuaternionCLM := rfl
theorem toQuaternion_ne_zero {w : RealFourSpace} (hw : w ≠ 0) : toQuaternion w ≠ 0 := by
  intro h; apply hw; rw [← norm_eq_zero, ← norm_toQuaternion, h, norm_zero]
theorem hasFDerivAt_quaternionNegInv {w : RealFourSpace} (hw : w ≠ 0) :
    HasFDerivAt quaternionNegInv (ofQuaternionCLM ∘L ContinuousLinearMap.mulLeftRight ℝ ℍ (toQuaternion w)⁻¹ (toQuaternion w)⁻¹ ∘L toQuaternionCLM) w := by
  have h1 := (hasFDerivAt_inv' (𝕜 := ℝ) (toQuaternion_ne_zero hw)).neg
  rw [neg_neg] at h1
  rw [quaternionNegInv_eq_comp]
  exact ofQuaternionCLM.hasFDerivAt.comp w (h1.comp w toQuaternionCLM.hasFDerivAt)
theorem contDiffOn_quaternionNegInv : ContDiffOn ℝ ∞ quaternionNegInv {0}ᶜ := by
  intro w hw
  refine ContDiffAt.contDiffWithinAt ?_
  have h0 := contDiffAt_ringInverse ℝ (n := ∞) (Units.mk0 (toQuaternion w) (toQuaternion_ne_zero hw))
  simp only [Ring.inverse_eq_inv', Units.val_mk0] at h0
  have h : ContDiffAt ℝ ∞ (fun q : ℍ => -q⁻¹) (toQuaternionCLM w) := h0.neg
  rw [quaternionNegInv_eq_comp]
  exact ofQuaternionCLM.contDiff.contDiffAt.comp w (h.comp w toQuaternionCLM.contDiff.contDiffAt)
theorem norm_fderiv_quaternionNegInv_apply {w : RealFourSpace} (hw : w ≠ 0) (u : RealFourSpace) :
    ‖fderiv ℝ quaternionNegInv w u‖ = ‖w‖⁻¹ ^ 2 * ‖u‖ := by
  rw [(hasFDerivAt_quaternionNegInv hw).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mulLeftRight_apply, toQuaternionCLM_apply,
    ofQuaternionCLM_apply, norm_ofQuaternion, norm_mul, norm_inv, norm_toQuaternion]
  ring

abbrev ZeroDimRealSpace := EuclideanSpace ℝ (Fin 0)
def zeroRepresentation (r s : ℕ) : QuaternionicRepresentation r s ZeroDimRealSpace := ⟨0, fun _ => 0⟩
theorem standardRepresentation_valid (r s : ℕ) : (zeroRepresentation r s).IsQuaternionicUnitary := by
  constructor
  · ext x i; exact Fin.elim0 i
  · intro a b; ext x i; exact Fin.elim0 i
  · intro a v w; simp [zeroRepresentation]
  · exact contDiff_const
  · ext x i; exact Fin.elim0 i
  · intro g h; ext x i; exact Fin.elim0 i
  · intro g v w; simp [zeroRepresentation]
  · intro g a; ext x i; exact Fin.elim0 i

variable {r s : ℕ}

theorem parallelTransport_congr_of_eqOn_segment (A A' : GaugePotential r s) (x y : RealFourSpace)
    (h : ∀ σ ∈ Icc (0 : ℝ) 1, A (x + σ • (y - x)) = A' (x + σ • (y - x))) : segmentParallelTransport A x y = segmentParallelTransport A' x y := by
  have : IsSegmentParallelTransport A x y = IsSegmentParallelTransport A' x y := by
    funext T; unfold IsSegmentParallelTransport; apply propext; apply and_congr_right; intro _
    apply forall₂_congr; intro σ hσ; rw [h σ hσ]
  unfold segmentParallelTransport; rw [this]

theorem cotangentTensorMap_apply {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] (D : RealFourSpace →L[ℝ] RealFourSpace) (κ : W →L[ℝ] W') (a : CotangentTensor W) (m : Fin 4) :
    pullbackTensorMap D κ a m = ∑ j, D (EuclideanSpace.single m 1) j • κ (a j) := by
  simp [pullbackTensorMap, piLpProj, piLpCLM]

theorem norm_sum_smul_cotangentTensorMap_le (D : RealFourSpace →L[ℝ] RealFourSpace) (a : CotangentTensor (InfinitesimalGaugeAlgebra r s)) (u : RealFourSpace) (c : ℝ)
    (hD : ∀ m : Fin 4, ‖D (EuclideanSpace.single m 1)‖ ≤ c) :
    ‖∑ m, u m • pullbackTensorMap D (ContinuousLinearMap.id ℝ _) a m‖ ≤ 16 * (‖u‖ * (c * ‖a‖)) := by
  have hc : 0 ≤ c := le_trans (norm_nonneg _) (hD 0)
  have h1 : ∀ m, ‖pullbackTensorMap D (ContinuousLinearMap.id ℝ _) a m‖ ≤ 4 * (c * ‖a‖) := by
    intro m
    rw [cotangentTensorMap_apply]
    calc _ ≤ ∑ j, ‖D (EuclideanSpace.single m 1) j • (ContinuousLinearMap.id ℝ _) (a j)‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin 4, c * ‖a‖ := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_smul, ContinuousLinearMap.id_apply]
        exact mul_le_mul (le_trans (PiLp.norm_apply_le _ _) (hD m)) (PiLp.norm_apply_le _ _)
          (norm_nonneg _) hc
      _ = 4 * (c * ‖a‖) := by simp
  calc _ ≤ ∑ m, ‖u m • pullbackTensorMap D (ContinuousLinearMap.id ℝ _) a m‖ := norm_sum_le _ _
    _ ≤ ∑ m : Fin 4, ‖u‖ * (4 * (c * ‖a‖)) := by
        refine Finset.sum_le_sum fun m _ => ?_
        rw [norm_smul]
        exact mul_le_mul (PiLp.norm_apply_le _ _) (h1 m) (norm_nonneg _) (norm_nonneg _)
    _ = 16 * (‖u‖ * (c * ‖a‖)) := by simp; ring

theorem continuousOn_pullback_quaternionNegInv (A1 : GaugePotential r s) (h1 : Continuous A1) :
    ContinuousOn (pullbackPotential A1 quaternionNegInv (fderiv ℝ quaternionNegInv)) {0}ᶜ := by
  have hD : ContinuousOn (fderiv ℝ quaternionNegInv) {0}ᶜ :=
    contDiffOn_quaternionNegInv.continuousOn_fderiv_of_isOpen isOpen_compl_singleton (by simp)
  have ha : ContinuousOn (fun w => A1 (quaternionNegInv w)) {0}ᶜ := h1.comp_continuousOn contDiffOn_quaternionNegInv.continuousOn
  have : pullbackPotential A1 quaternionNegInv (fderiv ℝ quaternionNegInv) = fun w => WithLp.toLp 2 (fun m : Fin 4 =>
      ∑ j, fderiv ℝ quaternionNegInv w (EuclideanSpace.single m 1) j • A1 (quaternionNegInv w) j) := by
    funext w; ext m; simp [pullbackPotential, cotangentTensorMap_apply]
  rw [this]
  refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun m => ?_)
  refine continuousOn_finsetSum _ fun j _ => ?_
  refine ContinuousOn.smul (f := fun w : RealFourSpace => fderiv ℝ quaternionNegInv w (EuclideanSpace.single m 1) j)
    (g := fun w : RealFourSpace => A1 (quaternionNegInv w) j) ?_ ?_
  · exact (EuclideanSpace.proj j : RealFourSpace →L[ℝ] ℝ).continuous.comp_continuousOn
      (hD.clm_apply continuousOn_const)
  · exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => InfinitesimalGaugeAlgebra r s) j).continuous.comp_continuousOn ha

theorem sub_le_norm_add_smul_sub_of_norm_eq_one (Y Y₀ θ : RealFourSpace) (hθ : ‖θ‖ = 1) (R σ : ℝ) (hR : 0 ≤ R) (hσ : σ ∈ Icc (0 : ℝ) 1) :
    R - (‖Y₀‖ + ‖Y - Y₀‖) ≤ ‖(Y₀ + R • θ) + σ • ((Y + R • θ) - (Y₀ + R • θ))‖ := by
  have e : (Y₀ + R • θ) + σ • ((Y + R • θ) - (Y₀ + R • θ)) = R • θ + (Y₀ + σ • (Y - Y₀)) := by
    rw [show (Y + R • θ) - (Y₀ + R • θ) = Y - Y₀ by abel]; abel
  rw [e]
  have h1 : ‖R • θ‖ = R := by rw [norm_smul, hθ, Real.norm_of_nonneg hR, mul_one]
  have h2 : ‖Y₀ + σ • (Y - Y₀)‖ ≤ ‖Y₀‖ + ‖Y - Y₀‖ := by
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul, Real.norm_of_nonneg hσ.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hσ.2
  have h3 := norm_sub_le (R • θ + (Y₀ + σ • (Y - Y₀))) (Y₀ + σ • (Y - Y₀))
  rw [add_sub_cancel_right, h1] at h3
  linarith

end QuaternionInversionPullback

open QuaternionInversionPullback in
theorem quaternionInversion_moves_infinity [Fact TwoChartConnectionProperties] [Fact SegmentTransportProperties] [Fact SegmentParallelTransportProperties] : TransportFromInfinityBasePointChange := by
  intro r s v hv Y Y₀ θ hθ
  set A' : GaugePotential r s := pullbackPotential v.potentialAtInfinity quaternionNegInv (fderiv ℝ quaternionNegInv) with hA'
  have hVB := (Fact.out : TwoChartConnectionProperties) r s ZeroDimRealSpace (zeroRepresentation r s) (fun _ => 0) (standardRepresentation_valid r s) v hv
  have ha := (hVB.2.2.2.2.2.2.1 Y θ hθ).2
  have hb := (hVB.2.2.2.2.2.2.1 Y₀ θ hθ).2
  have htransport := (Fact.out : SegmentTransportProperties) r s univ v.potential isOpen_univ convex_univ hv.contDiff_potential.contDiffOn
  have hC := ((Fact.out : SegmentParallelTransportProperties) r s).1
  have hcA' : ContinuousOn A' {0}ᶜ := continuousOn_pullback_quaternionNegInv v.potentialAtInfinity hv.contDiff_potentialAtInfinity.continuous
  have hcA : Continuous v.potential := hv.contDiff_potential.continuous
  have hunit : IsSmoothUnitaryOn v.clutchingMap ({0}ᶜ : Set RealFourSpace) := ⟨hv.isClutchingMap.1, fun x hx => hv.isClutchingMap.2 x hx⟩
  set K := ‖Y₀‖ + ‖Y - Y₀‖ with hK
  have hK0 : 0 ≤ K := by positivity
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : RealFourSpace) 1).exists_bound_of_continuousOn
    hv.contDiff_potentialAtInfinity.continuous.continuousOn
  have hfar : ∀ R : ℝ, K + 1 ≤ R → ∀ σ ∈ Icc (0 : ℝ) 1,
      R - K ≤ ‖(Y₀ + R • θ) + σ • ((Y + R • θ) - (Y₀ + R • θ))‖ ∧
      (Y₀ + R • θ) + σ • ((Y + R • θ) - (Y₀ + R • θ)) ≠ 0 := by
    intro R hR σ hσ
    have h := sub_le_norm_add_smul_sub_of_norm_eq_one Y Y₀ θ hθ R σ (by linarith) hσ
    refine ⟨h, fun h0 => ?_⟩
    rw [h0, norm_zero] at h; linarith
  have hseg : ∀ R : ℝ, K + 1 ≤ R → segment ℝ (Y₀ + R • θ) (Y + R • θ) ⊆ {0}ᶜ := by
    intro R hR w hw
    rw [segment_eq_image'] at hw
    obtain ⟨σ, hσ, rfl⟩ := hw
    exact (hfar R hR σ hσ).2
  have hm : Tendsto (fun R : ℝ => segmentParallelTransport A' (Y₀ + R • θ) (Y + R • θ)) atTop (𝓝 1) := by
    set c : ℝ → ℝ := fun R => 16 * (‖Y - Y₀‖ * ((R - K)⁻¹ ^ 2 * M)) with hc
    have hbd : ∀ R : ℝ, K + 1 ≤ R → ‖segmentParallelTransport A' (Y₀ + R • θ) (Y + R • θ) - 1‖ ≤ 2 * c R := by
      intro R hR
      have hxx : segmentParallelTransport v.potential (Y₀ + R • θ) (Y₀ + R • θ) = 1 := (htransport.1 (Y₀ + R • θ) trivial (Y₀ + R • θ) trivial).2.2.1
      rw [← hxx]
      refine (hC A' v.potential (Y₀ + R • θ) (Y + R • θ) (Y₀ + R • θ) (Y₀ + R • θ) (c R)
        (hcA'.mono (hseg R hR)) hcA.continuousOn ?_).1
      intro σ hσ
      simp only [sub_self, PiLp.zero_apply, zero_smul, Finset.sum_const_zero, sub_zero]
      obtain ⟨hw1, hw0⟩ := hfar R hR σ hσ
      set w := (Y₀ + R • θ) + σ • ((Y + R • θ) - (Y₀ + R • θ)) with hw
      have hxy : (Y + R • θ) - (Y₀ + R • θ) = Y - Y₀ := by abel
      have hRK : 0 < R - K := by linarith
      have hwpos : 0 < ‖w‖ := by linarith
      have hinv : ‖w‖⁻¹ ≤ (R - K)⁻¹ := inv_anti₀ hRK hw1
      have hq : quaternionNegInv w ∈ closedBall (0 : RealFourSpace) 1 := by
        rw [mem_closedBall, dist_zero_right, norm_quaternionNegInv]
        exact inv_le_one_of_one_le₀ (by linarith)
      have h := norm_sum_smul_cotangentTensorMap_le (fderiv ℝ quaternionNegInv w) (v.potentialAtInfinity (quaternionNegInv w)) ((Y + R • θ) - (Y₀ + R • θ)) (‖w‖⁻¹ ^ 2)
        (fun m => by rw [norm_fderiv_quaternionNegInv_apply hw0, EuclideanSpace.norm_single, norm_one, mul_one])
      refine h.trans ?_
      rw [hxy]
      have hA1 := hM _ hq
      show 16 * (‖Y - Y₀‖ * (‖w‖⁻¹ ^ 2 * ‖v.potentialAtInfinity (quaternionNegInv w)‖)) ≤ 16 * (‖Y - Y₀‖ * ((R - K)⁻¹ ^ 2 * M))
      gcongr
    have hc0 : Tendsto c atTop (𝓝 0) := by
      have h1 : Tendsto (fun R : ℝ => R - K) atTop atTop :=
        tendsto_atTop_atTop.2 fun b => ⟨b + K, fun a ha => by linarith⟩
      have h2 := (tendsto_inv_atTop_zero.comp h1).pow 2
      have h3 := ((h2.mul_const M).const_mul ‖Y - Y₀‖).const_mul 16
      simpa [hc, Function.comp_def] using h3
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (by simpa using hc0.const_mul 2)
    filter_upwards [eventually_ge_atTop (K + 1)] with R hR using hbd R hR
  have heq : ∀ᶠ R : ℝ in atTop, (segmentParallelTransport v.potential (Y + R • θ) Y * v.clutchingMap (Y + R • θ)) * segmentParallelTransport A' (Y₀ + R • θ) (Y + R • θ) *
      star (segmentParallelTransport v.potential (Y₀ + R • θ) Y₀ * v.clutchingMap (Y₀ + R • θ)) =
      segmentParallelTransport v.potential (Y + R • θ) Y * segmentParallelTransport v.potential (Y₀ + R • θ) (Y + R • θ) * segmentParallelTransport v.potential Y₀ (Y₀ + R • θ) := by
    filter_upwards [eventually_ge_atTop (K + 1)] with R hR
    have h1 : segmentParallelTransport v.potential (Y₀ + R • θ) (Y + R • θ) = segmentParallelTransport (gaugeTransform Frame.flat v.clutchingMap A') (Y₀ + R • θ) (Y + R • θ) :=
      parallelTransport_congr_of_eqOn_segment _ _ _ _ fun σ hσ => hv.potential_eq_gaugeTransform_pullback_of_ne_zero _ (hfar R hR σ hσ).2
    have h2 := (htransport.2.2.2 A' (Y₀ + R • θ) (Y + R • θ) hcA.continuousOn (hcA'.mono (hseg R hR))).2
      {0}ᶜ v.clutchingMap isOpen_compl_singleton (hseg R hR) hunit
    have h3 : segmentParallelTransport v.potential Y₀ (Y₀ + R • θ) = star (segmentParallelTransport v.potential (Y₀ + R • θ) Y₀) :=
      (htransport.1 (Y₀ + R • θ) trivial Y₀ trivial).2.1
    rw [h1, h2, h3, star_mul]
    simp only [mul_assoc]
  have hlim := (ha.mul hm).mul hb.star
  rw [mul_one] at hlim
  exact hlim.congr' heq

instance instFactTransportFromInfinityBasePointChange [Fact TwoChartConnectionProperties] [Fact SegmentTransportProperties] [Fact SegmentParallelTransportProperties] :
    Fact TransportFromInfinityBasePointChange := ⟨quaternionInversion_moves_infinity⟩

end MonopoleEquations
