import MonopoleEquations.NeckSplicingLimits.AffinePullbackNeckGauges
import MonopoleEquations.BubblingCompactness.RemovableSingularityAndBubbling
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace AffinePullback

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
theorem norm_fderiv_quaternionNegInv_apply {w : RealFourSpace} (hw : w ≠ 0) (u : RealFourSpace) :
    ‖fderiv ℝ quaternionNegInv w u‖ = ‖w‖⁻¹ ^ 2 * ‖u‖ := by
  rw [(hasFDerivAt_quaternionNegInv hw).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mulLeftRight_apply, toQuaternionCLM_apply,
    ofQuaternionCLM_apply, norm_ofQuaternion, norm_mul, norm_inv, norm_toQuaternion]
  ring
theorem norm_fderiv_quaternionNegInv_le {w : RealFourSpace} (hw : w ≠ 0) : ‖fderiv ℝ quaternionNegInv w‖ ≤ ‖w‖⁻¹ ^ 2 :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => (norm_fderiv_quaternionNegInv_apply hw u).le

section
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem cotangentTensorMap_id_apply (D : RealFourSpace →L[ℝ] RealFourSpace) (a : CotangentTensor W) (m : Fin 4) :
    pullbackTensorMap D (ContinuousLinearMap.id ℝ W) a m = ∑ j, D (EuclideanSpace.single m 1) j • a j := by
  simp [pullbackTensorMap, piLpProj, piLpCLM]

theorem apply_eq_sum_smul_single {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (f : RealFourSpace →L[ℝ] X) (u : RealFourSpace) :
    f u = ∑ m, u m • f (EuclideanSpace.single m 1) := by
  have hu : u = ∑ m, u m • EuclideanSpace.single m (1 : ℝ) := by
    refine PiLp.ext fun i => ?_
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hu]
  simp [map_sum, map_smul]

theorem sum_smul_cotangentTensorMap_apply (D : RealFourSpace →L[ℝ] RealFourSpace) (a : CotangentTensor W) (u : RealFourSpace) :
    ∑ m, u m • pullbackTensorMap D (ContinuousLinearMap.id ℝ W) a m = ∑ j, (D u) j • a j := by
  have h : ∀ j, (D u) j = ∑ m, u m * D (EuclideanSpace.single m 1) j := by
    intro j
    rw [apply_eq_sum_smul_single D u]
    simp [Finset.sum_apply]
  simp only [cotangentTensorMap_id_apply, Finset.smul_sum, h, Finset.sum_smul, smul_smul]
  exact Finset.sum_comm

theorem cotangentTensorMap_id_cotangentTensorMap (D D' : RealFourSpace →L[ℝ] RealFourSpace) (a : CotangentTensor W) :
    pullbackTensorMap D (ContinuousLinearMap.id ℝ W) (pullbackTensorMap D' (ContinuousLinearMap.id ℝ W) a) =
      pullbackTensorMap (D' ∘L D) (ContinuousLinearMap.id ℝ W) a := by
  refine PiLp.ext fun m => ?_
  rw [cotangentTensorMap_id_apply, sum_smul_cotangentTensorMap_apply, cotangentTensorMap_id_apply]
  rfl

theorem cotangentTensorMap_smul_id (c : ℝ) (a : CotangentTensor W) :
    pullbackTensorMap (c • ContinuousLinearMap.id ℝ RealFourSpace) (ContinuousLinearMap.id ℝ W) a = c • a := by
  refine PiLp.ext fun m => ?_
  rw [cotangentTensorMap_id_apply]
  simp [ite_smul]

theorem norm_cotangentTensorMap_le (D : RealFourSpace →L[ℝ] RealFourSpace) (a : CotangentTensor W) :
    ‖pullbackTensorMap D (ContinuousLinearMap.id ℝ W) a‖ ≤ 2 * (‖D‖ * ‖a‖) := by
  have h1 : ∀ m, ‖pullbackTensorMap D (ContinuousLinearMap.id ℝ W) a m‖ ≤ ‖D‖ * ‖a‖ := by
    intro m
    rw [cotangentTensorMap_id_apply]
    set d := D (EuclideanSpace.single m 1) with hd
    have hn : ‖d‖ ≤ ‖D‖ := by
      have := D.le_opNorm (EuclideanSpace.single m 1)
      simpa using this
    calc _ ≤ ∑ j, ‖d j • a j‖ := norm_sum_le _ _
      _ = ∑ j, ‖d j‖ * ‖a j‖ := by simp only [norm_smul]
      _ ≤ √(∑ j, ‖d j‖ ^ 2) * √(∑ j, ‖a j‖ ^ 2) := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ = ‖d‖ * ‖a‖ := by rw [EuclideanSpace.norm_eq d, PiLp.norm_eq_of_L2 a]
      _ ≤ ‖D‖ * ‖a‖ := by gcongr
  rw [PiLp.norm_eq_of_L2]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  calc _ ≤ ∑ m : Fin 4, (‖D‖ * ‖a‖) ^ 2 := by
        refine Finset.sum_le_sum fun m _ => ?_
        gcongr
        exact h1 m
    _ = _ := by simp; ring
end

variable {r s : ℕ}

theorem affineRescale_sub (z : RealFourSpace) (lam : ℝ) (L : RealFourSpace →L[ℝ] RealFourSpace) (x y : RealFourSpace) :
    affineRescale z lam L y - affineRescale z lam L x = (lam • L) (y - x) := by
  simp [affineRescale, map_sub]

theorem affineRescale_add_smul_sub (z : RealFourSpace) (lam : ℝ) (L : RealFourSpace →L[ℝ] RealFourSpace) (x y : RealFourSpace) (σ : ℝ) :
    affineRescale z lam L (x + σ • (y - x)) =
      affineRescale z lam L x + σ • (affineRescale z lam L y - affineRescale z lam L x) := by
  rw [affineRescale_sub]
  simp only [affineRescale, map_add, map_smul, _root_.smul_apply, smul_add, add_assoc]
  rw [smul_comm lam σ]

theorem contDiff_affineRescale (z : RealFourSpace) (lam : ℝ) (L : RealFourSpace →L[ℝ] RealFourSpace) : ContDiff ℝ ∞ (affineRescale z lam L) :=
  contDiff_const.add (L.contDiff.const_smul lam)

theorem hasFDerivAt_affineRescale (z : RealFourSpace) (lam : ℝ) (L : RealFourSpace →L[ℝ] RealFourSpace) (y : RealFourSpace) :
    HasFDerivAt (affineRescale z lam L) (lam • L) y :=
  (lam • L).hasFDerivAt.const_add z

theorem isSegmentParallelTransport_affinePullback (A : GaugePotential r s) (z : RealFourSpace) (lam : ℝ) (L : RealFourSpace →L[ℝ] RealFourSpace) (x y : RealFourSpace) :
    IsSegmentParallelTransport (affinePullback A z lam L) x y = IsSegmentParallelTransport A (affineRescale z lam L x) (affineRescale z lam L y) := by
  funext T
  unfold IsSegmentParallelTransport
  apply propext
  apply and_congr_right
  intro _
  apply forall₂_congr
  intro σ _
  have key : ∑ m, (y - x) m • affinePullback A z lam L (x + σ • (y - x)) m =
      ∑ m, (affineRescale z lam L y - affineRescale z lam L x) m •
        A (affineRescale z lam L x + σ • (affineRescale z lam L y - affineRescale z lam L x)) m := by
    have := sum_smul_cotangentTensorMap_apply (lam • L) (A (affineRescale z lam L (x + σ • (y - x)))) (y - x)
    rw [affineRescale_sub, ← affineRescale_sub, ← affineRescale_add_smul_sub]
    rw [affineRescale_sub]
    exact this
  rw [key]

theorem gaugeTransform_congr_of_eq (e : Frame) (g : RealFourSpace → GaugeAmbientAlgebra r s) {A A' : GaugePotential r s} {y : RealFourSpace} (h : A y = A' y) :
    gaugeTransform e g A y = gaugeTransform e g A' y := by
  simp only [gaugeTransform, h]

theorem affinePullback_gaugeTransform (A : GaugePotential r s) (z : RealFourSpace) (lam : ℝ) (L : RealFourSpace →L[ℝ] RealFourSpace) (g : RealFourSpace → GaugeAmbientAlgebra r s) (y : RealFourSpace)
    (hg : DifferentiableAt ℝ g (affineRescale z lam L y)) :
    affinePullback (gaugeTransform Frame.flat g A) z lam L y =
      gaugeTransform Frame.flat (g ∘ affineRescale z lam L) (affinePullback A z lam L) y := by
  set x := affineRescale z lam L y with hx
  have hd : fderiv ℝ (g ∘ affineRescale z lam L) y = (fderiv ℝ g x).comp (lam • L) :=
    (hg.hasFDerivAt.comp y (hasFDerivAt_affineRescale z lam L y)).fderiv
  refine PiLp.ext fun i => ?_
  set w := (lam • L) (EuclideanSpace.single i 1) with hw
  have h1 : affinePullback (gaugeTransform Frame.flat g A) z lam L y i =
      ∑ j, w j • (InfinitesimalGaugeAlgebra.adjointAction (g x) (A x j) -
        InfinitesimalGaugeAlgebra.ofGaugeAlgebra (fderiv ℝ g x (EuclideanSpace.single j 1) * star (g x))) := by
    show pullbackTensorMap (lam • L) _ (gaugeTransform Frame.flat g A x) i = _
    rw [cotangentTensorMap_id_apply]
    rfl
  have h2 : gaugeTransform Frame.flat (g ∘ affineRescale z lam L) (affinePullback A z lam L) y i =
      InfinitesimalGaugeAlgebra.adjointAction (g x) (∑ j, w j • A x j) - InfinitesimalGaugeAlgebra.ofGaugeAlgebra (fderiv ℝ g x w * star (g x)) := by
    have h3 : affinePullback A z lam L y i = ∑ j, w j • A x j := by
      show pullbackTensorMap (lam • L) _ (A x) i = _
      rw [cotangentTensorMap_id_apply]
    show InfinitesimalGaugeAlgebra.adjointAction (g x) (affinePullback A z lam L y i) -
      InfinitesimalGaugeAlgebra.ofGaugeAlgebra (fderiv ℝ (g ∘ affineRescale z lam L) y (EuclideanSpace.single i 1) * star (g x)) = _
    rw [h3, hd]
    rfl
  rw [h1, h2, apply_eq_sum_smul_single (fderiv ℝ g x) w, Finset.sum_mul]
  simp only [smul_sub, Finset.sum_sub_distrib, map_sum, map_smul, smul_mul_assoc]

theorem exists_norm_gaugeTransform_potential_le_div_sq (hG : CurvatureGaugeCovariant) (hI : NegInvPullbackIsConformal) (v : TwoChartConnection r s) (hv : v.IsSmoothAntiSelfDual) :
    ∃ C : ℝ, ∀ y, 1 ≤ ‖y‖ →
      ‖gaugeTransform Frame.flat (fun x => star (v.clutchingMap x)) v.potential y‖ ≤ C / ‖y‖ ^ 2 := by
  set B := pullbackPotential v.potentialAtInfinity quaternionNegInv (fderiv ℝ quaternionNegInv) with hBdef
  have hU : IsOpen ({0}ᶜ : Set RealFourSpace) := isOpen_compl_singleton
  have hB : ContDiffOn ℝ ∞ B {0}ᶜ := by
    have h := (hI r s v.potentialAtInfinity univ isOpen_univ hv.contDiff_potentialAtInfinity.contDiffOn).2.1
    have e : quaternionNegInv ⁻¹' univ \ {0} = ({0}ᶜ : Set RealFourSpace) := by ext; simp
    rwa [e] at h
  have hg : IsSmoothUnitaryOn v.clutchingMap {0}ᶜ := ⟨hv.isClutchingMap.1, fun x hx => hv.isClutchingMap.2 x hx⟩
  have hF : Frame.flat.IsSmoothOn ({0}ᶜ : Set RealFourSpace) :=
    ⟨hU, contDiffOn_const, fun _ _ => ContinuousLinearMap.isInvertible_equiv (f := ContinuousLinearEquiv.refl ℝ RealFourSpace)⟩
  have hE := (hG r s Frame.flat {0}ᶜ B v.clutchingMap hF hB hg).2.2.2.2.1
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : RealFourSpace) 1).exists_bound_of_continuousOn
    hv.contDiff_potentialAtInfinity.continuous.continuousOn
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 (by simp))
  refine ⟨2 * M, fun y hy => ?_⟩
  have hyp : 0 < ‖y‖ := by linarith
  have hy0 : y ≠ 0 := norm_pos_iff.1 hyp
  rw [gaugeTransform_congr_of_eq _ _ (hv.potential_eq_gaugeTransform_pullback_of_ne_zero y hy0), hE (show y ∈ ({0}ᶜ : Set RealFourSpace) from hy0)]
  have hq : quaternionNegInv y ∈ closedBall (0 : RealFourSpace) 1 := by
    rw [mem_closedBall, dist_zero_right, norm_quaternionNegInv]
    exact inv_le_one_of_one_le₀ hy
  calc ‖B y‖ ≤ 2 * (‖fderiv ℝ quaternionNegInv y‖ * ‖v.potentialAtInfinity (quaternionNegInv y)‖) := norm_cotangentTensorMap_le _ _
    _ ≤ 2 * (‖y‖⁻¹ ^ 2 * M) := by
        gcongr
        · exact norm_fderiv_quaternionNegInv_le hy0
        · exact hM _ hq
    _ = 2 * M / ‖y‖ ^ 2 := by field_simp

end AffinePullback
open AffinePullback

theorem affinePullbackPropertiesHold [Fact CurvatureGaugeCovariant] [Fact NegInvPullbackIsConformal] : AffinePullbackPropertiesHold := by
  intro r s A z lam L
  refine ⟨fun x y _ => ?_, fun y => ?_, fun hL y => ?_, fun g y hg => affinePullback_gaugeTransform A z lam L g y hg,
    fun U hA => ?_, ?_, ?_, fun v hv => exists_norm_gaugeTransform_potential_le_div_sq Fact.out Fact.out v hv⟩
  · unfold segmentParallelTransport
    rw [isSegmentParallelTransport_affinePullback]
  · have h := norm_cotangentTensorMap_le (lam • L) (A (affineRescale z lam L y))
    have h' : ‖lam • L‖ = |lam| * ‖L‖ := by rw [norm_smul, Real.norm_eq_abs]
    rw [h'] at h
    have h0 : 0 ≤ |lam| * ‖L‖ * ‖A (affineRescale z lam L y)‖ := by positivity
    show ‖pullbackTensorMap (lam • L) _ (A (affineRescale z lam L y))‖ ≤ _
    linarith
  · set a := A (affineRescale z lam L y)
    have hc := cotangentTensorMap_id_cotangentTensorMap L.inverse (lam • L) a
    have hid : (lam • L) ∘L L.inverse = lam • ContinuousLinearMap.id ℝ RealFourSpace := by
      ext1 u
      simp [hL.self_apply_inverse]
    rw [hid, cotangentTensorMap_smul_id] at hc
    have hn := norm_cotangentTensorMap_le L.inverse (pullbackTensorMap (lam • L) (ContinuousLinearMap.id ℝ _) a)
    rw [hc, norm_smul, Real.norm_eq_abs] at hn
    have h0 : 0 ≤ ‖L.inverse‖ * ‖affinePullback A z lam L y‖ := by positivity
    show |lam| * ‖a‖ ≤ 4 * ‖L.inverse‖ * ‖pullbackTensorMap (lam • L) (ContinuousLinearMap.id ℝ _) a‖
    have h1 : ‖L.inverse‖ * ‖pullbackTensorMap (lam • L) (ContinuousLinearMap.id ℝ _) a‖ =
      ‖L.inverse‖ * ‖affinePullback A z lam L y‖ := rfl
    nlinarith
  · exact (pullbackTensorMap (lam • L) (ContinuousLinearMap.id ℝ _)).contDiff.comp_contDiffOn
      (hA.comp (contDiff_affineRescale z lam L).contDiffOn fun _ hy => hy)
  · funext y
    have h1 : affineRescale 0 1 (ContinuousLinearMap.id ℝ RealFourSpace) y = y := by simp [affineRescale]
    show pullbackTensorMap ((1 : ℝ) • ContinuousLinearMap.id ℝ RealFourSpace) _ (A (affineRescale 0 1 _ y)) = _
    rw [cotangentTensorMap_smul_id, one_smul, h1]
  · funext y
    simp [affineRescale]

instance instFactPullbackCalculus [Fact CurvatureGaugeCovariant] [Fact NegInvPullbackIsConformal] : Fact AffinePullbackPropertiesHold :=
  ⟨affinePullbackPropertiesHold⟩

end MonopoleEquations
