import MonopoleEquations.BubblingCompactness.EquatorialBandGeometry
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace AnnulusGaugeGluing

variable {r s : ℕ}

def cutoffInterpolation (gp gm : RealFourSpace → GaugeAmbientAlgebra r s) (y : RealFourSpace) : GaugeAmbientAlgebra r s := firstCoordCutoff y • (gp y * star (gm y) - 1) + 1

theorem equatorialBand_subset_inter : equatorialBand ⊆ upperHalfAnnulus ∩ lowerHalfAnnulus := equatorialBand_subset_compactEquatorialBand.trans compactEquatorialBand_subset_inter

theorem isSmoothUnitaryOn_mono {U V : Set RealFourSpace} {g : RealFourSpace → GaugeAmbientAlgebra r s} (h : IsSmoothUnitaryOn g U) (hVU : V ⊆ U) : IsSmoothUnitaryOn g V :=
  ⟨h.contDiffOn.mono hVU, fun x hx => h.mem_unitary x (hVU hx)⟩

theorem upperHalfAnnulus_subset_annulus : upperHalfAnnulus ⊆ annulus 0 (1 / 2) 2 := inter_subset_left
theorem lowerHalfAnnulus_subset_annulus : lowerHalfAnnulus ⊆ annulus 0 (1 / 2) 2 := inter_subset_left
theorem mem_closedBall_of_mem_equatorialBand {x : RealFourSpace} (hx : x ∈ equatorialBand) : x ∈ closedBall (0 : RealFourSpace) 2 := by
  have := (mem_annulus_zero_iff.1 hx.1).2
  rw [mem_closedBall_zero_iff]; linarith

theorem norm_gaugeTransform_cutoffInterpolation_le [Fact CurvatureGaugeCovariant] [Fact FactorwiseNormalizeIsSmoothRetraction] (A : GaugePotential r s) (gp gm : RealFourSpace → GaugeAmbientAlgebra r s)
    (B η Cn Cφ : ℝ) (hA : ContDiffOn ℝ ∞ A (annulus 0 (1 / 2) 2)) (hp : IsSmoothUnitaryOn gp upperHalfAnnulus)
    (hm : IsSmoothUnitaryOn gm lowerHalfAnnulus) (hB : 0 ≤ B) (hη2 : η < 1 / 2)
    (hbp : ∀ x ∈ upperHalfAnnulus, ‖gaugeTransform Frame.flat gp A x‖ ≤ B)
    (hbm : ∀ x ∈ lowerHalfAnnulus, ‖gaugeTransform Frame.flat gm A x‖ ≤ B)
    (hcl : ∀ x ∈ equatorialBand, ‖gp x * star (gm x) - 1‖ ≤ η)
    (hCn : ∀ a ∈ GaugeAmbientAlgebra.unitaryThickening r s (1 / 2), ‖iteratedFDeriv ℝ 1 GaugeAmbientAlgebra.factorwiseNormalize a‖ ≤ Cn)
    (hCφ : ∀ x ∈ closedBall (0 : RealFourSpace) 2, ∀ i, ‖fderiv ℝ firstCoordCutoff x (EuclideanSpace.single i 1)‖ ≤ Cφ) :
    IsSmoothUnitaryOn (fun y => GaugeAmbientAlgebra.factorwiseNormalize (cutoffInterpolation gp gm y)) equatorialBand ∧ ∀ x ∈ equatorialBand,
      ‖gaugeTransform Frame.flat (fun y => GaugeAmbientAlgebra.factorwiseNormalize (cutoffInterpolation gp gm y) * gm y) A x‖ ≤
        2 * B + 2 * ‖(InfinitesimalGaugeAlgebra.ofGaugeAlgebra : GaugeAmbientAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s)‖ * Cn *
          (2 * ‖(InfinitesimalGaugeAlgebra.toGaugeAlgebra : InfinitesimalGaugeAlgebra r s →L[ℝ] GaugeAmbientAlgebra r s)‖ * B + Cφ * η) := by
  have hN := (Fact.out : FactorwiseNormalizeIsSmoothRetraction) r s
  have hUO : IsOpen (upperHalfAnnulus ∩ lowerHalfAnnulus) := isOpen_upperHalfAnnulus.inter isOpen_lowerHalfAnnulus
  have hAO : ContDiffOn ℝ ∞ A (upperHalfAnnulus ∩ lowerHalfAnnulus) := hA.mono (inter_subset_left.trans upperHalfAnnulus_subset_annulus)
  obtain ⟨hH, hdH⟩ := isSmoothUnitaryOn_mul_star_and_norm_fderiv_le hUO A hAO gp gm (isSmoothUnitaryOn_mono hp inter_subset_left)
    (isSmoothUnitaryOn_mono hm inter_subset_right) B (fun x hx => hbp x hx.1) (fun x hx => hbm x hx.2)
  have hw_nb : ∀ x ∈ equatorialBand, cutoffInterpolation gp gm x ∈ GaugeAmbientAlgebra.unitaryThickening r s (1 / 2) := by
    intro x hx
    refine ⟨1, one_mem _, ?_⟩
    simp only [cutoffInterpolation, add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg (firstCoordCutoff_nonneg x)]
    calc firstCoordCutoff x * ‖gp x * star (gm x) - 1‖ ≤ 1 * η :=
          mul_le_mul (firstCoordCutoff_le_one x) (hcl x hx) (norm_nonneg _) zero_le_one
      _ < 1 / 2 := by linarith
  have hnb : GaugeAmbientAlgebra.unitaryThickening r s (1 / 2) ⊆ GaugeAmbientAlgebra.unitaryThickening r s 1 := fun a ⟨u, hu, h⟩ => ⟨u, hu, by linarith⟩
  have hw_sm : ContDiffOn ℝ ∞ (cutoffInterpolation gp gm) equatorialBand := by
    have : ContDiffOn ℝ ∞ (fun y => gp y * star (gm y)) equatorialBand := hH.contDiffOn.mono equatorialBand_subset_inter
    exact ((contDiff_firstCoordCutoff.contDiffOn).smul (this.sub contDiffOn_const)).add contDiffOn_const
  have hu : IsSmoothUnitaryOn (fun y => GaugeAmbientAlgebra.factorwiseNormalize (cutoffInterpolation gp gm y)) equatorialBand :=
    ⟨hN.2.2.2.1.comp hw_sm fun x hx => hnb (hw_nb x hx),
      fun x hx => hN.2.2.2.2.1 _ (hnb (hw_nb x hx))⟩
  refine ⟨hu, fun x hx => ?_⟩
  have hSo := isOpen_equatorialBand
  have hxO : x ∈ upperHalfAnnulus ∩ lowerHalfAnnulus := equatorialBand_subset_inter hx
  have hAS : ContDiffOn ℝ ∞ A equatorialBand := hA.mono ((equatorialBand_subset_inter.trans inter_subset_left).trans upperHalfAnnulus_subset_annulus)
  have hmS : IsSmoothUnitaryOn gm equatorialBand := isSmoothUnitaryOn_mono hm (equatorialBand_subset_inter.trans inter_subset_right)
  have GCm := (Fact.out : CurvatureGaugeCovariant) r s Frame.flat equatorialBand A gm (flat_isSmoothOn hSo) hAS hmS
  have GCu := (Fact.out : CurvatureGaugeCovariant) r s Frame.flat equatorialBand A _ (flat_isSmoothOn hSo) hAS hu
  have e := GCm.2.2.2.1 _ hu hx
  rw [← e]
  set Lt := ‖(InfinitesimalGaugeAlgebra.toGaugeAlgebra : InfinitesimalGaugeAlgebra r s →L[ℝ] GaugeAmbientAlgebra r s)‖
  set Lo := ‖(InfinitesimalGaugeAlgebra.ofGaugeAlgebra : GaugeAmbientAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s)‖
  have hwx : HasFDerivAt (cutoffInterpolation gp gm) (fderiv ℝ (cutoffInterpolation gp gm) x) x :=
    ((hw_sm.contDiffAt (hSo.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hnx : HasFDerivAt GaugeAmbientAlgebra.factorwiseNormalize (fderiv ℝ GaugeAmbientAlgebra.factorwiseNormalize (cutoffInterpolation gp gm x)) (cutoffInterpolation gp gm x) :=
    ((hN.2.2.2.1.contDiffAt ((hN.2.2.1 1).mem_nhds (hnb (hw_nb x hx)))).differentiableAt
      (by simp)).hasFDerivAt
  have ed : fderiv ℝ (fun y => GaugeAmbientAlgebra.factorwiseNormalize (cutoffInterpolation gp gm y)) x =
      (fderiv ℝ GaugeAmbientAlgebra.factorwiseNormalize (cutoffInterpolation gp gm x)).comp (fderiv ℝ (cutoffInterpolation gp gm) x) := (hnx.comp x hwx).fderiv
  have hphi : HasFDerivAt firstCoordCutoff (fderiv ℝ firstCoordCutoff x) x :=
    ((contDiff_firstCoordCutoff.differentiable (by simp)) x).hasFDerivAt
  have hHx : HasFDerivAt (fun y => gp y * star (gm y)) (fderiv ℝ (fun y => gp y * star (gm y)) x) x :=
    ((hH.contDiffOn.contDiffAt (hUO.mem_nhds hxO)).differentiableAt (by simp)).hasFDerivAt
  have ew := (show HasFDerivAt (cutoffInterpolation gp gm) _ x from (hphi.smul (hHx.sub_const 1)).add_const 1).fderiv
  have hdw : ∀ i, ‖fderiv ℝ (cutoffInterpolation gp gm) x (EuclideanSpace.single i 1)‖ ≤ 2 * Lt * B + Cφ * η := by
    intro i
    rw [ew]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (firstCoordCutoff_nonneg x)]
      calc _ ≤ 1 * (2 * Lt * B) := mul_le_mul (firstCoordCutoff_le_one x) (hdH x hxO i) (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    · rw [norm_smul]
      exact mul_le_mul (hCφ x (mem_closedBall_of_mem_equatorialBand hx) i) (hcl x hx) (norm_nonneg _)
        ((norm_nonneg _).trans (hCφ x (mem_closedBall_of_mem_equatorialBand hx) i))
  have hdu : ∀ i, ‖Frame.flat.directionalDeriv i (fun y => GaugeAmbientAlgebra.factorwiseNormalize (cutoffInterpolation gp gm y)) x‖ ≤ Cn * (2 * Lt * B + Cφ * η) := by
    intro i
    rw [flat_directionalDeriv, ed, ContinuousLinearMap.comp_apply]
    refine ((fderiv ℝ GaugeAmbientAlgebra.factorwiseNormalize (cutoffInterpolation gp gm x)).le_opNorm _).trans (mul_le_mul ?_ (hdw i) (norm_nonneg _)
      ((norm_nonneg _).trans (hCn _ (hw_nb x hx))))
    rw [← norm_iteratedFDeriv_one]
    exact hCn _ (hw_nb x hx)
  have hsu : star (GaugeAmbientAlgebra.factorwiseNormalize (cutoffInterpolation gp gm x)) ∈ unitary (GaugeAmbientAlgebra r s) := Unitary.star_mem (hu.mem_unitary x hx)
  rw [show 2 * B + 2 * Lo * Cn * (2 * Lt * B + Cφ * η) = 2 * (B + Lo * (Cn * (2 * Lt * B + Cφ * η)))
    by ring]
  refine norm_cotangentTensor_le_two_mul _ fun i => ?_
  have ec : (gaugeTransform Frame.flat (fun y => GaugeAmbientAlgebra.factorwiseNormalize (cutoffInterpolation gp gm y)) (gaugeTransform Frame.flat gm A) x) i =
      InfinitesimalGaugeAlgebra.adjointAction (GaugeAmbientAlgebra.factorwiseNormalize (cutoffInterpolation gp gm x)) (gaugeTransform Frame.flat gm A x i) -
        InfinitesimalGaugeAlgebra.ofGaugeAlgebra (Frame.flat.directionalDeriv i (fun y => GaugeAmbientAlgebra.factorwiseNormalize (cutoffInterpolation gp gm y)) x * star (GaugeAmbientAlgebra.factorwiseNormalize (cutoffInterpolation gp gm x))) := rfl
  rw [ec]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [GCu.2.2.2.2.2.1 x hx]
    exact (norm_cotangentTensor_apply_le _ i).trans (hbm x hxO.2)
  · refine (InfinitesimalGaugeAlgebra.ofGaugeAlgebra.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [((hN.2.1 _ hsu).2.2 _).2]
    exact hdu i

end AnnulusGaugeGluing
end MonopoleEquations
