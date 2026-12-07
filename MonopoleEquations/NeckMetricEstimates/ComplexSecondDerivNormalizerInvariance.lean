import MonopoleEquations.NeckMetricEstimates.ComplexSecondDerivAlgebra
open scoped RealInnerProductSpace ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace SecondDerivComplexStructure
variable [Fact OrthogonalComplexStructureFacts]

theorem fderiv_fderiv_complexStructureCLM_add_eq_zero_of_sign {φ : RealFourSpace → RealFourSpace} {y : RealFourSpace} (s : ℝ) (hs : s * s = 1) (hy : ContDiffAt ℝ ∞ φ y)
    (hev : ∀ᶠ z in 𝓝 y, ∀ a, fderiv ℝ φ z (complexStructureCLM a) = s • complexStructureCLM (fderiv ℝ φ z a)) (v w : RealFourSpace) :
    fderiv ℝ (fderiv ℝ φ) y (complexStructureCLM v) (complexStructureCLM w) + fderiv ℝ (fderiv ℝ φ) y v w = 0 := by
  have step : ∀ v a, fderiv ℝ (fderiv ℝ φ) y v (complexStructureCLM a) = s • complexStructureCLM (fderiv ℝ (fderiv ℝ φ) y v a) := by
    intro v a
    let T : (RealFourSpace →L[ℝ] RealFourSpace) →L[ℝ] RealFourSpace :=
      ContinuousLinearMap.apply ℝ RealFourSpace (complexStructureCLM a) - s • (complexStructureCLM.comp (ContinuousLinearMap.apply ℝ RealFourSpace a))
    have h1 : HasFDerivAt (fun z => T (fderiv ℝ φ z)) (T.comp (fderiv ℝ (fderiv ℝ φ) y)) y :=
      T.hasFDerivAt.comp y (hasFDerivAt_fderiv hy)
    have e : (fun z => T (fderiv ℝ φ z)) =ᶠ[𝓝 y] fun _ => (0 : RealFourSpace) := by
      filter_upwards [hev] with z hz
      simp [T, hz a]
    have h0 : HasFDerivAt (fun z => T (fderiv ℝ φ z)) (0 : RealFourSpace →L[ℝ] RealFourSpace) y :=
      (hasFDerivAt_const (0 : RealFourSpace) y).congr_of_eventuallyEq e
    have := congrArg (fun L : RealFourSpace →L[ℝ] RealFourSpace => L v) (h1.unique h0)
    simp only [T, ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.apply_apply,
      ContinuousLinearMap.zero_apply] at this
    exact sub_eq_zero.mp this
  have e1 : fderiv ℝ (fderiv ℝ φ) y (complexStructureCLM v) (complexStructureCLM w) = -fderiv ℝ (fderiv ℝ φ) y w v := by
    rw [step, fderiv_fderiv_apply_comm hy (complexStructureCLM v) w, step, map_smul, complexStructureCLM_complexStructureCLM_apply, smul_smul, hs, one_smul]
  rw [e1, fderiv_fderiv_apply_comm hy w v, neg_add_cancel]

theorem continuousAt_fderiv_complexStructureCLM_sub {φ : RealFourSpace → RealFourSpace} {y : RealFourSpace} (hy : ContDiffAt ℝ ∞ φ y) (a : RealFourSpace) :
    ContinuousAt (fun z => fderiv ℝ φ z (complexStructureCLM a) - complexStructureCLM (fderiv ℝ φ z a)) y := by
  have hc := (contDiffAt_fderiv hy).continuousAt
  exact (hc.clm_apply continuousAt_const).sub
    (complexStructureCLM.continuous.continuousAt.comp (hc.clm_apply continuousAt_const))

theorem fderiv_fderiv_complexStructureCLM_add_eq_zero {φ : RealFourSpace → RealFourSpace} {x : RealFourSpace} (hφ : IsSmoothNear φ x) (hN : ∀ᶠ y in 𝓝 x, NormalizesComplexStructure (fderiv ℝ φ y))
    (v w : RealFourSpace) : fderiv ℝ (fderiv ℝ φ) x (complexStructureCLM v) (complexStructureCLM w) + fderiv ℝ (fderiv ℝ φ) x v w = 0 := by
  by_cases hA : ∀ᶠ y in 𝓝 x, ∀ a, fderiv ℝ φ y (complexStructureCLM a) = (1 : ℝ) • complexStructureCLM (fderiv ℝ φ y a)
  · exact fderiv_fderiv_complexStructureCLM_add_eq_zero_of_sign 1 (by norm_num) (contDiffAt_of_isSmoothNear hφ) hA v w
  by_contra hne
  have hcont : ContinuousAt (fun y => fderiv ℝ (fderiv ℝ φ) y (complexStructureCLM v) (complexStructureCLM w) +
      fderiv ℝ (fderiv ℝ φ) y v w) x := by
    have hc := (contDiffAt_fderiv (contDiffAt_fderiv (contDiffAt_of_isSmoothNear hφ))).continuousAt
    exact ((hc.clm_apply continuousAt_const).clm_apply continuousAt_const).add
      ((hc.clm_apply continuousAt_const).clm_apply continuousAt_const)
  have hev1 := hcont.eventually_ne hne
  have hev2 := (hφ.and hN).eventually_nhds
  obtain ⟨y, hy1, hy2, hy3⟩ := ((Filter.not_eventually.mp hA).and_eventually (hev1.and hev2)).exists
  apply hy2
  have hyc : ContDiffAt ℝ ∞ φ y := hy3.self_of_nhds.1
  push_neg at hy1
  obtain ⟨a, ha⟩ := hy1
  rw [one_smul] at ha
  have hne' : (fun z => fderiv ℝ φ z (complexStructureCLM a) - complexStructureCLM (fderiv ℝ φ z a)) y ≠ 0 := sub_ne_zero.mpr ha
  have hev3 := (continuousAt_fderiv_complexStructureCLM_sub hyc a).eventually_ne hne'
  refine fderiv_fderiv_complexStructureCLM_add_eq_zero_of_sign (-1) (by norm_num) hyc ?_ v w
  filter_upwards [hev3, hy3] with z hz hz'
  rcases hz'.2 with h | h
  · exact absurd (sub_eq_zero.mpr (h a)) hz
  · intro b; rw [neg_one_smul]; exact h b

end SecondDerivComplexStructure

namespace ComplexSecondDeriv
open SecondDerivComplexStructure
variable [Fact OrthogonalComplexStructureFacts]

theorem inner_complexSecondDeriv_comp_of_normalizesComplexStructure {u : RealFourSpace → ℝ} {φ : RealFourSpace → RealFourSpace} {x : RealFourSpace} (hφ : IsSmoothNear φ x) (hu : IsSmoothNear u (φ x))
    (hN : ∀ᶠ y in 𝓝 x, NormalizesComplexStructure (fderiv ℝ φ y)) (v w : RealFourSpace) :
    ⟪complexSecondDeriv (u ∘ φ) x v, w⟫ = ⟪complexSecondDeriv u (φ x) (fderiv ℝ φ x v), fderiv ℝ φ x w⟫ := by
  have e : fderiv ℝ (u ∘ φ) =ᶠ[𝓝 x] fun y => (fderiv ℝ u (φ y)).comp (fderiv ℝ φ y) := by
    filter_upwards [hφ, (contDiffAt_of_isSmoothNear hφ).continuousAt.eventually hu] with y hy huy
    exact fderiv_comp y (differentiableAt huy) (differentiableAt hy)
  have hc : HasFDerivAt (fun y => fderiv ℝ u (φ y))
      ((fderiv ℝ (fderiv ℝ u) (φ x)).comp (fderiv ℝ φ x)) x :=
    (hasFDerivAt_fderiv (contDiffAt_of_isSmoothNear hu)).comp x (differentiableAt (contDiffAt_of_isSmoothNear hφ)).hasFDerivAt
  have h : HasFDerivAt (fun y => (fderiv ℝ u (φ y)).comp (fderiv ℝ φ y)) _ x :=
    hc.clm_comp (hasFDerivAt_fderiv (contDiffAt_of_isSmoothNear hφ))
  have hD : ∀ a b, fderiv ℝ (fderiv ℝ (u ∘ φ)) x a b =
      fderiv ℝ (fderiv ℝ u) (φ x) (fderiv ℝ φ x a) (fderiv ℝ φ x b) +
        fderiv ℝ u (φ x) (fderiv ℝ (fderiv ℝ φ) x a b) := by
    intro a b
    rw [e.fderiv_eq, h.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply]
    ring
  have hz := fderiv_fderiv_complexStructureCLM_add_eq_zero hφ hN v w
  rw [inner_complexSecondDeriv, inner_complexSecondDeriv, hD, hD, eq_neg_of_add_eq_zero_left hz, map_neg]
  rcases hN.self_of_nhds with hs | hs
  · simp only [complexStructure_eq_complexStructureCLM] at hs
    rw [hs, hs]; ring
  · simp only [complexStructure_eq_complexStructureCLM] at hs
    rw [hs, hs]
    simp only [map_neg, ContinuousLinearMap.neg_apply, neg_neg]; ring

end ComplexSecondDeriv
end MonopoleEquations
