import MonopoleEquations.RoundFourSphere.StereographicSphereFrame
open scoped ContDiff Topology RealInnerProductSpace Quaternion Manifold
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
open StereographicSphereFrame

set_option maxHeartbeats 1600000 in
theorem kernelFrameDerivDiffBoundedByNorm [Fact CoupledOperatorFamilySurjectiveFiniteKernel] [Fact ExistsBoundedDilationOrthonormalKernelFrame] [Fact WeightedIntegralExtendsContinuously] [Fact HigherNormJetBoundAndConvergence] [Fact ClutchedBundleFlatCorrespondence]
    [Fact ChiralAdjointL2KernelEqKernel] [Fact WeightedSectionCalculus] [Fact GaugeConformalChange] [Fact ContinuousExtensionProperties] [Fact HasAssociatedBundleCocycles] : KernelFrameDerivDiffBoundedByNorm := by
  intro X _ _ _ _ _ _ _ T r s v hv Γ V _ _ _ P hP
  obtain ⟨⟨S⟩, -, hUa, hSD⟩ := (Fact.out : ClutchedBundleFlatCorrespondence) r s V P 0 hP X T v hv
  have hSec := (hSD S).2.1
  obtain ⟨σ, σ', T₀, Bm, hco, hsurj, hfin, hker⟩ := (Fact.out : CoupledOperatorFamilySurjectiveFiniteKernel) X T r s v hv Γ V P S hP
  have hval : S.bundle.negativeActionCocycle.IsOrthogonalCocycle := ((Fact.out (p := HasAssociatedBundleCocycles)) S.bundle.negativeActionCocycle hP).negativeActionCocycle_isOrthogonalCocycle
  obtain ⟨b, hbs, hbi, hbp⟩ := (Fact.out : WeightedIntegralExtendsContinuously) X T V S.bundle.negativeActionCocycle σ 8 (fun y => (roundConformalFactor y ^ 3)⁻¹) hval hco
    (by norm_num) continuous_inv_roundConformalFactor_pow_three integrable_inv_roundConformalFactor_pow_three
  have hk := (Fact.out (p := ExistsBoundedDilationOrthonormalKernelFrame)) Γ.ConfigCompletion (σ.CompletedLevel 8) (σ'.CompletedLevel 7) T₀ Bm b hsurj hfin hbs
    (fun u hu => hbp (fun y => inv_roundConformalFactor_pow_three_pos y) u hu)
  obtain ⟨m, U, e, K, hk⟩ := hk
  have hU0 := hk.1
  have hLip := hk.2.1
  have he := hk.2.2
  have hinj : Function.Injective (σ.toCompletedLevel 8) := ((Fact.out (p := ContinuousExtensionProperties)) _ σ _ σ 8 8).2.2.2.1
  have hρ2 := negativeAction_clutchingTransition_isometry_inverse S hval
  have hρ' := hρ2.1
  have hρ := hρ2.2
  have hsm : ∀ w : S.bundle.negativeActionCocycle.smoothSections, ContDiff ℝ ∞ (w.1 T.originChartIndex) := fun w => by
    have := w.2.1.1 T.originChartIndex
    rw [hUa] at this
    exact contDiffOn_univ.mp this
  classical
  let ψ : Γ.smoothConfigSections → Fin m → S.bundle.negativeActionCocycle.smoothSections := fun u i =>
    if h : ∃ w : S.bundle.negativeActionCocycle.smoothSections, σ.toCompletedLevel 8 w = e (Γ.toConfigCompletion u) i then h.choose else 0
  have hψ : ∀ u, Γ.toConfigCompletion u ∈ U → (Γ.connectionOfSection u).IsSmoothAntiSelfDual → ∀ i, σ.toCompletedLevel 8 (ψ u i) = e (Γ.toConfigCompletion u) i ∧
      ∀ y, P.chiralOperatorAdjoint Frame.stereographicSphere ((Γ.connectionOfSection u).roundPotentials 0) ((ψ u i).1 T.originChartIndex) y = 0 := by
    intro u hu hok i
    have h2 := (hker u hok (e (Γ.toConfigCompletion u) i)).mp ((he _ hu).1 i)
    have hex : ∃ w : S.bundle.negativeActionCocycle.smoothSections, σ.toCompletedLevel 8 w = e (Γ.toConfigCompletion u) i := ⟨h2.choose, h2.choose_spec.1⟩
    have h1 : ψ u i = hex.choose := dif_pos hex
    have h3 : ψ u i = h2.choose := hinj (by rw [h1, hex.choose_spec, h2.choose_spec.1])
    exact ⟨by rw [h1, hex.choose_spec], by rw [h3]; exact h2.choose_spec.2⟩
  refine ⟨m, U, fun u i y => roundConformalFactor y ^ (-(3 / 2) : ℝ) • (ψ u i).1 T.originChartIndex y, hU0, ?_, ?_⟩
  · intro u hu hok
    have hOZ := (Fact.out (p := ChiralAdjointL2KernelEqKernel)) r s V P 0 hP (Γ.connectionOfSection u) hok
    have hrA : (Γ.connectionOfSection u).roundPotentials 0 = fun y => roundConformalFactor y • (Γ.connectionOfSection u).potential y := rfl
    refine ⟨fun i => ?_, fun i j => ?_, fun φ hφ => ?_⟩
    · rw [hOZ]
      refine ⟨⟨_, isWeightedSection_three_of_zero (ρ := fun y => P.negativeAction (clutchingTransition v.clutchingMap y)) hρ' hρ ((hSec (ψ u i).1).mp (ψ u i).2)⟩, ?_⟩
      have h := (hψ u hu hok i).2
      rw [hrA] at h
      exact (chiralOperatorAdjoint_stereographicSphere_eq_zero_iff hP _ _ ((hsm _).differentiable (by simp))).mp h
    · have hb := hbi (ψ u i) (ψ u j)
      rw [(hψ u hu hok i).1, (hψ u hu hok j).1, (he _ hu).2.1 i j] at hb
      rw [hb]
      congr 1; funext y
      simp only [real_inner_smul_left, real_inner_smul_right]
      rw [← mul_assoc, roundConformalFactor_rpow_neg_mul_self_eq_inv_pow_three]
    · rw [hOZ] at hφ
      have hw3 := hφ.1.choose_spec
      have hDφ := hφ.2
      have hw0 := isWeightedSection_zero_of_three (ρ := fun y => P.negativeAction (clutchingTransition v.clutchingMap y)) hρ' hρ hw3
      let F : T.toFiniteAtlas.LocalFamily V :=
        ![fun y => roundConformalFactor y ^ (3 / 2 : ℝ) • φ y, fun y => roundConformalFactor y ^ (3 / 2 : ℝ) • hφ.1.choose y]
      have hF : F ∈ S.bundle.negativeActionCocycle.smoothSections := (hSec F).mpr hw0
      let w : S.bundle.negativeActionCocycle.smoothSections := ⟨F, hF⟩
      have hw1 : ∀ y, w.1 T.originChartIndex y = roundConformalFactor y ^ (3 / 2 : ℝ) • φ y := fun y => rfl
      have hwD : ∀ y, P.chiralOperatorAdjoint Frame.stereographicSphere ((Γ.connectionOfSection u).roundPotentials 0) (w.1 T.originChartIndex) y = 0 := by
        rw [hrA]
        apply (chiralOperatorAdjoint_stereographicSphere_eq_zero_iff hP _ _ ((hsm w).differentiable (by simp))).mpr
        have : (fun y => roundConformalFactor y ^ (-(3 / 2) : ℝ) • w.1 T.originChartIndex y) = φ := by
          funext y
          rw [hw1, smul_smul, mul_comm, roundConformalFactor_rpow_mul_rpow_neg_eq_one, one_smul]
        rw [this]; exact hDφ
      have hz := (hker u hok (σ.toCompletedLevel 8 w)).mpr ⟨w, rfl, hwD⟩
      have hspan := (he _ hu).2.2 _ hz
      rw [Submodule.mem_span_range_iff_exists_fun] at hspan
      have hc := hspan.choose_spec
      have hsum : ∑ i, hspan.choose i • ψ u i = w := by
        apply hinj
        refine Eq.trans ?_ hc
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, (hψ u hu hok i).1]
      rw [Submodule.mem_span_range_iff_exists_fun]
      refine ⟨hspan.choose, ?_⟩
      funext y
      have h1 : ∑ i, hspan.choose i • (ψ u i).1 T.originChartIndex y = roundConformalFactor y ^ (3 / 2 : ℝ) • φ y := by
        have := congrArg (fun z : S.bundle.negativeActionCocycle.smoothSections => z.1 T.originChartIndex y) hsum
        simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply] at this
        rw [this, hw1]
      simp only [Finset.sum_apply, Pi.smul_apply]
      calc ∑ i, hspan.choose i • roundConformalFactor y ^ (-(3 / 2) : ℝ) • (ψ u i).1 T.originChartIndex y
          = roundConformalFactor y ^ (-(3 / 2) : ℝ) • ∑ i, hspan.choose i • (ψ u i).1 T.originChartIndex y := by
            rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
        _ = roundConformalFactor y ^ (-(3 / 2) : ℝ) • roundConformalFactor y ^ (3 / 2 : ℝ) • φ y := by rw [h1]
        _ = φ y := by rw [smul_smul, mul_comm, roundConformalFactor_rpow_mul_rpow_neg_eq_one, one_smul]
  · intro L hL
    have hcj := ((Fact.out (p := HigherNormJetBoundAndConvergence)) X T V S.bundle.negativeActionCocycle σ hval hco).1 V
      (fun y => roundConformalFactor y ^ (-(3 / 2) : ℝ) • ContinuousLinearMap.id ℝ V) T.originChartIndex L
      ((contDiff_roundConformalFactor_rpow _).smul contDiff_const) hL
    refine ⟨max hcj.choose 0 * K, fun u u' hu hu' hok hok' i y hy j hj => ?_⟩
    have h1 := hcj.choose_spec (ψ u i - ψ u' i) y hy j hj
    have hcd : ∀ w : S.bundle.negativeActionCocycle.smoothSections, ContDiff ℝ j (fun y => roundConformalFactor y ^ (-(3 / 2) : ℝ) • w.1 T.originChartIndex y) :=
      fun w => contDiff_infty.mp ((contDiff_roundConformalFactor_rpow _).smul (hsm w)) j
    have hfun : (fun y => (roundConformalFactor y ^ (-(3 / 2) : ℝ) • ContinuousLinearMap.id ℝ V)
        ((ψ u i - ψ u' i).1 T.originChartIndex y)) =
        (fun y => roundConformalFactor y ^ (-(3 / 2) : ℝ) • (ψ u i).1 T.originChartIndex y) -
          (fun y => roundConformalFactor y ^ (-(3 / 2) : ℝ) • (ψ u' i).1 T.originChartIndex y) := by
      funext y
      simp only [Submodule.coe_sub, Pi.sub_apply, smul_apply,
        ContinuousLinearMap.id_apply, smul_sub]
    rw [hfun, iteratedFDeriv_sub (hcd _) (hcd _), Pi.sub_apply] at h1
    have h2 : ‖σ.toCompletedLevel 8 (ψ u i - ψ u' i)‖ ≤ K * ‖Γ.toConfigCompletion u - Γ.toConfigCompletion u'‖ := by
      rw [map_sub, (hψ u hu hok i).1, (hψ u' hu' hok' i).1, ← dist_eq_norm (Γ.toConfigCompletion u)]
      calc ‖e (Γ.toConfigCompletion u) i - e (Γ.toConfigCompletion u') i‖ ≤ ‖e (Γ.toConfigCompletion u) - e (Γ.toConfigCompletion u')‖ :=
            norm_le_pi_norm (e (Γ.toConfigCompletion u) - e (Γ.toConfigCompletion u')) i
        _ = dist (e (Γ.toConfigCompletion u)) (e (Γ.toConfigCompletion u')) := (dist_eq_norm _ _).symm
        _ ≤ K * dist (Γ.toConfigCompletion u) (Γ.toConfigCompletion u') := hLip.dist_le_mul _ hu _ hu'
    show ‖iteratedFDeriv ℝ j (fun y => roundConformalFactor y ^ (-(3 / 2) : ℝ) • (ψ u i).1 T.originChartIndex y) y -
      iteratedFDeriv ℝ j (fun y => roundConformalFactor y ^ (-(3 / 2) : ℝ) • (ψ u' i).1 T.originChartIndex y) y‖ ≤
        max hcj.choose 0 * K * ‖Γ.toConfigCompletion u - Γ.toConfigCompletion u'‖
    calc _ ≤ hcj.choose * ‖σ.toCompletedLevel 8 (ψ u i - ψ u' i)‖ := h1
      _ ≤ max hcj.choose 0 * ‖σ.toCompletedLevel 8 (ψ u i - ψ u' i)‖ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      _ ≤ max hcj.choose 0 * (K * ‖Γ.toConfigCompletion u - Γ.toConfigCompletion u'‖) :=
          mul_le_mul_of_nonneg_left h2 (le_max_right _ _)
      _ = _ := by ring

instance instFactKernelFrameDerivDiffBoundedByNorm
    [Fact CoupledOperatorFamilySurjectiveFiniteKernel] [Fact ExistsBoundedDilationOrthonormalKernelFrame] [Fact WeightedIntegralExtendsContinuously] [Fact HigherNormJetBoundAndConvergence] [Fact ClutchedBundleFlatCorrespondence] [Fact ChiralAdjointL2KernelEqKernel]
    [Fact WeightedSectionCalculus] [Fact GaugeConformalChange] [Fact ContinuousExtensionProperties] [Fact HasAssociatedBundleCocycles] : Fact KernelFrameDerivDiffBoundedByNorm := ⟨kernelFrameDerivDiffBoundedByNorm⟩

end MonopoleEquations
