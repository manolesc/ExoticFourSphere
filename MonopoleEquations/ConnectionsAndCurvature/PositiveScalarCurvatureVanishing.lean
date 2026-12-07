import MonopoleEquations.ConnectionsAndCurvature.SelfDualDecompositionIdentities
import MonopoleEquations.ConnectionsAndCurvature.AssociatedBundleStructure
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace SelfDualFactorVanishing
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem factorInner_self_nonneg (f : GaugeFactor r s) (ξ : InfinitesimalGaugeAlgebra r s) : 0 ≤ factorInner f ξ ξ := by
  unfold factorInner
  refine Finset.sum_nonneg fun α _ => ?_
  split_ifs
  · exact mul_self_nonneg _
  · exact le_rfl

theorem factorNormSq_nonneg (f : GaugeFactor r s) (w : SelfDualTensor (InfinitesimalGaugeAlgebra r s)) : 0 ≤ factorNormSq f w :=
  Finset.sum_nonneg fun a _ => factorInner_self_nonneg f (w a)

theorem factorNormSq_zero (f : GaugeFactor r s) : factorNormSq f (0 : SelfDualTensor (InfinitesimalGaugeAlgebra r s)) = 0 := by
  simp [factorNormSq, factorInner]

theorem weightedMomentMapNormSq_nonneg (P : QuaternionicRepresentation r s V) {t : GaugeFactor r s → ℝ} (ht : ∀ f, 0 ≤ t f) (v : V) :
    0 ≤ P.weightedMomentMapNormSq t v :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (ht _) (sq_nonneg _)

theorem imQuaternionTensorAction_zero (P : QuaternionicRepresentation r s V) : P.imQuaternionTensorAction (fun _ => (0 : InfinitesimalGaugeAlgebra r s)) = 0 := by
  simp [QuaternionicRepresentation.imQuaternionTensorAction]

theorem scaledMomentMap_zero (P : QuaternionicRepresentation r s V) (t : GaugeFactor r s → ℝ) : P.scaledMomentMap t (0 : V) 0 = 0 := by
  ext1 a
  simp [QuaternionicRepresentation.scaledMomentMap]

theorem apply_eq_zero_of_factorNormSq_eq_zero {f : GaugeFactor r s} {w : SelfDualTensor (InfinitesimalGaugeAlgebra r s)} (h : factorNormSq f w = 0) (a : Fin 3)
    (α : GaugeAlgebraBasisIndex r s) (hα : α.factor = f) : w a α = 0 := by
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun b _ => factorInner_self_nonneg f (w b))).1 h a (Finset.mem_univ a)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun β _ => by
    split_ifs
    · exact mul_self_nonneg _
    · exact le_rfl)).1 h1 α (Finset.mem_univ α)
  rw [if_pos hα] at h2
  exact mul_self_eq_zero.1 h2

theorem apply_eq_zero_of_selfDualPart_eq_zero (fa : TwoFormDecomposition) {F : CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra r s))} (hF : ∀ i j, F j i = -F i j)
    (hp : selfDualComponents _ F = 0) (α : GaugeAlgebraBasisIndex r s) (hm : ∀ a, antiSelfDualComponents _ F a α = 0) (i j : Fin 4) :
    F i j α = 0 := by
  have h := (fa.eq_selfDual_add_antiSelfDual_of_skew F hF).1
  rw [hp, map_zero, zero_add] at h
  rw [h]
  show (∑ a, (imCoords (star (quaternionBasis i) * quaternionBasis j) a / 2) • (antiSelfDualComponents _ F a)) α = 0
  simp [hm]

end SelfDualFactorVanishing
open SelfDualFactorVanishing

theorem solutionsTrivialOfPositiveScalarCurvature [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus] [Fact HasAssociatedBundleCocycles] [Fact HasSmoothOperations]
    [Fact IntegratedEnergyIdentities] [Fact TwoFormDecomposition] [Fact GaugeConnectionIdentities] : SolutionsTrivialOfPositiveScalarCurvature := by
  intro X _ _ _ _ _ _ _ r s V _ _ _ P 𝒜 B M t c hP ht hs hc
  have fMe : IntegralPropertiesHold := @Fact.out IntegralPropertiesHold _
  have fC : HasSmoothSectionCalculus := @Fact.out HasSmoothSectionCalculus _
  have fCn : HasMetricConnectionCalculus := @Fact.out HasMetricConnectionCalculus _
  have fB : HasAssociatedBundleCocycles := @Fact.out HasAssociatedBundleCocycles _
  have fMt : HasSmoothOperations := @Fact.out HasSmoothOperations _
  have fE : IntegratedEnergyIdentities := @Fact.out IntegratedEnergyIdentities _
  have fF : TwoFormDecomposition := @Fact.out TwoFormDecomposition _
  have fG : GaugeConnectionIdentities := @Fact.out GaugeConnectionIdentities _
  have hMe : M.frameGeometry.IntegralProperties := fMe M.frameGeometry
  have hE := fE M t hP
  have hops : M.HasSmoothGaugeOperations t := fMt M t hP
  have hBd : B.HasOrthogonalAssociatedCocycles B.positiveActionCocycle := fB B.positiveActionCocycle hP
  have hCo := fC M.frameGeometry B.positiveActionCocycle B.positiveActionCocycle
  obtain ⟨-, hN, -⟩ := hCo.isSmooth_norm_sq hBd.positiveActionCocycle_isOrthogonalCocycle hc.isSmoothConfiguration.isSmoothSection
  have hS : 𝒜.IsContinuous M.frameGeometry.scalarCurvature := (fCn M.frameGeometry).1.1
  have izero : M.frameGeometry.integral (fun _ _ => (0 : ℝ)) = 0 := by simp [OrthonormalFrameMetric.integral, FiniteAtlas.globalize]
  have hh : 𝒜.IsContinuous (fun a x => (M.frame a).scalarCurvature x / 4 * ‖c.matterField a x‖ ^ 2) := by
    refine ⟨fun a b x hx => ?_, fun a => ?_⟩
    · have e1 : (M.frame a).scalarCurvature x = (M.frame b).scalarCurvature (𝒜.transition a b x) := hS.1 a b x hx
      have e2 : ‖c.matterField a x‖ ^ 2 = ‖c.matterField b (𝒜.transition a b x)‖ ^ 2 := hN.1 a b x hx
      show (M.frame a).scalarCurvature x / 4 * ‖c.matterField a x‖ ^ 2 =
        (M.frame b).scalarCurvature (𝒜.transition a b x) / 4 * ‖c.matterField b (𝒜.transition a b x)‖ ^ 2
      rw [e1, e2]
    · have h1 : ContinuousOn (M.frame a).scalarCurvature (𝒜.chartTarget a) := hS.2 a
      exact (h1.div_const 4).mul (hN.2 a)
  have hI := hE.1 0 c hc
  have h1 : 0 ≤ M.frameGeometry.integral
      (fun a x => ‖covariantDeriv (M.frame a) (P.positiveSpinorConnection (M.frame a) (c.potential a)) (c.matterField a) x‖ ^ 2) :=
    hMe.integral_nonneg fun a x _ => by positivity
  have h3 : 0 ≤ M.frameGeometry.integral (fun a x => P.weightedMomentMapNormSq t (c.matterField a x)) :=
    hMe.integral_nonneg fun a x _ => weightedMomentMapNormSq_nonneg P ht _
  have h4 : M.frameGeometry.integral (fun a x => ⟪P.imQuaternionTensorAction (fun b => (0 : 𝒜.LocalFamily (SelfDualTensor (InfinitesimalGaugeAlgebra r s))) a x b) (c.matterField a x),
      c.matterField a x⟫) = 0 := by
    have e : (fun a x => ⟪P.imQuaternionTensorAction (fun b => (0 : 𝒜.LocalFamily (SelfDualTensor (InfinitesimalGaugeAlgebra r s))) a x b) (c.matterField a x),
        c.matterField a x⟫) = fun _ _ => (0 : ℝ) := by
      funext a x
      have : (fun b => (0 : 𝒜.LocalFamily (SelfDualTensor (InfinitesimalGaugeAlgebra r s))) a x b) = fun _ => (0 : InfinitesimalGaugeAlgebra r s) := rfl
      rw [this, imQuaternionTensorAction_zero]
      simp
    rw [e, izero]
  have hz := hMe.eq_zero_of_integral_nonpos hh (fun a x hx =>
    mul_nonneg (div_nonneg (hs a x hx).le (by norm_num)) (by positivity)) (by linarith)
  have hΦ : ∀ a, ∀ x ∈ 𝒜.chartTarget a, c.matterField a x = 0 := by
    intro a x hx
    have h5 := hz a x hx
    have h6 : (M.frame a).scalarCurvature x / 4 ≠ 0 := (div_pos (hs a x hx) (by norm_num)).ne'
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 h5).resolve_left h6))
  have hfP : ∀ a, ∀ x ∈ 𝒜.chartTarget a, selfDualFieldStrength (M.frame a) (c.potential a) x = 0 := by
    intro a x hx
    have h5 : P.curvatureResidual t (M.frame a) (c.potential a) (c.matterField a) x = 0 := (hc.isSolutionOn a).curvatureResidual_eq x hx
    unfold QuaternionicRepresentation.curvatureResidual at h5
    rw [hΦ a x hx, scaledMomentMap_zero, sub_zero] at h5
    exact h5
  refine ⟨fun a x hx => ⟨hΦ a x hx, hfP a x hx⟩, fun f => ?_⟩
  have hPot := hc.isSmoothConfiguration.isConnection
  have hL := hE.2.1 c.potential hPot f
  have hP0 : M.frameGeometry.integral (fun a x => factorNormSq f (selfDualFieldStrength (M.frame a) (c.potential a) x)) = 0 := by
    rw [hMe.integral_congr (g := fun _ _ => (0 : ℝ)) (fun a x hx => by
      show factorNormSq f (selfDualFieldStrength (M.frame a) (c.potential a) x) = 0
      rw [hfP a x hx, factorNormSq_zero]), izero]
  have hMn : 0 ≤ M.frameGeometry.integral (fun a x => factorNormSq f (antiSelfDualFieldStrength (M.frame a) (c.potential a) x)) :=
    hMe.integral_nonneg fun a x _ => factorNormSq_nonneg f _
  have hpi : 0 < 8 * Real.pi ^ 2 := by positivity
  rw [hP0, zero_sub] at hL
  refine ⟨?_, fun h0 a x hx i j α hα => ?_⟩
  · by_contra hlev
    have := mul_pos hpi (not_le.1 hlev)
    linarith
  · rw [h0, mul_zero] at hL
    have hz2 := hMe.eq_zero_of_integral_nonpos (hops.isContinuous_factorNormSq_of_antiSelfDual (hops.isSmoothSection_antiSelfDualFieldStrength hPot) f)
      (fun a x _ => factorNormSq_nonneg f _) (by linarith)
    have hq : factorNormSq f (antiSelfDualFieldStrength (M.frame a) (c.potential a) x) = 0 := hz2 a x hx
    exact apply_eq_zero_of_selfDualPart_eq_zero fF ((fG.adjointConnection_isMetricOn_and_curvature (M.frame_isSmoothOn a) (hc.isSolutionOn a).contDiffOn_potential).2.2.2.1 x) (hfP a x hx) α
      (fun b => apply_eq_zero_of_factorNormSq_eq_zero hq b α hα) i j

instance instFactSolutionsTrivialOfPositiveScalarCurvature
    [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus] [Fact HasAssociatedBundleCocycles] [Fact HasSmoothOperations]
    [Fact IntegratedEnergyIdentities] [Fact TwoFormDecomposition] [Fact GaugeConnectionIdentities] : Fact SolutionsTrivialOfPositiveScalarCurvature := ⟨solutionsTrivialOfPositiveScalarCurvature⟩

end MonopoleEquations
