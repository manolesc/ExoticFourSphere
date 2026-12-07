import MonopoleEquations.ControlledCharts.ComplexPairConjugation
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.ComplexPairDerivativeDeterminant
open MonopoleEquations.BubbleGluing

theorem isSmoothNear_add {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {f g : A → ℝ} {x : A}
    (hf : IsSmoothNear f x) (hg : IsSmoothNear g x) : IsSmoothNear (fun y => f y + g y) x := by
  filter_upwards [hf, hg] with y h1 h2 using h1.add h2

theorem forall_inner_complexSecondDeriv_pos_iff_mem [Fact ComplexSecondDerivCalculus] {u : RealFourSpace → ℝ} {y : RealFourSpace} (hu : IsSmoothNear u y) :
    (∀ v, v ≠ 0 → 0 < ⟪complexSecondDeriv u y v, v⟫) ↔ complexSecondDeriv u y ∈ posDefComplexLinearOperators := by
  obtain ⟨h1, h2⟩ := (Fact.out : ComplexSecondDerivCalculus).complexSecondDeriv_selfAdjoint_complexLinear hu
  simp only [posDefComplexLinearOperators, posDefOperators, Set.mem_setOf_eq]
  exact ⟨fun h => ⟨⟨h1, h⟩, h2⟩, fun h => h.1.2⟩

theorem forall_inner_pos_iff_and_eventually_mem_and_isSmoothNear [Fact ComplexSecondDerivCalculus] [Fact InverseSqrtProperties] {u : RealFourSpace → ℝ} {x : RealFourSpace} (hu : IsSmoothNear u x) :
    ((∀ v, v ≠ 0 → 0 < ⟪complexSecondDeriv u x v, v⟫) ↔ complexSecondDeriv u x ∈ posDefComplexLinearOperators) ∧
    (complexSecondDeriv u x ∈ posDefComplexLinearOperators → (∀ᶠ y in 𝓝 x, complexSecondDeriv u y ∈ posDefComplexLinearOperators) ∧ IsSmoothNear (potentialFrame u) x ∧ IsSmoothNear (potentialLogVolume u) x) := by
  refine ⟨forall_inner_complexSecondDeriv_pos_iff_mem hu, fun hH => ?_⟩
  have hI := (Fact.out : InverseSqrtProperties)
  have hl := (Fact.out : ComplexSecondDerivCalculus).isSmoothNear_complexSecondDeriv hu
  have hx : complexSecondDeriv u x ∈ positiveDefiniteOperators := (forall_inner_complexSecondDeriv_pos_iff_mem hu).2 hH
  have ev1 : ∀ᶠ y in 𝓝 x, complexSecondDeriv u y ∈ positiveDefiniteOperators :=
    hl.self_of_nhds.continuousAt.preimage_mem_nhds (hI.isOpen_posSymmPart.mem_nhds hx)
  have ev2 : ∀ᶠ y in 𝓝 x, IsSmoothNear u y := hu.eventually_nhds
  have evH : ∀ᶠ y in 𝓝 x, complexSecondDeriv u y ∈ posDefComplexLinearOperators := by
    filter_upwards [ev1, ev2] with y h1 h2 using (forall_inner_complexSecondDeriv_pos_iff_mem h2).1 h1
  have hF : IsSmoothNear (potentialFrame u) x := by
    filter_upwards [ev1, hl] with y h1 h2
    exact (hI.invSqrt_spec.1.contDiffAt (hI.isOpen_posSymmPart.mem_nhds h1)).comp y h2
  refine ⟨evH, hF, ?_⟩
  have e : potentialLogVolume u = fun y => -Real.log (inverseSqrt (complexSecondDeriv u y)).det - u y := by
    funext y; simp [potentialLogVolume, Frame.volumeDensity, potentialFrame, Real.log_inv, Real.log_abs]
  rw [e]
  filter_upwards [evH, hF, hu] with y h1 h2 h3
  have hd : (inverseSqrt (complexSecondDeriv u y)).det ≠ 0 := (hI.isInvertible_invSqrt_of_mem _ h1.1).2.1.ne'
  exact ((Real.contDiffAt_log.2 hd).comp y (contDiff_det.contDiffAt.comp y h2)).neg.sub h3

variable [Fact OrthogonalComplexStructureFacts] [Fact HolomorphicMapCalculus] [Fact ComplexSecondDerivCalculus] [Fact FrameOfMetricCalculus] [Fact InverseSqrtProperties]

theorem isSmoothNear_pullbackPotential_and_complexSecondDeriv_eq {u : ComplexTwoSpace → ℝ} {Φ : ComplexTwoSpace → ComplexTwoSpace} {σ : ℝ} {p : ComplexTwoSpace} (h : IsHolomorphicWithSignAt Φ σ p) (hu : IsSmoothNear u (Φ p)) :
    IsSmoothNear (volumeFormPullback u Φ) p ∧
    complexSecondDeriv (volumeFormPullback u Φ ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace p) = adjointConj (fderiv ℝ (realMapOfComplexPairMap Φ) (complexPairToRealFourSpace p)) (complexSecondDeriv (u ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace (Φ p))) ∧
    complexSecondDeriv (u ∘ Φ ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace p) = complexSecondDeriv (volumeFormPullback u Φ ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace p) ∧
    (complexSecondDeriv (volumeFormPullback u Φ ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace p) ∈ posDefComplexLinearOperators ↔ complexSecondDeriv (u ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace (Φ p)) ∈ posDefComplexLinearOperators) ∧
    (complexSecondDeriv (u ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace (Φ p)) ∈ posDefComplexLinearOperators →
      potentialLogVolume (volumeFormPullback u Φ ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace p) = potentialLogVolume (u ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace (Φ p))) := by
  have hLev := (Fact.out : ComplexSecondDerivCalculus)
  have hφx : realMapOfComplexPairMap Φ (complexPairToRealFourSpace p) = complexPairToRealFourSpace (Φ p) := by simp [realMapOfComplexPairMap, realFourSpaceToComplexPair_complexPairToRealFourSpace]
  obtain ⟨hφs, hNJ, -⟩ := exists_analyticAt_det_eq_sq_norm_of_isHolomorphicWithSignAt h
  have hu0 : IsSmoothNear (u ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace (Φ p)) := isSmoothNear_comp_realFourSpaceToComplexPair (by rwa [realFourSpaceToComplexPair_complexPairToRealFourSpace])
  have hu' : IsSmoothNear (u ∘ realFourSpaceToComplexPair) (realMapOfComplexPairMap Φ (complexPairToRealFourSpace p)) := by rw [hφx]; exact hu0
  have hcomp : IsSmoothNear ((u ∘ realFourSpaceToComplexPair) ∘ realMapOfComplexPairMap Φ) (complexPairToRealFourSpace p) := isSmoothNear_comp hφs hu'
  have e1 : u ∘ Φ ∘ realFourSpaceToComplexPair = (u ∘ realFourSpaceToComplexPair) ∘ realMapOfComplexPairMap Φ := by funext y; simp [realMapOfComplexPairMap, realFourSpaceToComplexPair_complexPairToRealFourSpace]
  have e2 : volumeFormPullback u Φ ∘ realFourSpaceToComplexPair = fun y => ((u ∘ realFourSpaceToComplexPair) ∘ realMapOfComplexPairMap Φ) y + (logAbsDetFDeriv Φ ∘ realFourSpaceToComplexPair) y := by
    funext y; simp [volumeFormPullback, realMapOfComplexPairMap, realFourSpaceToComplexPair_complexPairToRealFourSpace]
  obtain ⟨hrs, hrl⟩ := complexSecondDeriv_logAbsDetFDeriv_eq_zero h
  have hpbs : IsSmoothNear (volumeFormPullback u Φ ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace p) := by rw [e2]; exact isSmoothNear_add hcomp hrs
  have lev_eq : complexSecondDeriv (volumeFormPullback u Φ ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace p) = complexSecondDeriv ((u ∘ realFourSpaceToComplexPair) ∘ realMapOfComplexPairMap Φ) (complexPairToRealFourSpace p) := by
    rw [e2, (hLev.complexSecondDeriv_add_sub hcomp hrs).1, hrl, add_zero]
  have hol := hLev.inner_complexSecondDeriv_comp_of_normalizes hφs hu' hNJ
  have cg_eq : complexSecondDeriv ((u ∘ realFourSpaceToComplexPair) ∘ realMapOfComplexPairMap Φ) (complexPairToRealFourSpace p) =
      adjointConj (fderiv ℝ (realMapOfComplexPairMap Φ) (complexPairToRealFourSpace p)) (complexSecondDeriv (u ∘ realFourSpaceToComplexPair) (realMapOfComplexPairMap Φ (complexPairToRealFourSpace p))) := by
    refine ContinuousLinearMap.ext fun v => ext_inner_right ℝ fun w => ?_
    rw [hol]
    show _ = ⟪ContinuousLinearMap.adjoint (fderiv ℝ (realMapOfComplexPairMap Φ) (complexPairToRealFourSpace p))
      (complexSecondDeriv (u ∘ realFourSpaceToComplexPair) (realMapOfComplexPairMap Φ (complexPairToRealFourSpace p)) (fderiv ℝ (realMapOfComplexPairMap Φ) (complexPairToRealFourSpace p) v)), w⟫
    rw [ContinuousLinearMap.adjoint_inner_left]
  have hinn : ∀ v, ⟪complexSecondDeriv (volumeFormPullback u Φ ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace p) v, v⟫ = ⟪complexSecondDeriv (u ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace (Φ p))
      (fderiv ℝ (realMapOfComplexPairMap Φ) (complexPairToRealFourSpace p) v), fderiv ℝ (realMapOfComplexPairMap Φ) (complexPairToRealFourSpace p) v⟫ := by
    intro v; rw [lev_eq, hol, hφx]
  have hdet : 0 < (fderiv ℝ (realMapOfComplexPairMap Φ) (complexPairToRealFourSpace p)).det := det_fderiv_pos_of_isHolomorphicWithSignAt h
  obtain ⟨M, hM⟩ := isInvertible_of_det_ne_zero hdet.ne'
  have hiff : complexSecondDeriv (volumeFormPullback u Φ ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace p) ∈ posDefComplexLinearOperators ↔ complexSecondDeriv (u ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace (Φ p)) ∈ posDefComplexLinearOperators := by
    rw [← forall_inner_complexSecondDeriv_pos_iff_mem hpbs, ← forall_inner_complexSecondDeriv_pos_iff_mem hu0]
    constructor
    · intro hG w hw
      have hv : M.symm w ≠ 0 := by simpa using hw
      have := hG _ hv
      rwa [hinn, ← hM, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] at this
    · intro hH v hv
      rw [hinn]
      apply hH
      rw [← hM, ContinuousLinearEquiv.coe_coe]; simpa using hv
  refine ⟨?_, by rw [lev_eq, cg_eq, hφx], by rw [e1, lev_eq], hiff, fun hH => ?_⟩
  · have := isSmoothNear_comp_complexPairToRealFourSpace (F := ℝ) (g := volumeFormPullback u Φ ∘ realFourSpaceToComplexPair) hpbs
    refine isSmoothNear_congr_of_eventuallyEq (Eventually.of_forall fun z => ?_) this
    simp [realFourSpaceToComplexPair_complexPairToRealFourSpace]
  · have hG := hiff.2 hH
    have hpl := (Fact.out : FrameOfMetricCalculus).frameChange_potentialFrame_of_pluriharmonic (u := volumeFormPullback u Φ ∘ realFourSpaceToComplexPair) hφs hu' hrs hrl hNJ
      (Eventually.of_forall fun y => congrFun e2 y) hG.1 (by rw [hφx]; exact hH.1)
    have hvol := hpl.2
    rw [hφx] at hvol
    have hisq := ((Fact.out : InverseSqrtProperties).isInvertible_invSqrt_of_mem _ hH.1).2.1
    have hv0 : 0 < (potentialFrame (u ∘ realFourSpaceToComplexPair)).volumeDensity (complexPairToRealFourSpace (Φ p)) := by
      simp only [Frame.volumeDensity, potentialFrame]; exact inv_pos.2 (abs_pos.2 hisq.ne')
    have hr : (logAbsDetFDeriv Φ ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace p) = Real.log (fderiv ℝ (realMapOfComplexPairMap Φ) (complexPairToRealFourSpace p)).det := by
      simp only [Function.comp_apply, realFourSpaceToComplexPair_complexPairToRealFourSpace, logAbsDetFDeriv_eq_log_abs_det_fderiv, Real.log_abs]
    simp only [potentialLogVolume]
    rw [hvol, Real.log_mul hv0.ne' hdet.ne', e2]
    simp only at hr ⊢
    rw [hr, ← hφx]; simp only [Function.comp_apply]; ring

end MonopoleEquations.ComplexPairDerivativeDeterminant

namespace MonopoleEquations.BubbleGluing
open ComplexPairDerivativeDeterminant

theorem logAbsDetFDerivPullbackProperties_holds [Fact OrthogonalComplexStructureFacts] [Fact HolomorphicMapCalculus] [Fact ComplexSecondDerivCalculus] [Fact FrameOfMetricCalculus] [Fact InverseSqrtProperties] :
    LogAbsDetFDerivPullbackProperties where
  det_fderiv_real_eq_det_fderiv Φ x := det_fderiv_realMapOfComplexPairMap Φ x
  logAbsDetFDeriv_comp _ _ _ hΨ hΦ := logAbsDetFDeriv_comp_and_pullbackPotential_comp hΨ hΦ
  isSmoothNear_of_isSmoothLocalDiffeomorphAt _ _ h := isSmoothNear_and_isInvertible_of_isSmoothLocalDiffeomorphAt h
  isSmoothLocalDiffeomorphAt_of_isHolomorphicWithSignAt _ _ _ h := isSmoothLocalDiffeomorphAt_and_complexSecondDeriv_eq_zero h
  isHolomorphicWithSignAt_comp _ _ _ _ _ hΨ hΦ := isHolomorphicWithSignAt_comp hΨ hΦ
  complexSecondDeriv_pullbackPotential _ _ _ _ h hu := isSmoothNear_pullbackPotential_and_complexSecondDeriv_eq h hu
  mem_posDefComplexLinearOperators_iff _ _ hu := forall_inner_pos_iff_and_eventually_mem_and_isSmoothNear hu

instance instFactLogAbsDetFDerivPullbackProperties
    [Fact OrthogonalComplexStructureFacts] [Fact HolomorphicMapCalculus] [Fact ComplexSecondDerivCalculus] [Fact FrameOfMetricCalculus] [Fact InverseSqrtProperties] : Fact LogAbsDetFDerivPullbackProperties :=
  ⟨logAbsDetFDerivPullbackProperties_holds⟩

end MonopoleEquations.BubbleGluing
