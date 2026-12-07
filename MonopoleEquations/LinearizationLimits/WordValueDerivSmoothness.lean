import MonopoleEquations.LinearizationLimits.ShiftedInverseDirectionalDerivBound
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace WordValueDerivBound
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

theorem orthogonalSumMk_add {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] (a a' : W) (b b' : W') : orthogonalSumMk a b + orthogonalSumMk a' b' = orthogonalSumMk (a + a') (b + b') := rfl

theorem integral_eq_of_frame_eq [MeasurableSpace X] {G G' : OrthonormalFrameMetric 𝒜} (h : G.frame = G'.frame) (f : 𝒜.LocalFamily ℝ) :
    G.integral f = G'.integral f := by
  simp only [OrthonormalFrameMetric.integral, OrthonormalFrameMetric.frameVolumeMeasure, h]
theorem frame_frameGeometry_metric_eq {B : LiftedPrincipalBundle P 𝒜} (M : ℝ → CompatibleMetric B) (B' : B.EquivalentOffFinite) (t : ℝ) :
    (B'.metric M t).frameGeometry.frame = (M t).frameGeometry.frame := rfl
theorem integral_frameGeometry_metric_eq {B : LiftedPrincipalBundle P 𝒜} (M : ℝ → CompatibleMetric B) (B' : B.EquivalentOffFinite) (t : ℝ) (f : 𝒜.LocalFamily ℝ) :
    (B'.metric M t).frameGeometry.integral f = (M t).frameGeometry.integral f := integral_eq_of_frame_eq (frame_frameGeometry_metric_eq M B' t) f
theorem l2NormSq_metric_eq {B : LiftedPrincipalBundle P 𝒜} (M : ℝ → CompatibleMetric B) (B' : B.EquivalentOffFinite) (t : ℝ) {W : Type} [NormedAddCommGroup W]
    (f : 𝒜.LocalFamily W) : (B'.metric M t).l2NormSq f = (M t).l2NormSq f := integral_frameGeometry_metric_eq M B' t _
theorem integralNormPowFour_metric_eq {B : LiftedPrincipalBundle P 𝒜} (M : ℝ → CompatibleMetric B) (B' : B.EquivalentOffFinite) (t : ℝ) {W : Type} [NormedAddCommGroup W]
    (f : 𝒜.LocalFamily W) : (B'.metric M t).integralNormPowFour f = (M t).integralNormPowFour f := integral_frameGeometry_metric_eq M B' t _

section
variable {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B)

theorem isSmoothSection_compositeOperatorDirectionalDeriv [Fact DeformationOperatorGlobalProperties] [Fact HasSmoothSectionCalculus] (hP : P.IsQuaternionicUnitary) {A : Fin 𝒜.numCharts → GaugePotential r s} (hA : M.IsConnection A)
    {α : 𝒜.LocalFamily (CotangentTensor (InfinitesimalGaugeAlgebra r s))} (hα : B.cotangentAdjointCocycle.IsSmoothSection α) {v : 𝒜.LocalFamily (DeformationDomainFiber r s V)} (hv : B.positiveFieldCocycle.IsSmoothSection v) :
    B.positiveFieldCocycle.IsSmoothSection fun a x => P.compositeOperatorDirectionalDeriv (M.frame a) (A a) (α a) (v a) x :=
  (smoothSectionCalculus_holds M.frameGeometry B.positiveFieldCocycle B.positiveFieldCocycle).isSmoothSection_add (isSmoothSection_localDeformationAdjoint M hP hA (isSmoothSection_deformationOperatorPerturbation M hP hα hv)) (isSmoothSection_adjointOperatorPerturbation M hP hα (isSmoothSection_localDeformationOperator M hP hA hv))

theorem isContinuous_norm_of_configCocycle [Fact DeformationOperatorGlobalProperties] (M : CompatibleMetric B) (hP : P.IsQuaternionicUnitary) {u : 𝒜.LocalFamily (ConfigurationFibre r s V)} (hu : B.configCocycle.IsSmoothSection u) :
    𝒜.IsContinuous fun a x => ‖u a x‖ := by
  have h1 := isSmoothSection_fst_and_snd_of_configCocycle M hP hu
  have iT := (cotangentAdjointCocycle_isOrthogonalCocycle M hP).norm_apply_eq
  have iP := norm_positiveActionCocycle_apply (positiveFieldCocycle_isOrthogonalCocycle M hP)
  refine ⟨fun a b x hx => ?_, fun a => (hu.1 a).continuousOn.norm⟩
  show ‖u a x‖ = ‖u b (𝒜.transition a b x)‖
  have e1 : ‖(u a x).fst‖ = ‖(u b (𝒜.transition a b x)).fst‖ := by
    have := h1.1.2 a b x hx
    simp only at this
    rw [this, iT a b x hx]
  have e2 : ‖(u a x).snd‖ = ‖(u b (𝒜.transition a b x)).snd‖ := by
    have := h1.2.2 a b x hx
    simp only at this
    rw [this, iP a b x hx]
  have s1 := WithLp.prod_norm_sq_eq_of_L2 (u a x)
  have s2 := WithLp.prod_norm_sq_eq_of_L2 (u b (𝒜.transition a b x))
  have : ‖u a x‖ ^ 2 = ‖u b (𝒜.transition a b x)‖ ^ 2 := by rw [s1, s2, e1, e2]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this

theorem isSmoothSection_wordValueDeriv [Fact ShiftedInverseCharacterization] [Fact DeformationOperatorGlobalProperties] [Fact HasSmoothSectionCalculus] [Fact SourcesAreSmoothSections] [Fact WordValuesAreSections] (hP : P.IsQuaternionicUnitary)
    {m : ℝ} (hm : 0 < m) {c : Configuration 𝒜 r s V} (hc : M.IsSmoothConfigurationSection c) {u : 𝒜.LocalFamily (ConfigurationFibre r s V)}
    (hu : B.configCocycle.IsSmoothSection u) : ∀ w : OperatorWord 𝒜 r s V, w.IsAdmissible B → B.positiveFieldCocycle.IsSmoothSection (M.wordValueDeriv m c u w) := by
  have O := (Fact.out : SourcesAreSmoothSections) r s V X P 𝒜 B M hP
  have VS := ((Fact.out : WordValuesAreSections) r s V X P 𝒜 B M hP m c hm hc).1
  have CA := smoothSectionCalculus_holds M.frameGeometry B.positiveFieldCocycle B.positiveFieldCocycle
  have hα := (isSmoothSection_fst_and_snd_of_configCocycle M hP hu).1
  have hA := hc.1.isConnection
  have inner : ∀ (w : OperatorWord 𝒜 r s V), w.IsAdmissible B → ∀ S, B.positiveFieldCocycle.IsSmoothSection S →
      B.positiveFieldCocycle.IsSmoothSection (M.shiftedCompositeOperatorInverse m c.potential fun a x => S a x -
        P.compositeOperatorDirectionalDeriv (M.frame a) (c.potential a) (fun y => (u a y).fst) (M.wordValue m c w a) x) := fun w hw S hS =>
    isSmoothSection_shiftedCompositeOperatorInverse M hP hm hA (CA.isSmoothSection_sub hS (isSmoothSection_compositeOperatorDirectionalDeriv M hP hA hα (VS w hw).1.1))
  intro w
  induction w with
  | field =>
    intro _
    exact (smoothSectionCalculus_holds M.frameGeometry B.positiveActionCocycle (B.adjointCocycle.orthogonalSum (B.selfDualCocycle B.adjointCocycle))).isSmoothSection_pair (isSmoothSection_fst_and_snd_of_configCocycle M hP hu).2
      (smoothSectionCalculus_holds M.frameGeometry (B.adjointCocycle.orthogonalSum (B.selfDualCocycle B.adjointCocycle)) B.positiveActionCocycle).isSmoothSection_zero
  | applyMap o w ih =>
    intro hw
    exact inner (.applyMap o w) hw _ ((O.1 o hw.1).2.1 _ (ih hw.2))
  | momentMap w w' ih ih' =>
    intro hw
    have h1 := (O.2.2.2.1 _ _ (ih hw.1) (VS w' hw.2).1.1).1
    have h2 := (O.2.2.2.1 _ _ (VS w hw.1).1.1 (ih' hw.2)).1
    refine inner (.momentMap w w') hw _ ?_
    have e := CA.isSmoothSection_add h1 h2
    simp only [orthogonalSumMk_add, add_zero] at e
    exact e
  | action w w' ih ih' =>
    intro hw
    have h1 := (O.2.2.2.1 _ _ (ih hw.1) (VS w' hw.2).1.1).2
    have h2 := (O.2.2.2.1 _ _ (VS w hw.1).1.1 (ih' hw.2)).2
    refine inner (.action w w') hw _ ?_
    have e := CA.isSmoothSection_add h1 h2
    simp only [orthogonalSumMk_add, add_zero] at e
    exact e
  | constant b =>
    intro _
    exact isSmoothSection_shiftedCompositeOperatorInverse M hP hm hA (CA.isSmoothSection_neg (isSmoothSection_compositeOperatorDirectionalDeriv M hP hA hα (VS (.constant b) trivial).1.1))

end
end WordValueDerivBound
