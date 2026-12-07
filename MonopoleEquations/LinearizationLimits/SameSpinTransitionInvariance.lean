import MonopoleEquations.LinearizationLimits.CutoffGaugeAlgebraPartBound
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace CokernelEstimates
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜}

theorem l2NormSq_ofSameSpinTransitions {B' : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) (h : HasSameSpinTransitions B B') {W : Type} [NormedAddCommGroup W]
    (u : 𝒜.LocalFamily W) : (M.ofSameSpinTransitions h).l2NormSq u = M.l2NormSq u := by
  unfold CompatibleMetric.l2NormSq OrthonormalFrameMetric.integral OrthonormalFrameMetric.frameVolumeMeasure; rfl

theorem integralNormPowFour_ofSameSpinTransitions {B' : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) (h : HasSameSpinTransitions B B') {W : Type} [NormedAddCommGroup W]
    (u : 𝒜.LocalFamily W) : (M.ofSameSpinTransitions h).integralNormPowFour u = M.integralNormPowFour u := by
  unfold CompatibleMetric.integralNormPowFour OrthonormalFrameMetric.integral OrthonormalFrameMetric.frameVolumeMeasure; rfl

theorem integral_frameGeometry_ofSameSpinTransitions {B' : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) (h : HasSameSpinTransitions B B') (f : 𝒜.LocalFamily ℝ) :
    (M.ofSameSpinTransitions h).frameGeometry.integral f = M.frameGeometry.integral f := by
  unfold OrthonormalFrameMetric.integral OrthonormalFrameMetric.frameVolumeMeasure; rfl

theorem l2NormSq_equivalentOffFiniteMetric (B' : B.EquivalentOffFinite) (M : ℝ → CompatibleMetric B) (t : ℝ) {W : Type} [NormedAddCommGroup W] (u : 𝒜.LocalFamily W) :
    (B'.metric M t).l2NormSq u = (M t).l2NormSq u := l2NormSq_ofSameSpinTransitions (M t) B'.2.1 u
theorem integralNormPowFour_equivalentOffFiniteMetric (B' : B.EquivalentOffFinite) (M : ℝ → CompatibleMetric B) (t : ℝ) {W : Type} [NormedAddCommGroup W] (u : 𝒜.LocalFamily W) :
    (B'.metric M t).integralNormPowFour u = (M t).integralNormPowFour u := integralNormPowFour_ofSameSpinTransitions (M t) B'.2.1 u
theorem integral_frameGeometry_equivalentOffFiniteMetric (B' : B.EquivalentOffFinite) (M : ℝ → CompatibleMetric B) (t : ℝ) (f : 𝒜.LocalFamily ℝ) :
    (B'.metric M t).frameGeometry.integral f = (M t).frameGeometry.integral f := integral_frameGeometry_ofSameSpinTransitions (M t) B'.2.1 f

theorem isCompatibleConnection_of_ofSameSpinTransitions {B B' : LiftedPrincipalBundle P 𝒜} (h : HasSameSpinTransitions B B') (M : CompatibleMetric B) {W : Type} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] {κ : TransitionCocycle 𝒜 W} {Γ : Fin 𝒜.numCharts → Connection W}
    (hc : κ.IsMetricConnection (M.ofSameSpinTransitions h).frameGeometry Γ) : κ.IsMetricConnection M.frameGeometry Γ := by
  refine ⟨hc.isMetricOn, fun a b => ⟨(hc.isParallel_pullback a b).contDiffOn, fun x hx i => ?_⟩⟩
  have hO : SpinGaugeMonoid.frameChange (B'.liftedTransition a b) x = SpinGaugeMonoid.frameChange (B.liftedTransition a b) x := by
    simp only [SpinGaugeMonoid.frameChange, (h a b x hx).1, (h a b x hx).2]
  have e1 : (Γ b).pullback (𝒜.transition a b) (SpinGaugeMonoid.frameChange (B'.liftedTransition a b)) x i =
      (Γ b).pullback (𝒜.transition a b) (SpinGaugeMonoid.frameChange (B.liftedTransition a b)) x i := by simp only [Connection.pullback, hO]
  have := (hc.isParallel_pullback a b).frameDeriv_add_comp_eq_comp x hx i
  show _ = κ a b x ∘L (Γ b).pullback (𝒜.transition a b) (SpinGaugeMonoid.frameChange (B.liftedTransition a b)) x i
  rw [← e1]
  exact this

theorem cutoffCotangentGaugeAlgebraPart_eq_codiffSelfDualAdjoint (M : CompatibleMetric B) (A : Fin 𝒜.numCharts → GaugePotential r s) (y : 𝒜.LocalFamily (EquationFibre r s V)) :
    ∀ a, ∀ x ∈ 𝒜.chartTarget a, cutoffCotangentGaugeAlgebraPart M A y a x =
      QuaternionicRepresentation.codiffSelfDualAdjoint (M.frame a) (A a) (fun x' => orthogonalSumMk (0 : InfinitesimalGaugeAlgebra r s) (y a x').fst) x := by
  intro a x hx
  simp only [cutoffCotangentGaugeAlgebraPart, FiniteAtlas.indicatorTarget]; rw [Set.indicator_of_mem hx]; rfl

theorem isSmoothSection_selfDualCocycle_of_sameSpinTransitions {B B' : LiftedPrincipalBundle P 𝒜} (h : HasSameSpinTransitions B B') {W : Type} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] (κ : TransitionCocycle 𝒜 W) {u : 𝒜.LocalFamily (SelfDualTensor W)} (hu : (B.selfDualCocycle κ).IsSmoothSection u) :
    (B'.selfDualCocycle κ).IsSmoothSection u :=
  ⟨hu.1, fun a b x hx => by rw [hu.2 a b x hx]; simp only [LiftedPrincipalBundle.selfDualCocycle, (h a b x hx).1]⟩

theorem linearBundleMap_isAdmissible_of_sameSpinTransitions {B B' : LiftedPrincipalBundle P 𝒜} (h : HasSameSpinTransitions B B') : ∀ {o : LinearBundleMap 𝒜 r s V}, o.IsAdmissible B → o.IsAdmissible B'
  | .smulByFunction _, ho => ho
  | .imaginaryQuaternionMul _, ho => isSmoothSection_selfDualCocycle_of_sameSpinTransitions h _ ho
  | .selfDualToScalar _, ho => isSmoothSection_selfDualCocycle_of_sameSpinTransitions h _ ho
  | .scalarToSelfDual _, ho => isSmoothSection_selfDualCocycle_of_sameSpinTransitions h _ ho
  | .couplingScale _, ho => ho
  | .blockProjection _, ho => ho

theorem operatorWord_isAdmissible_of_sameSpinTransitions {B B' : LiftedPrincipalBundle P 𝒜} (h : HasSameSpinTransitions B B') : ∀ {w : OperatorWord 𝒜 r s V}, w.IsAdmissible B → w.IsAdmissible B'
  | .field, _ => trivial
  | .constant _, _ => trivial
  | .applyMap _ _, hw => ⟨linearBundleMap_isAdmissible_of_sameSpinTransitions h hw.1, operatorWord_isAdmissible_of_sameSpinTransitions h hw.2⟩
  | .momentMap _ _, hw => ⟨operatorWord_isAdmissible_of_sameSpinTransitions h hw.1, operatorWord_isAdmissible_of_sameSpinTransitions h hw.2⟩
  | .action _ _, hw => ⟨operatorWord_isAdmissible_of_sameSpinTransitions h hw.1, operatorWord_isAdmissible_of_sameSpinTransitions h hw.2⟩

theorem thickening_isAdmissible_of_sameSpinTransitions {B B' : LiftedPrincipalBundle P 𝒜} (h : HasSameSpinTransitions B B') {p : ThickeningChoice 𝒜 r s V} (hp : p.IsAdmissible B) : p.IsAdmissible B' :=
  ⟨hp.1, fun i => operatorWord_isAdmissible_of_sameSpinTransitions h (hp.2.1 i), hp.2.2⟩

theorem codiffSelfDualAdjoint_zero (e : Frame) (A : GaugePotential r s) (x : RealFourSpace) :
    QuaternionicRepresentation.codiffSelfDualAdjoint e A (fun _ => (0 : OrthogonalSum (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s)))) x = 0 := by
  simp [QuaternionicRepresentation.codiffSelfDualAdjoint, firstOrderOperator_zero]

theorem integralNormPowFour_le_of_chiralOperator_eq [Fact DeformationOperatorGlobalProperties] [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] (hP : P.IsQuaternionicUnitary) (M : CompatibleMetric B) (B' : LiftedPrincipalBundle P 𝒜)
    (hs : HasSameSpinTransitions B B') {A : Fin 𝒜.numCharts → GaugePotential r s} (hA : (M.ofSameSpinTransitions hs).IsConnection A) {h : 𝒜.LocalFamily V}
    (hh : B'.positiveActionCocycle.IsSmoothSection h) {w : 𝒜.LocalFamily V} (hw : 𝒜.EqOnTargets w fun a => P.chiralOperator (M.frame a) (A a) (h a))
    {Cc Cs : ℝ}
    (hCov : ∀ u, B'.positiveFieldCocycle.IsSmoothSection u → M.l2NormSq (M.localCovariantDeriv A u) ≤ M.l2NormSq (M.localDeformationOperator A u) + Cc * M.l2NormSq u)
    (hSob : ∀ u, B'.positiveFieldCocycle.IsSmoothSection u → M.integralNormPowFour u ≤ Cs * (M.l2NormSq u + M.l2NormSq (M.localCovariantDeriv A u)) ^ 2) :
    M.integralNormPowFour h ≤ |Cs| * ((1 + |Cc|) * M.l2NormSq h + M.l2NormSq w) ^ 2 := by
  have hG := integralProperties M.frameGeometry
  have hD := (Fact.out : DeformationOperatorGlobalProperties) r s V X P 𝒜 B' (M.ofSameSpinTransitions hs) hP
  set u1 : 𝒜.LocalFamily (DeformationDomainFiber r s V) := fun a x => orthogonalSumMk (h a x) (0 : OrthogonalSum (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s))) with hu1
  have hu : B'.positiveFieldCocycle.IsSmoothSection u1 :=
    (hD.2.2.2.2.1 u1).2 ⟨hh, (smoothSectionCalculus M.frameGeometry B'.adjointCocycle B'.adjointCocycle).isSmoothSection_zero, (smoothSectionCalculus M.frameGeometry (B'.selfDualCocycle B'.adjointCocycle) (B'.selfDualCocycle B'.adjointCocycle)).isSmoothSection_zero⟩
  have e1 : M.l2NormSq u1 = M.l2NormSq h := l2NormSq_congr_norm M fun a x _ => norm_orthogonalSumMk_left (h a x)
  have e4 : M.integralNormPowFour u1 = M.integralNormPowFour h := hG.integral_congr fun a x _ => by
    show ‖orthogonalSumMk (h a x) (0 : OrthogonalSum (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s)))‖ ^ 4 = ‖h a x‖ ^ 4
    rw [norm_orthogonalSumMk_left]
  have e2 : M.l2NormSq (M.localDeformationOperator A u1) = M.l2NormSq w := l2NormSq_congr_norm M fun a x hx => by
    have hw' : w a x = P.chiralOperator (M.frame a) (A a) (h a) x := hw a hx
    rw [hw']
    show ‖orthogonalSumMk (P.chiralOperator (M.frame a) (A a) (fun y => (u1 a y).fst) x) (QuaternionicRepresentation.codiffSelfDualAdjoint (M.frame a) (A a) (fun y => (u1 a y).snd) x)‖ = _
    simp only [hu1, orthogonalSumMk_fst, orthogonalSumMk_snd]
    rw [codiffSelfDualAdjoint_zero, norm_orthogonalSumMk_left]
  have hS := hSob u1 hu
  rw [e1, e4] at hS
  have hCov := hCov u1 hu
  rw [e1, e2] at hCov
  have hn := l2NormSq_nonneg M h
  have hc0 := l2NormSq_nonneg M (M.localCovariantDeriv A u1)
  have hw0 := l2NormSq_nonneg M w
  have h1 : M.l2NormSq h + M.l2NormSq (M.localCovariantDeriv A u1) ≤ (1 + |Cc|) * M.l2NormSq h + M.l2NormSq w := by
    have : Cc * M.l2NormSq h ≤ |Cc| * M.l2NormSq h := mul_le_mul_of_nonneg_right (le_abs_self Cc) hn
    linarith
  have h2 : (M.l2NormSq h + M.l2NormSq (M.localCovariantDeriv A u1)) ^ 2 ≤ ((1 + |Cc|) * M.l2NormSq h + M.l2NormSq w) ^ 2 :=
    pow_le_pow_left₀ (by linarith) h1 2
  have h3 : Cs * (M.l2NormSq h + M.l2NormSq (M.localCovariantDeriv A u1)) ^ 2 ≤ |Cs| * (M.l2NormSq h + M.l2NormSq (M.localCovariantDeriv A u1)) ^ 2 :=
    mul_le_mul_of_nonneg_right (le_abs_self Cs) (sq_nonneg _)
  have h4 := mul_le_mul_of_nonneg_left h2 (abs_nonneg Cs)
  linarith

end CokernelEstimates
end MonopoleEquations
