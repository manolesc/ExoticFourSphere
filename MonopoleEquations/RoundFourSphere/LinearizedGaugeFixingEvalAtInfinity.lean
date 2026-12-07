import MonopoleEquations.RoundFourSphere.ZeroRepresentationQuaternionicUnitary
import MonopoleEquations.RoundFourSphere.GaugeFixingFiniteIndex
open scoped Topology ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace LinearizedGaugeFixing

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {r s : ℕ}

theorem mem_chartTarget (T : InversionChartPair X) (a : Fin T.toFiniteAtlas.numCharts) (x : RealFourSpace) : x ∈ T.toFiniteAtlas.chartTarget a :=
  (Set.eq_univ_iff_forall.1 (T.chart_target_eq_univ a)) x

theorem mem_overlap_of_ne_zero (T : InversionChartPair X) (x : RealFourSpace) (hx : x ≠ 0) : x ∈ T.toFiniteAtlas.overlap T.infinityChartIndex T.originChartIndex :=
  ⟨mem_chartTarget T _ x, (T.symm_mem_source_iff_ne_zero 1 0 (by decide) x).2 hx⟩

theorem forall_chartIndex_of_two_charts (T : InversionChartPair X) {p : Fin T.toFiniteAtlas.numCharts → Prop} (h0 : p T.originChartIndex) (h1 : p T.infinityChartIndex)
    (a : Fin T.toFiniteAtlas.numCharts) : p a := by
  obtain ⟨a, ha⟩ := a
  change a < 2 at ha
  interval_cases a
  exacts [h0, h1]

theorem add_eq_self_of_eq_zero (v : TwoChartConnection r s) (u : Fin 2 → GaugePotential r s) (hu : u = 0) : v.addRoundOneForm u = v := by
  subst hu; cases v; simp [TwoChartConnection.addRoundOneForm]

theorem adjointCocycle_isValid [Fact BundleCocyclesOrthogonal] {T : InversionChartPair X} {v : TwoChartConnection r s} (Γ : AntiSelfDualGaugeSystem v T) : Γ.bundleData.bundle.adjointCocycle.IsOrthogonalCocycle :=
  ((Fact.out : BundleCocyclesOrthogonal) X T.toFiniteAtlas r s ZeroDimensionalInnerProductSpace (zeroRepresentation r s) (zeroRepresentation_isQuaternionicUnitary r s) Γ.bundleData.bundle).2.2.1

theorem smooth_equation_zero_eq_zero [Fact ClutchedBundleFlatCorrespondence] {T : InversionChartPair X} {v : TwoChartConnection r s} (hv : v.IsSmoothAntiSelfDual) (Γ : AntiSelfDualGaugeSystem v T) :
    Γ.scaledSystem.constantTerm 0 = 0 := by
  have hF : ∀ y, selfDualFieldStrength Frame.stereographicSphere (v.roundPotentials 0) y = 0 := by
    have := ((((Fact.out : ClutchedBundleFlatCorrespondence) r s ZeroDimensionalInnerProductSpace (zeroRepresentation r s) 0 (zeroRepresentation_isQuaternionicUnitary r s) X T v hv).2.2.2 Γ.bundleData).2.2.2.2.2.2.1
      0 (zero_mem _)).2
    have hv' : (v.addRoundOneForm (0 : Fin 2 → GaugePotential r s)).IsSmoothAntiSelfDual := by rw [add_eq_self_of_eq_zero v 0 rfl]; exact hv
    intro y
    have h := (this.1 hv') y
    simp only [Pi.zero_apply, add_zero] at h
    exact h
  have h0 : ∀ x, (Γ.scaledSystem.constantTerm 0).1 T.originChartIndex x = 0 := by
    intro x
    rw [Γ.isGeodesic.constantTerm_apply 0 T.originChartIndex x (mem_chartTarget T _ x), Γ.metric_eq, Γ.referencePotential_eq, Γ.perturbation_eq_zero, Γ.bundleData.frame_eq_stereographicSphere]
    simp only [Pi.zero_apply, sub_zero]
    rw [hF x]; simp
  have hsec := (Γ.scaledSystem.constantTerm 0).2.1
  have h1' : ∀ x, x ≠ 0 → (Γ.scaledSystem.constantTerm 0).1 T.infinityChartIndex x = 0 := fun x hx => by
    rw [hsec.2 T.infinityChartIndex T.originChartIndex x (mem_overlap_of_ne_zero T x hx), h0, map_zero]
  have hc : Continuous ((Γ.scaledSystem.constantTerm 0).1 T.infinityChartIndex) := by
    have := hsec.1 T.infinityChartIndex
    rw [show T.toFiniteAtlas.chartTarget T.infinityChartIndex = univ from eq_univ_of_forall (mem_chartTarget T _)] at this
    exact (contDiffOn_univ.1 this).continuous
  have h1 : (Γ.scaledSystem.constantTerm 0).1 T.infinityChartIndex = fun _ => 0 :=
    Continuous.ext_on (dense_compl_singleton 0) hc continuous_const fun x hx => h1' x hx
  apply Subtype.ext; funext a x
  refine forall_chartIndex_of_two_charts T (p := fun a => (Γ.scaledSystem.constantTerm 0).1 a x = (0 : Γ.bundleData.bundle.equationCocycle.smoothSections).1 a x) ?_ ?_ a
  · exact h0 x
  · exact congrFun h1 x

theorem evalAtInfinity_toCompletedLevel [Fact BundleCocyclesOrthogonal] [Fact PointEvaluationProperties] {T : InversionChartPair X} {v : TwoChartConnection r s} (Γ : AntiSelfDualGaugeSystem v T)
    (ζ : Γ.bundleData.bundle.adjointCocycle.smoothSections) : Γ.evalAtInfinity (Γ.scaledSystem.infinitesimalScale.toCompletedLevel (7 + 2) ζ) = ζ.1 T.infinityChartIndex 0 :=
  ((Fact.out : PointEvaluationProperties) X T.toFiniteAtlas (InfinitesimalGaugeAlgebra r s) Γ.bundleData.bundle.adjointCocycle (adjointCocycle_isValid Γ) Γ.scaledSystem.infinitesimalScale Γ.isGeodesic.infinitesimalScale_isEquivalent (7 + 2)
    (by norm_num)).1 T.infinityChartIndex 0 (mem_chartTarget T _ 0) ζ

theorem eq_zero_of_parallel_of_evalAtInfinity_eq_zero [Fact ClutchedBundleFlatCorrespondence] [Fact BundleCocyclesOrthogonal] [Fact GeometricSystemCorrespondence] [Fact HasSmoothOperations] [Fact ParallelSectionProperties]
    {T : InversionChartPair X} {v : TwoChartConnection r s} (hv : v.IsSmoothAntiSelfDual) (Γ : AntiSelfDualGaugeSystem v T) (u : Γ.bundleData.bundle.adjointCocycle.smoothSections)
    (hd : Γ.scaledSystem.infinitesimalAction 0 0 u = 0) (h0 : u.1 T.infinityChartIndex 0 = 0) : u = 0 := by
  have : ConnectedSpace X := ((Fact.out : ClutchedBundleFlatCorrespondence) r s ZeroDimensionalInnerProductSpace (zeroRepresentation r s) 0 (zeroRepresentation_isQuaternionicUnitary r s) X T v hv).2.1
  have hpot : Γ.bundleData.metric.IsConnection v.roundPotentials := by
    have := Γ.deformationPath.isConnection_referencePotential 0
    rw [Γ.metric_eq, Γ.referencePotential_eq] at this
    exact this
  have hcn : Γ.bundleData.bundle.adjointCocycle.IsMetricConnection Γ.bundleData.metric.frameGeometry fun a => adjointConnection (v.roundPotentials a) :=
    ((Fact.out (p := HasSmoothOperations)) Γ.bundleData.metric 0 (zeroRepresentation_isQuaternionicUnitary r s) : Γ.bundleData.metric.HasSmoothGaugeOperations 0).adjointConnection_isMetricConnection hpot
  have hdict := ((Fact.out : GeometricSystemCorrespondence) X T.toFiniteAtlas r s ZeroDimensionalInnerProductSpace (zeroRepresentation r s) (zeroRepresentation_isQuaternionicUnitary r s) Γ.bundleData.bundle Γ.deformationPath Γ.scaledSystem Γ.isGeodesic
    0).2.2.2.2.2.2
  have hA : (Γ.deformationPath.configuration 0 (0 : Γ.bundleData.bundle.configCocycle.smoothSections).1).potential = v.roundPotentials := by
    funext a x; simp [DeformationPath.configuration, Γ.referencePotential_eq]
  have hcov : ∀ a, ∀ x ∈ T.toFiniteAtlas.chartTarget a, covariantDeriv (Γ.bundleData.metric.frame a) (adjointConnection (v.roundPotentials a)) (u.1 a) x = 0 := by
    intro a x hx
    have h := (hdict 0 a x hx).2.2 u
    rw [hd, hA, Γ.metric_eq] at h
    have h' := congrArg WithLp.fst h
    simp [QuaternionicRepresentation.infinitesimalGaugeAction] at h'
    exact h'
  obtain ⟨c, hc⟩ := ((Fact.out (p := ParallelSectionProperties)) Γ.bundleData.metric.frameGeometry Γ.bundleData.bundle.adjointCocycle (fun a => adjointConnection (v.roundPotentials a))
    (adjointCocycle_isValid Γ) hcn).2 u.1 u.2.1 hcov |>.1
  have hc0 : c = 0 := by rw [← hc T.infinityChartIndex 0 (mem_chartTarget T _ 0), h0, norm_zero]
  apply Subtype.ext; funext a x
  exact norm_eq_zero.1 ((hc a x (mem_chartTarget T _ x)).trans hc0)

def smoothSectionEval {𝒜 : FiniteAtlas X} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (κ : TransitionCocycle 𝒜 W)
    (a : Fin 𝒜.numCharts) (x : RealFourSpace) : κ.smoothSections →ₗ[ℝ] W where
  toFun ζ := ζ.1 a x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem surjective_pointEvaluation_infinity [Fact BundleCocyclesOrthogonal] [Fact ExtensionByZeroProperties] {T : InversionChartPair X} {v : TwoChartConnection r s} (Γ : AntiSelfDualGaugeSystem v T) :
    Function.Surjective (smoothSectionEval Γ.bundleData.bundle.adjointCocycle T.infinityChartIndex 0) := by
  intro c
  let b : ContDiffBump (0 : RealFourSpace) := ⟨1, 2, one_pos, one_lt_two⟩
  let f : RealFourSpace → InfinitesimalGaugeAlgebra r s := fun x => b x • c
  have hf : ContDiff ℝ ∞ f := b.contDiff.smul contDiff_const
  have hsupp : tsupport f ⊆ Metric.closedBall 0 2 :=
    (tsupport_smul_subset_left _ _).trans b.tsupport_eq.subset
  obtain ⟨h1, h2⟩ := ((Fact.out : ExtensionByZeroProperties) X T.toFiniteAtlas (InfinitesimalGaugeAlgebra r s) Γ.bundleData.bundle.adjointCocycle (adjointCocycle_isValid Γ) T.infinityChartIndex
    (Metric.closedBall 0 2) (isCompact_closedBall _ _) (fun x _ => mem_chartTarget T _ x)).1 f hf hsupp
  refine ⟨⟨_, h1⟩, ?_⟩
  show Γ.bundleData.bundle.adjointCocycle.extendByZero T.infinityChartIndex f T.infinityChartIndex 0 = c
  rw [h2 0 (mem_chartTarget T _ 0)]
  simp [f, b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)]

end LinearizedGaugeFixing
end MonopoleEquations
