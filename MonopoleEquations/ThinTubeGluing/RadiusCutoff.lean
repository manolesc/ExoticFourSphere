import MonopoleEquations.ThinTubeGluing.TubeRadiusDepthBounds
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace CutoffEnergyEstimate

def smoothStepProfile (RN t : ℝ) : ℝ := Real.smoothTransition (t - RN)

theorem smoothStepProfile_eq_zero_of_le {RN t : ℝ} (h : t ≤ RN) : smoothStepProfile RN t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem smoothStepProfile_eq_one_of_add_one_le {RN t : ℝ} (h : RN + 1 ≤ t) : smoothStepProfile RN t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem smoothStepProfile_nonneg (RN t : ℝ) : 0 ≤ smoothStepProfile RN t := Real.smoothTransition.nonneg _

theorem smoothStepProfile_le_one (RN t : ℝ) : smoothStepProfile RN t ≤ 1 := Real.smoothTransition.le_one _

theorem contDiff_smoothStepProfile (RN : ℝ) : ContDiff ℝ ∞ (smoothStepProfile RN) :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

theorem lt_of_smoothStepProfile_ne_zero {RN t : ℝ} (h : smoothStepProfile RN t ≠ 0) : RN < t := by
  by_contra hc
  push Not at hc
  exact h (smoothStepProfile_eq_zero_of_le hc)

theorem deriv_smoothTransition_eq_zero_of_not_mem_Icc {t : ℝ} (ht : t ∉ Icc (0 : ℝ) 1) : deriv Real.smoothTransition t = 0 := by
  rcases not_and_or.mp ht with h | h
  · push Not at h
    have : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds h] with y hy
      exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
    rw [this.deriv_eq]; simp
  · push Not at h
    have : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
      filter_upwards [Ioi_mem_nhds h] with y hy
      exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
    rw [this.deriv_eq]; simp

theorem exists_abs_deriv_smoothTransition_le : ∃ c, 0 ≤ c ∧ ∀ t, |deriv Real.smoothTransition t| ≤ c := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨c, hc⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max c 0, le_max_right _ _, fun t => ?_⟩
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · exact (hc t ht).trans (le_max_left _ _)
  · rw [deriv_smoothTransition_eq_zero_of_not_mem_Icc ht]; simp

theorem deriv_smoothStepProfile (RN t : ℝ) : deriv (smoothStepProfile RN) t = deriv Real.smoothTransition (t - RN) := by
  unfold smoothStepProfile; exact deriv_comp_sub_const (f := Real.smoothTransition) RN t

theorem isApproxParallelComplexStructureAt_mono {e : Frame} {f : RealFourSpace → ℝ} {ε ε' : ℝ} {x : RealFourSpace} (h : e.IsApproxParallelComplexStructureAt f ε x) (hε : ε ≤ ε') :
    e.IsApproxParallelComplexStructureAt f ε' x :=
  ⟨h.1.trans hε, h.2.1.trans hε, h.2.2.trans hε⟩

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}

theorem chartBounded_mono {S : ConformalStructureData B} {Ω : Set X} {p : X} {Q : IsometricBallChart S.metric.frameGeometry Ω p} {C C' : ℝ}
    (h : S.ChartBounded Q C) (hC : C ≤ C') : S.ChartBounded Q C' :=
  ⟨fun x hx => ⟨(h.1 x hx).1.trans hC, fun j hj => ((h.1 x hx).2 j hj).trans hC⟩,
    fun x hx j hj => (h.2.1 x hx j hj).trans hC, fun x hx j hj => (h.2.2 x hx j hj).trans hC⟩

variable [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X]
  {S : ConformalStructureData B} {Ω : Set X} {C R θ : ℝ} {L : DeckLattice} {ρ : ℝ} {T : TubeCoveringChart S.metric Ω L ρ}
  {ζ : X → ℝ} {W ε v : ℝ}

def radiusCutoff (T : TubeCoveringChart S.metric Ω L ρ) (RN : ℝ) : X → ℝ := smoothStepProfile RN ∘ T.radius

theorem contMDiff_radiusCutoff_and_norm_covariantDeriv_le [Fact TubeChartRadiusProperties] (hd : B.HasDiagonalTransitions) {RN : ℝ} (hRN : 4 ≤ RN) (hρ : RN + 1 < ρ) :
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (radiusCutoff T RN) ∧ ∀ a, ∀ x ∈ 𝒜.chartTarget a,
      ‖covariantDeriv (S.metric.frame a) (0 : Connection ℝ) (𝒜.localize (radiusCutoff T RN) a) x‖ ≤ |deriv (smoothStepProfile RN) (T.radius ((𝒜.chart a).symm x))| := by
  have h := ((Fact.out : TubeChartRadiusProperties) X 𝒜 B S.metric Ω L ρ T hd).2.2.2.2.2.2 (smoothStepProfile RN) (RN + 1) 0
    (contDiff_smoothStepProfile RN) hρ
    (fun t ht => by rw [smoothStepProfile_eq_zero_of_le (by linarith), smoothStepProfile_eq_zero_of_le (by linarith)])
    (fun t ht => by rw [smoothStepProfile_eq_one_of_add_one_le ht, smoothStepProfile_eq_one_of_add_one_le le_rfl])
  exact h

theorem continuous_radius [Fact TubeChartRadiusProperties] (hd : B.HasDiagonalTransitions) : Continuous T.radius :=
  ((Fact.out : TubeChartRadiusProperties) X 𝒜 B S.metric Ω L ρ T hd).2.2.1

theorem tsupport_radiusCutoff_subset_setOf_le_radius [Fact TubeChartRadiusProperties] (hd : B.HasDiagonalTransitions) (RN : ℝ) :
    tsupport (radiusCutoff T RN) ⊆ {p | RN ≤ T.radius p} := by
  refine closure_minimal (fun p hp => ?_) (isClosed_le continuous_const (continuous_radius hd))
  exact le_of_lt (lt_of_smoothStepProfile_ne_zero hp)

theorem tsupport_radiusCutoff_subset_tsupport [Fact TubeChartRadiusProperties] (h : IsThinTubeEnd S Ω C R θ L ρ T ζ W ε v) {RN : ℝ} (hRN : 4 ≤ RN) :
    tsupport (radiusCutoff T RN) ⊆ tsupport ζ := fun p hp => by
  have := tsupport_radiusCutoff_subset_setOf_le_radius (T := T) h.quantitativeControl.qualitative.hasDiagonalTransitions RN hp
  exact subset_tsupport _
    (by simp [Function.mem_support, tubeCutoff_eq_one_of_four_le_radius h p (by simp at this; linarith)])

theorem tsupport_radiusCutoff_subset [Fact TubeChartRadiusProperties] (h : IsThinTubeEnd S Ω C R θ L ρ T ζ W ε v) {RN : ℝ} (hRN : 4 ≤ RN) :
    tsupport (radiusCutoff T RN) ⊆ Ω := fun p hp => by
  have := tsupport_radiusCutoff_subset_setOf_le_radius (T := T) h.quantitativeControl.qualitative.hasDiagonalTransitions RN hp
  exact mem_of_one_lt_radius h p (by simp at this; linarith)

theorem radiusCutoff_eq_one_of_neg_two_le_depth (h : IsThinTubeEnd S Ω C R θ L ρ T ζ W ε v) {RN : ℝ} (hs : RN + 2 ≤ 1 / θ) (p : X)
    (hτ : -2 ≤ S.depth p) : radiusCutoff T RN p = 1 := by
  have := inv_lt_radius_of_neg_four_lt_depth h p (by linarith)
  exact smoothStepProfile_eq_one_of_add_one_le (by linarith)

theorem quantitativeControl_radiusCutoff [Fact TubeChartRadiusProperties] (h : IsThinTubeEnd S Ω C R θ L ρ T ζ W ε v) {RN C' ε' v' : ℝ} (hRN : 4 ≤ RN)
    (hρ : RN + 1 < ρ) (hs : RN + 2 ≤ 1 / θ) (hC : C ≤ C')
    (hc : ∀ t, |deriv Real.smoothTransition t| ≤ C')
    (hε : ε ≤ ε') (hv : (S.metric.frameGeometry.frameVolumeMeasure {p | radiusCutoff T RN p ≠ 1}).toReal ≤ v') :
    S.QuantitativeControl Ω {p | S.depth p ≤ R} (radiusCutoff T RN) C' R W ε' v' := by
  have hd := h.quantitativeControl.qualitative.hasDiagonalTransitions
  obtain ⟨hsm, hgr⟩ := contMDiff_radiusCutoff_and_norm_covariantDeriv_le (S := S) (T := T) hd hRN hρ
  refine ⟨h.quantitativeControl.qualitative, h.quantitativeControl.sublevel_subset, hsm, fun p => ⟨smoothStepProfile_nonneg _ _, smoothStepProfile_le_one _ _⟩, fun p hp => ?_,
    radiusCutoff_eq_one_of_neg_two_le_depth h hs, fun a x hx => ?_, h.quantitativeControl.norm_deriv_depth_le_one, fun a x hx => ?_, hv, h.quantitativeControl.volume_le.trans hC,
    fun p hp => ?_⟩
  · exact h.quantitativeControl.seedCutoff_eventuallyEq_one p (tsupport_radiusCutoff_subset_tsupport h hRN hp)
  · refine (hgr a x hx.1).trans ?_
    rw [deriv_smoothStepProfile]; exact hc _
  · exact isApproxParallelComplexStructureAt_mono (h.quantitativeControl.approx_logPotential_on_support a x ⟨hx.1, tsupport_radiusCutoff_subset_tsupport h hRN hx.2.1, hx.2.2⟩) hε
  · obtain ⟨Q, hQ, hQ'⟩ := h.quantitativeControl.exists_boundedChart p hp
    exact ⟨Q, chartBounded_mono hQ hC, hQ'⟩

end
end CutoffEnergyEstimate
end MonopoleEquations
