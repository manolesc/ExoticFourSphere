import MonopoleEquations.ThinTubeGluing.LocalGaugeMonotonicity
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace TubeModelComparison

def smoothCutoff (R t : ℝ) : ℝ := Real.smoothTransition (4 * t - 4 * R - 10)

theorem contDiff_smoothCutoff (R : ℝ) : ContDiff ℝ ∞ (smoothCutoff R) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const |>.sub contDiff_const)

theorem smoothCutoff_eq_zero_of_le {R t : ℝ} (h : t ≤ R + 5 / 2) : smoothCutoff R t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem smoothCutoff_eq_one_of_le {R t : ℝ} (h : R + 11 / 4 ≤ t) : smoothCutoff R t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem deriv_smoothCutoff_eq_zero_of_lt {R t : ℝ} (h : R + 11 / 4 < t) : deriv (smoothCutoff R) t = 0 := by
  have : smoothCutoff R =ᶠ[𝓝 t] fun _ => 1 := by
    filter_upwards [lt_mem_nhds h] with u hu
    exact smoothCutoff_eq_one_of_le hu.le
  rw [this.deriv_eq]; simp

theorem exists_abs_deriv_smoothCutoff_le (R : ℝ) : ∃ D, 0 ≤ D ∧ ∀ t, |deriv (smoothCutoff R) t| ≤ D := by
  have hc : Continuous (deriv (smoothCutoff R)) := (contDiff_smoothCutoff R).continuous_deriv (by simp)
  obtain ⟨D, hD⟩ := (isCompact_Icc (a := R + 5 / 2) (b := R + 11 / 4)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max D 0, le_max_right _ _, fun t => ?_⟩
  by_cases h1 : t < R + 5 / 2
  · have : smoothCutoff R =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [gt_mem_nhds h1] with u hu
      exact smoothCutoff_eq_zero_of_le hu.le
    rw [this.deriv_eq]; simp
  by_cases h2 : R + 11 / 4 < t
  · rw [deriv_smoothCutoff_eq_zero_of_lt h2]; simp
  · exact (by simpa [Real.norm_eq_abs] using hD t ⟨not_lt.1 h1, not_lt.1 h2⟩ : |deriv (smoothCutoff R) t| ≤ D).trans
      (le_max_left _ _)

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X]
  [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜} {Ω : Set X} {L : DeckLattice} {ρ : ℝ}

theorem smoothCutoff_comp_radius_spec [Fact TubeChartRadiusProperties] {S : ConformalStructureData B} (T : TubeCoveringChart S.metric Ω L ρ) (hd : B.HasDiagonalTransitions) {R : ℝ} (hR : 0 ≤ R)
    (hρ : R + 11 / 4 < ρ) :
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (smoothCutoff R ∘ T.radius) ∧ tsupport (smoothCutoff R ∘ T.radius) ⊆ T.farZone (R + 2) ∧
    ∀ a, ∀ x ∈ 𝒜.chartTarget a, ‖covariantDeriv (S.metric.frame a) (0 : Connection ℝ) (𝒜.localize (smoothCutoff R ∘ T.radius) a) x‖ ≤
      |deriv (smoothCutoff R) (T.radius ((𝒜.chart a).symm x))| := by
  have hTop := (Fact.out : TubeChartRadiusProperties) X 𝒜 B S.metric Ω L ρ T hd
  have hs : Continuous T.radius := hTop.2.2.1
  obtain ⟨h1, h2⟩ := hTop.2.2.2.2.2.2 (smoothCutoff R) (R + 11 / 4) 0 (contDiff_smoothCutoff R) hρ
    (fun t ht => by rw [smoothCutoff_eq_zero_of_le (by linarith), smoothCutoff_eq_zero_of_le (by linarith)])
    (fun t ht => by rw [smoothCutoff_eq_one_of_le ht, smoothCutoff_eq_one_of_le le_rfl])
  refine ⟨h1, ?_, h2⟩
  have hsub : Function.support (smoothCutoff R ∘ T.radius) ⊆ {p | R + 5 / 2 ≤ T.radius p} := by
    intro p hp
    by_contra h
    exact hp (smoothCutoff_eq_zero_of_le (not_le.1 h).le)
  refine (closure_minimal hsub (isClosed_le continuous_const hs)).trans fun p hp => ?_
  show R + 2 < T.radius p
  have : R + 5 / 2 ≤ T.radius p := hp
  linarith

theorem configCocycle_isValid : B.configCocycle.IsOrthogonalCocycle := ((@Fact.out BundleCocyclesOrthogonal inferInstance) X 𝒜 2 2 RepresentationSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_valid B).1

theorem isContinuous_norm_sq_of_isSmoothSection {G : OrthonormalFrameMetric 𝒜} {ψ : 𝒜.LocalFamily FieldSpace} (hψ : B.configCocycle.IsSmoothSection ψ) : 𝒜.IsContinuous fun a x => ‖ψ a x‖ ^ 2 :=
  (((@Fact.out HasSmoothSectionCalculus inferInstance) G B.configCocycle B.configCocycle).isSmooth_norm_sq configCocycle_isValid hψ).2.1

theorem eq_zero_of_eq_zero_inside_radius [Fact TubeChartRadiusProperties] {S : ConformalStructureData B} (T : TubeCoveringChart S.metric Ω L ρ) (hd : B.HasDiagonalTransitions) {R KA : ℝ} (hR : 0 ≤ R)
    (hρ : R + 11 / 4 < ρ) {ψ : 𝒜.LocalFamily FieldSpace} (hψ : B.configCocycle.IsSmoothSection ψ)
    (hLA : ∀ χ : X → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χ → tsupport χ ⊆ T.farZone (R + 2) →
      S.weightedIntegral (fun p => χ p ^ 2) (fun a x => ‖ψ a x‖ ^ 2) ≤
        KA * S.metric.frameGeometry.integral fun a x => ‖covariantDeriv (S.metric.frame a) (0 : Connection ℝ) (𝒜.localize χ a) x‖ ^ 2 * ‖(ψ a x).snd‖ ^ 2)
    (hcore : ∀ a, ∀ x ∈ 𝒜.chartTarget a, T.radius ((𝒜.chart a).symm x) < R + 3 → ψ a x = 0) :
    ∀ a, ∀ x ∈ 𝒜.chartTarget a, ψ a x = 0 := by
  obtain ⟨hsm, hsupp, hcov⟩ := smoothCutoff_comp_radius_spec T hd hR hρ
  have h0 : S.metric.frameGeometry.integral (fun a x => ‖covariantDeriv (S.metric.frame a) (0 : Connection ℝ) (𝒜.localize (smoothCutoff R ∘ T.radius) a) x‖ ^ 2 *
      ‖(ψ a x).snd‖ ^ 2) = 0 := integral_eq_zero_of_forall_eq_zero _ fun a x hx => by
    by_cases hs : T.radius ((𝒜.chart a).symm x) < R + 3
    · rw [hcore a x hx hs]; simp
    · have h := hcov a x hx
      rw [deriv_smoothCutoff_eq_zero_of_lt (by linarith [not_lt.1 hs]), abs_zero] at h
      rw [norm_le_zero_iff.1 h]; simp
  have hI := hLA _ hsm hsupp
  rw [h0, mul_zero] at hI
  have hcχ : 𝒜.IsContinuous (𝒜.localize fun p => (smoothCutoff R ∘ T.radius) p ^ 2) :=
    (finiteAtlas_chartProperties 𝒜).continuous_localize (hsm.continuous.pow 2)
  have hz := (orthonormalFrameMetric_measureProperties S.metric.frameGeometry).eq_zero_of_integral_nonpos (isContinuous_mul hcχ (isContinuous_norm_sq_of_isSmoothSection (G := S.metric.frameGeometry) hψ))
    (fun a x _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) hI
  intro a x hx
  by_cases hs : T.radius ((𝒜.chart a).symm x) < R + 3
  · exact hcore a x hx hs
  · have h1 := hz a x hx
    have hχ1 : 𝒜.localize (fun p => (smoothCutoff R ∘ T.radius) p ^ 2) a x = 1 := by
      simp only [FiniteAtlas.localize, Function.comp_apply]
      rw [smoothCutoff_eq_one_of_le (by linarith [not_lt.1 hs])]; norm_num
    rw [hχ1, one_mul] at h1
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1)

end

end TubeModelComparison
end MonopoleEquations
