import MonopoleEquations.ThinTubeGluing.LocalizedCurrentContinuity
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Filter Set
noncomputable section
namespace MonopoleEquations
namespace LocalizedCurrentCoercivity
open PlanarFieldEquations DeckPeriodicTubeSolutions

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}

theorem isSmoothSection_covariantDeriv_localize (S : ConformalStructureData B) (χ : X → ℝ) (hχ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χ) :
    ((TransitionCocycle.trivial 𝒜 ℝ).cotangentTensor S.metric.frameGeometry).IsSmoothSection fun a => covariantDeriv (S.metric.frame a) (0 : Connection ℝ) (𝒜.localize χ a) := by
  have hA : 𝒜.IsAdmissible := (Fact.out (p := AtlasPropertiesHold)) 𝒜
  have hC := (Fact.out (p := HasMetricConnectionCalculus)) S.metric.frameGeometry
  have hCo : TransitionCocycle.SmoothSectionCalculus S.metric.frameGeometry (TransitionCocycle.trivial 𝒜 ℝ) (TransitionCocycle.trivial 𝒜 ℝ) := (Fact.out (p := HasSmoothSectionCalculus)) S.metric.frameGeometry _ _
  have hconn : TransitionCocycle.MetricConnectionCalculus S.metric.frameGeometry (TransitionCocycle.trivial 𝒜 ℝ) 0 (TransitionCocycle.trivial 𝒜 ℝ) 0 :=
    hC.2.2 (TransitionCocycle.trivial 𝒜 ℝ) 0 (TransitionCocycle.trivial 𝒜 ℝ) 0 hCo.trivial_isOrthogonalCocycle hC.2.1
  exact hconn.isSmoothSection_covariantDeriv (hCo.trivial_isSmoothSection_iff.2 ⟨hA.isSmooth_localize hχ, hA.isCompatible_localize χ⟩)

theorem isContinuous_normSq_covariantDeriv_mul_normSq_matter (S : ConformalStructureData B) (O : Set X) (hO : IsOpen O) (v : 𝒜.LocalFamily FieldSpace) (hv : B.configCocycle.IsSmoothSectionOn O v) (χ : X → ℝ)
    (hχ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χ) (hχO : tsupport χ ⊆ O) :
    𝒜.IsContinuous fun a x => ‖covariantDeriv (S.metric.frame a) (0 : Connection ℝ) (𝒜.localize χ a) x‖ ^ 2 * ‖(v a x).snd‖ ^ 2 := by
  have hA : 𝒜.IsAdmissible := (Fact.out (p := AtlasPropertiesHold)) 𝒜
  have hCo : TransitionCocycle.SmoothSectionCalculus S.metric.frameGeometry (TransitionCocycle.trivial 𝒜 ℝ) (TransitionCocycle.trivial 𝒜 ℝ) := (Fact.out (p := HasSmoothSectionCalculus)) S.metric.frameGeometry _ _
  have hcov := isSmoothSection_covariantDeriv_localize S χ hχ
  refine ⟨fun a b x hx => ?_, fun a => ?_⟩
  · beta_reduce
    have hn : ‖covariantDeriv (S.metric.frame a) (0 : Connection ℝ) (𝒜.localize χ a) x‖ =
        ‖covariantDeriv (S.metric.frame b) (0 : Connection ℝ) (𝒜.localize χ b) (𝒜.transition a b x)‖ := by
      have h1 := hcov.2 a b x hx
      beta_reduce at h1
      rw [h1, (hCo.cotangentTensor_isOrthogonalCocycle hCo.trivial_isOrthogonalCocycle).norm_apply_eq a b x hx]
    by_cases hxO : x ∈ 𝒜.chartTargetOver O a
    · have e2 : (v a x).snd = bifundamentalDoubletFirstRep.positiveAction (B.liftedTransition a b x) (v b (𝒜.transition a b x)).snd := by
        rw [hv.2 a b x ⟨hx, hxO⟩]; rfl
      rw [hn, e2, ((Fact.out : FieldEquationTransitionCovariance).norm_action_of_mem_unitary bifundamentalDoubletFirstRep_isValid (B.liftedTransition_mem_unitary a b x hx)).1]
    · have hZ : x ∈ chartDomainOffSupport 𝒜 χ a := (chartTarget_subset_union_chartDomainOffSupport χ O hχO a hx.1).resolve_left hxO
      have h0 := covariantDeriv_localize_eq_zero_of_mem_offSupport (S.metric.frame a) χ a x hZ
      rw [← hn, h0]; simp
  · exact continuousOn_smul_of_eq_zero_on_open (hA.isOpen_chartImage O hO a) (isOpen_chartDomainOffSupport χ a) (chartTarget_subset_union_chartDomainOffSupport χ O hχO a)
      (g := fun x => ‖covariantDeriv (S.metric.frame a) (0 : Connection ℝ) (𝒜.localize χ a) x‖ ^ 2) (h := fun x => ‖(v a x).snd‖ ^ 2)
      ((hcov.1 a).continuousOn.norm.pow 2) (fun x hx => by simp [covariantDeriv_localize_eq_zero_of_mem_offSupport (S.metric.frame a) χ a x hx])
      ((((orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace).continuous.comp_continuousOn (hv.1 a).continuousOn)).norm.pow 2)

theorem integral_sq_mul_normSq_le_of_current_coercive (S : ConformalStructureData B) (O : Set X) (hO : IsOpen O) (c₀ : Configuration 𝒜 2 2 RepresentationSpace) (v : 𝒜.LocalFamily FieldSpace)
    (hS : S.IsLocallySeedEquivalent O c₀) (hv : B.configCocycle.IsSmoothSectionOn O v) {m K : ℝ} (hm : 0 < m) (hK : 0 < K)
    (hch : ∀ a, ContDiffOn ℝ ∞ (fun y => matterCurrent (c₀.toFields a y).snd (v a y)) (𝒜.chartTargetOver O a) ∧ ∀ x ∈ 𝒜.chartTargetOver O a,
      ‖matterCurrent (c₀.toFields a x).snd (v a x)‖ ≤ K * ‖(v a x).fst‖ * ‖(v a x).snd‖ ∧
      m * ‖v a x‖ ^ 2 ≤ -divergence (S.metric.frame a) (0 : Connection ℝ) (fun y => matterCurrent (c₀.toFields a y).snd (v a y)) x)
    (χ : X → ℝ) (hχ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χ) (hχO : tsupport χ ⊆ O) :
    S.weightedIntegral (fun p => χ p ^ 2) (fun a x => ‖v a x‖ ^ 2) ≤
      4 * K ^ 2 / m ^ 2 * S.metric.frameGeometry.integral fun a x =>
        ‖covariantDeriv (S.metric.frame a) (0 : Connection ℝ) (𝒜.localize χ a) x‖ ^ 2 * ‖(v a x).snd‖ ^ 2 := by
  have hA : 𝒜.IsAdmissible := (Fact.out (p := AtlasPropertiesHold)) 𝒜
  have hM : S.metric.frameGeometry.IntegralProperties := (Fact.out (p := IntegralPropertiesHold)) S.metric.frameGeometry
  have hC := (Fact.out (p := HasMetricConnectionCalculus)) S.metric.frameGeometry
  have hCo : TransitionCocycle.SmoothSectionCalculus S.metric.frameGeometry (TransitionCocycle.trivial 𝒜 ℝ) (TransitionCocycle.trivial 𝒜 ℝ) := (Fact.out (p := HasSmoothSectionCalculus)) S.metric.frameGeometry _ _
  have hconn : TransitionCocycle.MetricConnectionCalculus S.metric.frameGeometry (TransitionCocycle.trivial 𝒜 ℝ) 0 (TransitionCocycle.trivial 𝒜 ℝ) 0 :=
    hC.2.2 (TransitionCocycle.trivial 𝒜 ℝ) 0 (TransitionCocycle.trivial 𝒜 ℝ) 0 hCo.trivial_isOrthogonalCocycle hC.2.1
  have hχs : ∀ a, ContDiffOn ℝ ∞ (𝒜.localize χ a) (𝒜.chartTarget a) := hA.isSmooth_localize hχ
  have hJ' : ∀ a, ContDiffOn ℝ ∞ (fun y => 𝒜.localize χ a y • matterCurrent (c₀.toFields a y).snd (v a y)) (𝒜.chartTarget a) :=
    fun a => contDiffOn_smul_of_eq_zero_on_open (hA.isOpen_chartImage O hO a) (isOpen_chartDomainOffSupport χ a) (chartTarget_subset_union_chartDomainOffSupport χ O hχO a) (hχs a) (localize_eq_zero_of_mem_chartDomainOffSupport χ a)
      (hch a).1
  have hwsec : ((TransitionCocycle.trivial 𝒜 ℝ).cotangentTensor S.metric.frameGeometry).IsSmoothSection
      fun a y => 𝒜.localize χ a y • (𝒜.localize χ a y • matterCurrent (c₀.toFields a y).snd (v a y)) :=
    ⟨fun a => (hχs a).smul (hJ' a), isSection_localize_sq_smul_matterCurrent S O c₀ v hS hv χ hχO⟩
  have hdiv : S.metric.frameGeometry.integral (fun a x => divergence (S.metric.frame a) (0 : Connection ℝ)
      (fun y => 𝒜.localize χ a y • (𝒜.localize χ a y • matterCurrent (c₀.toFields a y).snd (v a y))) x) = 0 :=
    (Fact.out (p := IntegralDivergenceEqZero)) S.metric.frameGeometry _ hwsec
  have cfD : 𝒜.IsContinuous (fun a x => divergence (S.metric.frame a) (0 : Connection ℝ)
      (fun y => 𝒜.localize χ a y • (𝒜.localize χ a y • matterCurrent (c₀.toFields a y).snd (v a y))) x) := by
    obtain ⟨h1, h2⟩ := hCo.trivial_isSmoothSection_iff.1 (hconn.isSmoothSection_divergence hwsec)
    exact ⟨h2, fun a => (h1 a).continuousOn⟩
  have cfF := isContinuous_localize_sq_mul_normSq (B := B) O hO v hv χ hχ hχO
  have cfQ := isContinuous_normSq_covariantDeriv_mul_normSq_matter S O hO v hv χ hχ hχO
  have hpt : ∀ a, ∀ x ∈ 𝒜.chartTarget a, m / 2 * (𝒜.localize (fun p => χ p ^ 2) a x * ‖v a x‖ ^ 2) ≤
      2 * K ^ 2 / m * (‖covariantDeriv (S.metric.frame a) (0 : Connection ℝ) (𝒜.localize χ a) x‖ ^ 2 * ‖(v a x).snd‖ ^ 2) -
        divergence (S.metric.frame a) (0 : Connection ℝ)
          (fun y => 𝒜.localize χ a y • (𝒜.localize χ a y • matterCurrent (c₀.toFields a y).snd (v a y))) x := by
    intro a x hx
    exact cutoff_sq_mul_sq_le_sub_divergence (S.metric.frame a) (hA.isOpen_chartTarget a) (hA.isOpen_chartImage O hO a) hx (hχs a) (hJ' a) (hch a).1
      (fun h => mem_chartTargetOver_of_localize_ne_zero χ O hχO a x hx h) hm hK (norm_nonneg (v a x)) (norm_nonneg (v a x).fst)
      (WithLp.norm_fst_le (x := v a x)) (norm_nonneg (v a x).snd)
      (fun h => (hch a).2 x (mem_chartTargetOver_of_localize_ne_zero χ O hχO a x hx h))
  have hmono := hM.integral_mono (isContinuous_const_mul (m / 2) cfF)
    (isContinuous_sub (isContinuous_const_mul (2 * K ^ 2 / m) cfQ) cfD) hpt
  rw [hM.integral_const_mul, hM.integral_sub (isContinuous_const_mul (2 * K ^ 2 / m) cfQ) cfD, hM.integral_const_mul, hdiv,
    sub_zero] at hmono
  have hI : S.weightedIntegral (fun p => χ p ^ 2) (fun a x => ‖v a x‖ ^ 2) =
      S.metric.frameGeometry.integral fun a x => 𝒜.localize (fun p => χ p ^ 2) a x * ‖v a x‖ ^ 2 := rfl
  rw [hI]
  have h2 : 4 * K ^ 2 / m ^ 2 * S.metric.frameGeometry.integral (fun a x =>
        ‖covariantDeriv (S.metric.frame a) (0 : Connection ℝ) (𝒜.localize χ a) x‖ ^ 2 * ‖(v a x).snd‖ ^ 2) =
      2 / m * (2 * K ^ 2 / m * S.metric.frameGeometry.integral (fun a x =>
        ‖covariantDeriv (S.metric.frame a) (0 : Connection ℝ) (𝒜.localize χ a) x‖ ^ 2 * ‖(v a x).snd‖ ^ 2)) := by
    field_simp; ring
  rw [h2]
  have h3 := mul_le_mul_of_nonneg_left hmono (by positivity : 0 ≤ 2 / m)
  have h4 : 2 / m * (m / 2 * S.metric.frameGeometry.integral fun a x => 𝒜.localize (fun p => χ p ^ 2) a x * ‖v a x‖ ^ 2) =
      S.metric.frameGeometry.integral fun a x => 𝒜.localize (fun p => χ p ^ 2) a x * ‖v a x‖ ^ 2 := by
    field_simp
  rw [h4] at h3
  exact h3

end
end LocalizedCurrentCoercivity

open LocalizedCurrentCoercivity in
theorem weightedL2Estimate_of_currentCoercivity [Fact DifferencePairingEstimate] : FarZoneL2Estimate := by
  intro δ₀ n hT
  obtain ⟨θ₀, hθ, m, hm, K, hK, hP⟩ := (Fact.out : DifferencePairingEstimate) δ₀ n hT
  refine ⟨θ₀, hθ, 4 * K ^ 2 / m ^ 2, by positivity, ?_⟩
  intro X _ _ _ _ _ _ _ 𝒜 B S Ω O lam Xp c₀ z v hF hS hz hu hsm hv hcase χ hχ hχO
  exact integral_sq_mul_normSq_le_of_current_coercive S O hF.isOpen_and_subset.1 c₀ v hS hv hm hK
    (matterCurrent_bounds_on_chart (n := n) hP S Ω O lam Xp c₀ z v hF hS hz hu hsm hv hcase) χ hχ hχO

instance instFactFarZoneL2Estimate [Fact DifferencePairingEstimate] : Fact FarZoneL2Estimate := ⟨weightedL2Estimate_of_currentCoercivity⟩

end MonopoleEquations
