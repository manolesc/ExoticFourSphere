import MonopoleEquations.ConnectionsAndCurvature.PrincipalSymbolMomentMapBounds
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace CutoffEnergyDensityEstimate

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
  [IsManifold (𝓡 4) ∞ X] {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}

section
variable [Fact AtlasPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus]
theorem covariantDeriv_localize_eq_frameChange (M : CompatibleMetric B) {g : X → ℝ} (hg : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ g) (a b : Fin 𝒜.numCharts)
    (x : RealFourSpace) (hx : x ∈ 𝒜.overlap a b) : covariantDeriv (M.frame a) (0 : Connection ℝ) (𝒜.localize g a) x =
      pullbackTensorMap (SpinGaugeMonoid.frameChange (B.liftedTransition a b) x) (1 : ℝ →L[ℝ] ℝ) (covariantDeriv (M.frame b) (0 : Connection ℝ) (𝒜.localize g b) (𝒜.transition a b x)) :=
  covariantDeriv_localize_eq_cotangentTensorMap M.frameGeometry hg a b x hx
theorem inner_cotangentTensorMap_frameChange (M : CompatibleMetric B) (a b : Fin 𝒜.numCharts) (x : RealFourSpace) (hx : x ∈ 𝒜.overlap a b) (v w : CotangentTensor ℝ) :
    ⟪pullbackTensorMap (SpinGaugeMonoid.frameChange (B.liftedTransition a b) x) (1 : ℝ →L[ℝ] ℝ) v, pullbackTensorMap (SpinGaugeMonoid.frameChange (B.liftedTransition a b) x) (1 : ℝ →L[ℝ] ℝ) w⟫ =
      ⟪v, w⟫ := inner_cotangentTensorMap_transitionRotation M.frameGeometry a b x hx v w
end

theorem continuousOn_twistedCovariantDeriv [Fact AtlasPropertiesHold] (M : CompatibleMetric B) (c : ℝ) {f : X → ℝ} (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f)
    {u : Configuration 𝒜 r s V} (hu : M.IsSmoothConfiguration u) (a : Fin 𝒜.numCharts) :
    ContinuousOn (fun x => M.twistedCovariantDeriv c f u a x) (𝒜.chartTarget a) :=
  (contDiffOn_covariantDeriv_twistedConnection (M.frame_isSmoothOn a) (hu.isConnection.smooth a) c ((atlas_isAdmissible (𝒜 := 𝒜)).isSmooth_localize hf a) (hu.isSmoothSection.1 a)).continuousOn
theorem continuousOn_matterField {M : CompatibleMetric B} {u : Configuration 𝒜 r s V} (hu : M.IsSmoothConfiguration u) (a : Fin 𝒜.numCharts) :
    ContinuousOn (u.matterField a) (𝒜.chartTarget a) := (hu.isSmoothSection.1 a).continuousOn
theorem continuousOn_localize [Fact AtlasPropertiesHold] {g : X → ℝ} (hg : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ g) (a : Fin 𝒜.numCharts) :
    ContinuousOn (𝒜.localize g a) (𝒜.chartTarget a) := ((atlas_isAdmissible (𝒜 := 𝒜)).isSmooth_localize hg a).continuousOn
theorem continuousOn_covariantDeriv_localize [Fact AtlasPropertiesHold] (M : CompatibleMetric B) {g : X → ℝ} (hg : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ g)
    (a : Fin 𝒜.numCharts) : ContinuousOn (covariantDeriv (M.frame a) (0 : Connection ℝ) (𝒜.localize g a)) (𝒜.chartTarget a) :=
  (contDiffOn_covariantDeriv (M.frame_isSmoothOn a) contDiffOn_const ((atlas_isAdmissible (𝒜 := 𝒜)).isSmooth_localize hg a)).continuousOn

theorem localize_eq_zero_of_not_mem_tsupport {ζ : X → ℝ} {a : Fin 𝒜.numCharts} {x : RealFourSpace} (h : (𝒜.chart a).symm x ∉ tsupport ζ) :
    𝒜.localize ζ a x = 0 :=
  (image_eq_zero_of_notMem_tsupport h : ζ ((𝒜.chart a).symm x) = 0)

theorem covariantDeriv_localize_sq_eq_smul [Fact AtlasPropertiesHold] (M : CompatibleMetric B) {ζ : X → ℝ} (hζ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ζ)
    {a : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a) :
    covariantDeriv (M.frame a) (0 : Connection ℝ) (𝒜.localize (fun p => ζ p ^ 2) a) x =
      (2 * 𝒜.localize ζ a x) • covariantDeriv (M.frame a) (0 : Connection ℝ) (𝒜.localize ζ a) x := by
  have A := atlas_isAdmissible (𝒜 := 𝒜)
  have hd : DifferentiableAt ℝ (𝒜.localize ζ a) x :=
    ((A.isSmooth_localize hζ a).contDiffAt ((A.isOpen_chartTarget a).mem_nhds hx)).differentiableAt (by simp)
  exact covariantDeriv_sq_eq_smul hd

theorem continuous_selfDualCurrent_one_add_two : Continuous (fun p : CotangentTensor V × V => P.selfDualCurrent 1 p.1 p.2 + P.selfDualCurrent 2 p.1 p.2) :=
  (continuous_selfDualCurrent 1).add (continuous_selfDualCurrent 2)
theorem continuous_neg_symbol_normSq_add_currentDivergenceError : Continuous (fun p : CotangentTensor ℍ × CotangentTensor V × V =>
    -‖principalSymbol P.symbol p.2.1‖ ^ 2 + P.currentDivergenceError 1 p.1 p.2.1 p.2.2 + P.currentDivergenceError 2 p.1 p.2.1 p.2.2) :=
  (((principalSymbol P.symbol).continuous.comp continuous_snd.fst).norm.pow 2).neg.add (continuous_currentDivergenceError 1) |>.add (continuous_currentDivergenceError 2)

section
variable [Fact AtlasPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus] [Fact TwistedConnectionCovariance] (M : CompatibleMetric B) {Ω : Set X}
  {ζ f : X → ℝ} {u : Configuration 𝒜 r s V} (hP : P.IsQuaternionicUnitary) (hΩ : IsOpen Ω) (hN : B.NormalizesImagIOn Ω)
  (hζ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ζ) (hs : tsupport ζ ⊆ Ω) (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f)
  (hu : M.IsSmoothConfiguration u)
include hP hΩ hN hζ hs hf hu

theorem isContinuous_gradCutoffSqInnerCurrentZero : 𝒜.IsContinuous (fun a x => ⟪covariantDeriv (M.frame a) (0 : Connection ℝ) (𝒜.localize (fun p => ζ p ^ 2) a) x,
    P.selfDualCurrent 0 (M.twistedCovariantDeriv (1 / 4) f u a x) (u.matterField a x)⟫) := by
  have A := atlas_isAdmissible (𝒜 := 𝒜)
  have hη : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun p => ζ p ^ 2) := hζ.pow 2
  refine isContinuous_of_eq_zero_outside_closed hΩ (isClosed_tsupport ζ) hs (fun a b x hx => ?_) (fun a => ?_)
    (fun a x hx hn => ?_)
  · rw [covariantDeriv_localize_eq_frameChange M hη a b x hx.1, (covariance_at_mem_overlap M (1 / 4) hP hΩ hN hf hu a b x hx).2.2.2.1]
    exact inner_cotangentTensorMap_frameChange M a b x hx.1 _ _
  · exact ((continuousOn_covariantDeriv_localize M hη a).inner ((continuous_selfDualCurrent 0).comp_continuousOn
      ((continuousOn_twistedCovariantDeriv M (1 / 4) hf hu a).prodMk (continuousOn_matterField hu a)))).mono Set.inter_subset_left
  · show ⟪covariantDeriv (M.frame a) (0 : Connection ℝ) (𝒜.localize (fun p => ζ p ^ 2) a) x, _⟫ = 0
    rw [covariantDeriv_localize_sq_eq_smul M hζ hx, localize_eq_zero_of_not_mem_tsupport hn]; simp

theorem isContinuous_weightedCutoffGradInnerCurrent : 𝒜.IsContinuous (fun a x => Real.exp (-2 * (1 / 4) * 𝒜.localize f a x) *
    ⟪covariantDeriv (M.frame a) (0 : Connection ℝ) (𝒜.localize (fun p => ζ p ^ 2) a) x,
      P.selfDualCurrent 1 (M.twistedCovariantDeriv (1 / 4) f u a x) (u.matterField a x) + P.selfDualCurrent 2 (M.twistedCovariantDeriv (1 / 4) f u a x) (u.matterField a x)⟫) := by
  have A := atlas_isAdmissible (𝒜 := 𝒜)
  have hη : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun p => ζ p ^ 2) := hζ.pow 2
  refine isContinuous_of_eq_zero_outside_closed hΩ (isClosed_tsupport ζ) hs (fun a b x hx => ?_) (fun a => ?_)
    (fun a x hx hn => ?_)
  · rw [covariantDeriv_localize_eq_frameChange M hη a b x hx.1, (covariance_at_mem_overlap M (1 / 4) hP hΩ hN hf hu a b x hx).2.2.2.2.1,
      A.isCompatible_localize f a b x hx.1, inner_cotangentTensorMap_frameChange M a b x hx.1]
  · exact ((((continuousOn_const (c := (-2 * (1 / 4) : ℝ))).mul (continuousOn_localize hf a)).rexp).mul
      ((continuousOn_covariantDeriv_localize M hη a).inner (continuous_selfDualCurrent_one_add_two.comp_continuousOn
        ((continuousOn_twistedCovariantDeriv M (1 / 4) hf hu a).prodMk (continuousOn_matterField hu a))))).mono Set.inter_subset_left
  · show Real.exp _ * ⟪covariantDeriv (M.frame a) (0 : Connection ℝ) (𝒜.localize (fun p => ζ p ^ 2) a) x, _⟫ = 0
    rw [covariantDeriv_localize_sq_eq_smul M hζ hx, localize_eq_zero_of_not_mem_tsupport hn]; simp

theorem isContinuous_cutoffSqCurrentDivergenceErrorZero : 𝒜.IsContinuous (fun a x => 𝒜.localize (fun p => ζ p ^ 2) a x *
    P.currentDivergenceError 0 ((M.frame a).connectionFormJKPart x) (M.twistedCovariantDeriv (1 / 4) f u a x) (u.matterField a x)) := by
  have A := atlas_isAdmissible (𝒜 := 𝒜)
  have hη : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun p => ζ p ^ 2) := hζ.pow 2
  refine isContinuous_of_eq_zero_outside_closed hΩ (isClosed_tsupport ζ) hs (fun a b x hx => ?_) (fun a => ?_)
    (fun a x hx hn => ?_)
  · rw [A.isCompatible_localize _ a b x hx.1, (covariance_at_mem_overlap M (1 / 4) hP hΩ hN hf hu a b x hx).2.2.2.2.2.2.2.2.1]
  · exact ((continuousOn_localize hη a).mul ((continuous_currentDivergenceError 0).comp_continuousOn
      ((contDiffOn_connectionFormJKPart (M.frame_isSmoothOn a)).continuousOn.prodMk
        ((continuousOn_twistedCovariantDeriv M (1 / 4) hf hu a).prodMk (continuousOn_matterField hu a))))).mono Set.inter_subset_left
  · show ζ ((𝒜.chart a).symm x) ^ 2 * _ = 0
    rw [show ζ ((𝒜.chart a).symm x) = 0 from image_eq_zero_of_notMem_tsupport hn]; simp

theorem isContinuous_weightedSymbolErrorDensity [Fact SelfDualCurrentIdentities] : 𝒜.IsContinuous (fun a x => 𝒜.localize (fun p => ζ p ^ 2) a x *
    Real.exp (-2 * (1 / 4) * 𝒜.localize f a x) * (-‖principalSymbol P.symbol (M.twistedCovariantDeriv (1 / 4) f u a x)‖ ^ 2 +
      P.currentDivergenceError 1 ((M.frame a).connectionFormJKPart x) (M.twistedCovariantDeriv (1 / 4) f u a x) (u.matterField a x) +
      P.currentDivergenceError 2 ((M.frame a).connectionFormJKPart x) (M.twistedCovariantDeriv (1 / 4) f u a x) (u.matterField a x))) := by
  have A := atlas_isAdmissible (𝒜 := 𝒜)
  have hW : SelfDualCurrentIdentities := Fact.out
  have hη : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun p => ζ p ^ 2) := hζ.pow 2
  refine isContinuous_of_eq_zero_outside_closed hΩ (isClosed_tsupport ζ) hs (fun a b x hx => ?_) (fun a => ?_)
    (fun a x hx hn => ?_)
  · obtain ⟨-, h2, -, -, -, h6, h7, -, -, h10⟩ := covariance_at_mem_overlap M (1 / 4) hP hΩ hN hf hu a b x hx
    rw [A.isCompatible_localize _ a b x hx.1, A.isCompatible_localize f a b x hx.1]
    have s1 := (hW.algebraic_identities (M.twistedCovariantDeriv (1 / 4) f u a x) (u.matterField a x) hP).1
    have s2 := (hW.algebraic_identities (M.twistedCovariantDeriv (1 / 4) f u b (𝒜.transition a b x)) (u.matterField b (𝒜.transition a b x)) hP).1
    rw [Fin.sum_univ_three] at s1 s2
    have hS : ‖principalSymbol P.symbol (M.twistedCovariantDeriv (1 / 4) f u a x)‖ ^ 2 =
        ‖principalSymbol P.symbol (M.twistedCovariantDeriv (1 / 4) f u b (𝒜.transition a b x))‖ ^ 2 := by
      rw [s1, s2, h2]; linarith
    rw [hS]
    linear_combination (𝒜.localize (fun p => ζ p ^ 2) b (𝒜.transition a b x) *
      Real.exp (-2 * (1 / 4) * 𝒜.localize f b (𝒜.transition a b x))) * h10
  · exact (((continuousOn_localize hη a).mul
      ((continuousOn_const (c := (-2 * (1 / 4) : ℝ))).mul (continuousOn_localize hf a)).rexp).mul
      (continuous_neg_symbol_normSq_add_currentDivergenceError.comp_continuousOn ((contDiffOn_connectionFormJKPart (M.frame_isSmoothOn a)).continuousOn.prodMk
        ((continuousOn_twistedCovariantDeriv M (1 / 4) hf hu a).prodMk (continuousOn_matterField hu a))))).mono Set.inter_subset_left
  · show ζ ((𝒜.chart a).symm x) ^ 2 * _ * _ = 0
    rw [show ζ ((𝒜.chart a).symm x) = 0 from image_eq_zero_of_notMem_tsupport hn]; simp
end

end CutoffEnergyDensityEstimate
end MonopoleEquations
