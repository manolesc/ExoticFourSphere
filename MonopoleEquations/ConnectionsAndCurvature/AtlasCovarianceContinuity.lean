import MonopoleEquations.ConnectionsAndCurvature.TwistedConnectionSmoothness
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace CutoffEnergyDensityEstimate

theorem isTransition_of_subset {r s : ℕ} {e e' : Frame} {U U' W : Set RealFourSpace} {ψ : RealFourSpace → RealFourSpace} {k : RealFourSpace → SpinGaugeMonoid r s}
    (h : IsTransition e U e' U' ψ k) (hW : IsOpen W) (hs : W ⊆ U) : IsTransition e W e' U' ψ k :=
  ⟨⟨h.isLocalIsometry.source_smoothOn.mono hW hs, h.isLocalIsometry.target_smoothOn, h.isLocalIsometry.contDiffOn.mono hs, h.isLocalIsometry.mapsTo.mono_left hs,
    fun x hx => h.isLocalIsometry.norm_frameChange_apply x (hs hx), fun x hx => h.isLocalIsometry.fderiv_comp_frame_eq x (hs hx)⟩,
    h.contDiffOn.mono hs, fun x hx => h.mem_unitary x (hs hx)⟩

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
  [IsManifold (𝓡 4) ∞ X] {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}

theorem atlas_isAdmissible [Fact AtlasPropertiesHold] : 𝒜.IsAdmissible := (‹Fact AtlasPropertiesHold›).out 𝒜

theorem covariance_at_mem_overlap [Fact AtlasPropertiesHold] [Fact TwistedConnectionCovariance] (M : CompatibleMetric B) {Ω : Set X} {f : X → ℝ}
    {u : Configuration 𝒜 r s V} (c : ℝ) (hP : P.IsQuaternionicUnitary) (hΩ : IsOpen Ω) (hN : B.NormalizesImagIOn Ω)
    (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f) (hu : M.IsSmoothConfiguration u) (a b : Fin 𝒜.numCharts)
    (x : RealFourSpace) (hx : x ∈ 𝒜.overlap a b ∩ 𝒜.chartTargetOver Ω a) :
    let Bx := M.twistedCovariantDeriv c f u a x
    let Bx' := M.twistedCovariantDeriv c f u b (𝒜.transition a b x)
    Bx = pullbackTensorMap (SpinGaugeMonoid.frameChange (B.liftedTransition a b) x) (P.positiveAction (B.liftedTransition a b x)) Bx' ∧ ‖Bx‖ = ‖Bx'‖ ∧
    ‖(M.frame a).connectionFormJKPart x‖ = ‖(M.frame b).connectionFormJKPart (𝒜.transition a b x)‖ ∧
    P.selfDualCurrent 0 Bx (u.matterField a x) = pullbackTensorMap (SpinGaugeMonoid.frameChange (B.liftedTransition a b) x) 1 (P.selfDualCurrent 0 Bx' (u.matterField b (𝒜.transition a b x))) ∧
    P.selfDualCurrent 1 Bx (u.matterField a x) + P.selfDualCurrent 2 Bx (u.matterField a x) = pullbackTensorMap (SpinGaugeMonoid.frameChange (B.liftedTransition a b) x) 1
      (P.selfDualCurrent 1 Bx' (u.matterField b (𝒜.transition a b x)) + P.selfDualCurrent 2 Bx' (u.matterField b (𝒜.transition a b x))) ∧
    P.selfDualQuadraticForm 0 Bx = P.selfDualQuadraticForm 0 Bx' ∧ P.selfDualQuadraticForm 1 Bx + P.selfDualQuadraticForm 2 Bx = P.selfDualQuadraticForm 1 Bx' + P.selfDualQuadraticForm 2 Bx' ∧ P.antiholomorphicPartNormSq Bx = P.antiholomorphicPartNormSq Bx' ∧
    P.currentDivergenceError 0 ((M.frame a).connectionFormJKPart x) Bx (u.matterField a x) =
      P.currentDivergenceError 0 ((M.frame b).connectionFormJKPart (𝒜.transition a b x)) Bx' (u.matterField b (𝒜.transition a b x)) ∧
    P.currentDivergenceError 1 ((M.frame a).connectionFormJKPart x) Bx (u.matterField a x) + P.currentDivergenceError 2 ((M.frame a).connectionFormJKPart x) Bx (u.matterField a x) =
      P.currentDivergenceError 1 ((M.frame b).connectionFormJKPart (𝒜.transition a b x)) Bx' (u.matterField b (𝒜.transition a b x)) +
        P.currentDivergenceError 2 ((M.frame b).connectionFormJKPart (𝒜.transition a b x)) Bx' (u.matterField b (𝒜.transition a b x)) := by
  have A := atlas_isAdmissible (𝒜 := 𝒜)
  have hW : IsOpen (𝒜.overlap a b ∩ 𝒜.chartTargetOver Ω a) := (A.isOpen_overlap a b).inter (A.isOpen_chartImage Ω hΩ a)
  have hT := isTransition_of_subset (M.isTransition a b) hW Set.inter_subset_left
  have H := (‹Fact TwistedConnectionCovariance›).out (P := P) (A := u.potential a) (A' := u.potential b) (f := 𝒜.localize f a)
    (f' := 𝒜.localize f b) (Ψ := u.matterField a) (Ψ' := u.matterField b) c hP hT (fun y hy => hN a b y hy)
    (hu.isConnection.smooth b) (A.isSmooth_localize hf b) (hu.isSmoothSection.1 b) (fun y hy => hu.isConnection.eq_transitionPotential a b y hy.1)
    (fun y hy => A.isCompatible_localize f a b y hy.1) (fun y hy => hu.isSmoothSection.2 a b y hy.1)
  obtain ⟨-, H⟩ := H
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -, -, -, h12, h13⟩ := H x hx
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h12, h13⟩

section
variable [Fact AtlasPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus]
theorem trivial_cotangentTensor_isOrthogonalCocycle (G : OrthonormalFrameMetric 𝒜) : ((TransitionCocycle.trivial 𝒜 ℝ).cotangentTensor G).IsOrthogonalCocycle :=
  ((‹Fact HasSmoothSectionCalculus›).out G (TransitionCocycle.trivial 𝒜 ℝ) (TransitionCocycle.trivial 𝒜 ℝ)).cotangentTensor_isOrthogonalCocycle
    ((‹Fact HasSmoothSectionCalculus›).out G (TransitionCocycle.trivial 𝒜 ℝ) (TransitionCocycle.trivial 𝒜 ℝ)).trivial_isOrthogonalCocycle
theorem isSmoothSection_covariantDeriv_localize (G : OrthonormalFrameMetric 𝒜) {g : X → ℝ} (hg : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ g) :
    ((TransitionCocycle.trivial 𝒜 ℝ).cotangentTensor G).IsSmoothSection fun a => covariantDeriv (G.frame a) (0 : Connection ℝ) (𝒜.localize g a) := by
  have A := atlas_isAdmissible (𝒜 := 𝒜)
  have C := (‹Fact HasSmoothSectionCalculus›).out G (TransitionCocycle.trivial 𝒜 ℝ) (TransitionCocycle.trivial 𝒜 ℝ)
  have hc := (‹Fact HasMetricConnectionCalculus›).out G
  have h2 := hc.2.2 (TransitionCocycle.trivial 𝒜 ℝ) (fun _ => (0 : Connection ℝ)) (TransitionCocycle.trivial 𝒜 ℝ) (fun _ => (0 : Connection ℝ))
    C.trivial_isOrthogonalCocycle hc.2.1
  exact h2.isSmoothSection_covariantDeriv (C.trivial_isSmoothSection_iff.2 ⟨A.isSmooth_localize hg, A.isCompatible_localize g⟩)
theorem covariantDeriv_localize_eq_cotangentTensorMap (G : OrthonormalFrameMetric 𝒜) {g : X → ℝ} (hg : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ g) (a b : Fin 𝒜.numCharts)
    (x : RealFourSpace) (hx : x ∈ 𝒜.overlap a b) : covariantDeriv (G.frame a) (0 : Connection ℝ) (𝒜.localize g a) x =
      pullbackTensorMap (G.transitionRotation a b x) (1 : ℝ →L[ℝ] ℝ) (covariantDeriv (G.frame b) (0 : Connection ℝ) (𝒜.localize g b) (𝒜.transition a b x)) :=
  (isSmoothSection_covariantDeriv_localize G hg).2 a b x hx
theorem isContinuous_norm_covariantDeriv_localize (G : OrthonormalFrameMetric 𝒜) {g : X → ℝ} (hg : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ g) :
    𝒜.IsContinuous (fun a x => ‖covariantDeriv (G.frame a) (0 : Connection ℝ) (𝒜.localize g a) x‖) ∧
    𝒜.IsContinuous (fun a x => ‖covariantDeriv (G.frame a) (0 : Connection ℝ) (𝒜.localize g a) x‖ ^ 2) :=
  let h := ((‹Fact HasSmoothSectionCalculus›).out G ((TransitionCocycle.trivial 𝒜 ℝ).cotangentTensor G) (TransitionCocycle.trivial 𝒜 ℝ)).isSmooth_norm_sq (trivial_cotangentTensor_isOrthogonalCocycle G) (isSmoothSection_covariantDeriv_localize G hg)
  ⟨h.1, h.2.1⟩
theorem inner_cotangentTensorMap_transitionRotation (G : OrthonormalFrameMetric 𝒜) (a b : Fin 𝒜.numCharts) (x : RealFourSpace) (hx : x ∈ 𝒜.overlap a b) (v w : CotangentTensor ℝ) :
    ⟪pullbackTensorMap (G.transitionRotation a b x) (1 : ℝ →L[ℝ] ℝ) v, pullbackTensorMap (G.transitionRotation a b x) (1 : ℝ →L[ℝ] ℝ) w⟫ = ⟪v, w⟫ :=
  ((‹Fact HasSmoothSectionCalculus›).out G ((TransitionCocycle.trivial 𝒜 ℝ).cotangentTensor G) (TransitionCocycle.trivial 𝒜 ℝ)).inner_apply_apply_eq (trivial_cotangentTensor_isOrthogonalCocycle G) a b x hx v w
end

section
variable [Fact AtlasPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasAssociatedBundleCocycles] [Fact HasSmoothOperations]
theorem positiveActionCocycle_isOrthogonalCocycle (hP : P.IsQuaternionicUnitary) : B.positiveActionCocycle.IsOrthogonalCocycle := ((‹Fact HasAssociatedBundleCocycles›).out (B := B) (TransitionCocycle.trivial 𝒜 ℝ) hP).positiveActionCocycle_isOrthogonalCocycle
theorem isContinuous_norm_matterField (M : CompatibleMetric B) (hP : P.IsQuaternionicUnitary) {u : Configuration 𝒜 r s V} (hu : M.IsSmoothConfiguration u) :
    𝒜.IsContinuous (fun a x => ‖u.matterField a x‖) ∧ 𝒜.IsContinuous (fun a x => ‖u.matterField a x‖ ^ 2) :=
  let h := ((‹Fact HasSmoothSectionCalculus›).out M.frameGeometry B.positiveActionCocycle (TransitionCocycle.trivial 𝒜 ℝ)).isSmooth_norm_sq (positiveActionCocycle_isOrthogonalCocycle hP) hu.isSmoothSection
  ⟨h.1, h.2.1⟩
theorem isContinuous_weightedMomentMapNormSq (M : CompatibleMetric B) (t : GaugeFactor r s → ℝ) (hP : P.IsQuaternionicUnitary) {u : Configuration 𝒜 r s V} (hu : M.IsSmoothConfiguration u) :
    𝒜.IsContinuous (fun a x => P.weightedMomentMapNormSq t (u.matterField a x)) := ((‹Fact HasSmoothOperations›).out M t hP).smooth_weightedMomentMapNormSq hu.isSmoothSection
end

end CutoffEnergyDensityEstimate
end MonopoleEquations
