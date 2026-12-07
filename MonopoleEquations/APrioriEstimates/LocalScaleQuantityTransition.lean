import MonopoleEquations.APrioriEstimates.APrioriHypotheses
import MonopoleEquations.PhaseTransitionEnergy.ReferencePotential
import MonopoleEquations.GaugeRepresentations.NormalSliceSumConjugation
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Metric Set Filter
noncomputable section
namespace MonopoleEquations.ChartIndependentLocalBounds

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}

def localScaleQuantity (S : ConformalStructureData B) (a : Fin 𝒜.numCharts) (x : RealFourSpace) : ℝ :=
  1 + ‖quarterComplexGradient (S.metric.frame a) (𝒜.localize S.conformalFactor a) x‖ ^ 2 + ‖(S.metric.frame a).connectionFormJKPart x‖ ^ 2 + ‖quarterTwistSelfDualCurvature (S.metric.frame a) (𝒜.localize S.conformalFactor a) x‖

theorem contDiffOn_localize_of_contMDiff [IsManifold (𝓡 4) ∞ X] {u : X → ℝ} (h : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ u)
    (a : Fin 𝒜.numCharts) : ContDiffOn ℝ ∞ (𝒜.localize u a) (𝒜.chartTarget a) :=
  contMDiffOn_iff_contDiffOn.1 (h.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas (𝒜.chart_mem_maximalAtlas a)))

theorem isParallel_zero_pullback (e : Frame) (U : Set RealFourSpace) (ψ : RealFourSpace → RealFourSpace) (O : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)) :
    IsParallel e U ((0 : Connection ℝ).pullback ψ O) 0 (fun _ => (1 : ℝ →L[ℝ] ℝ)) :=
  ⟨contDiffOn_const, fun x _ i => by simp [Frame.directionalDeriv, Connection.pullback]⟩

theorem frameTransition_of_isOpen_subset {e e' : Frame} {U U₀ U' : Set RealFourSpace} {ψ : RealFourSpace → RealFourSpace} {k : RealFourSpace → SpinGaugeMonoid 2 2}
    (h : IsTransition e U e' U' ψ k) (hU₀ : IsOpen U₀) (hs : U₀ ⊆ U) : IsTransition e U₀ e' U' ψ k :=
  ⟨⟨⟨hU₀, h.isLocalIsometry.source_smoothOn.contDiffOn.mono hs, fun x hx => h.isLocalIsometry.source_smoothOn.isInvertible x (hs hx)⟩, h.isLocalIsometry.target_smoothOn,
    h.isLocalIsometry.contDiffOn.mono hs, h.isLocalIsometry.mapsTo.mono_left hs, fun x hx => h.isLocalIsometry.norm_frameChange_apply x (hs hx),
    fun x hx => h.isLocalIsometry.fderiv_comp_frame_eq x (hs hx)⟩, h.contDiffOn.mono hs, fun x hx => h.mem_unitary x (hs hx)⟩

theorem localize_eq_localize_transition {α : Type} (u : X → α) (a b : Fin 𝒜.numCharts) (x : RealFourSpace) (hx : x ∈ 𝒜.overlap a b) :
    𝒜.localize u a x = 𝒜.localize u b (𝒜.transition a b x) := by
  simp only [FiniteAtlas.localize, FiniteAtlas.transition, Function.comp]
  rw [(𝒜.chart b).left_inv hx.2]

theorem chart_symm_transition (a b : Fin 𝒜.numCharts) (x : RealFourSpace) (hx : x ∈ 𝒜.overlap a b) :
    (𝒜.chart b).symm (𝒜.transition a b x) = (𝒜.chart a).symm x := (𝒜.chart b).left_inv hx.2

theorem norm_quarterComplexGradient_transition [IsManifold (𝓡 4) ∞ X] [Fact SeedAndUnitaryGaugeReduction] [Fact NaturalUnderLocalIsometry] [Fact LocalIsometryNaturality] (M : CompatibleMetric B)
    {f : X → ℝ} (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f) (a b : Fin 𝒜.numCharts) (x : RealFourSpace) (hx : x ∈ 𝒜.overlap a b) :
    ‖quarterComplexGradient (M.frame a) (𝒜.localize f a) x‖ = ‖quarterComplexGradient (M.frame b) (𝒜.localize f b) (𝒜.transition a b x)‖ := by
  have hSB := (Fact.out : SeedAndUnitaryGaugeReduction)
  have hI := (M.isTransition a b).isLocalIsometry
  have hxa : x ∈ 𝒜.chartTarget a := hx.1
  have hxb : 𝒜.transition a b x ∈ 𝒜.chartTarget b := hI.mapsTo hx
  rw [((hSB _ _ _ (M.frame_isSmoothOn a) (contDiffOn_localize_of_contMDiff hf a)).2.2.2.2.1 x hxa).2.2.2,
    ((hSB _ _ _ (M.frame_isSmoothOn b) (contDiffOn_localize_of_contMDiff hf b)).2.2.2.2.1 _ hxb).2.2.2]
  congr 1
  have hc := ((Fact.out : NaturalUnderLocalIsometry).covariantDeriv_eq_of_isParallel (Γ := (0 : Connection ℝ)) (Γ' := (0 : Connection ℝ))
    (κ := fun _ => (1 : ℝ →L[ℝ] ℝ)) (u := 𝒜.localize f a) (u' := 𝒜.localize f b) hI (isParallel_zero_pullback _ _ _ _)
    contDiffOn_const (contDiffOn_localize_of_contMDiff hf b) (fun y hy => localize_eq_localize_transition f a b y hy) x hx).1
  rw [hc]
  exact ((Fact.out : LocalIsometryNaturality).norm_cotangentTensorMap (hI.norm_frameChange_apply x hx) (fun v => by simp)).1 _

theorem norm_connectionFormJKPart_transition [IsManifold (𝓡 4) ∞ X] [Fact TwistedConnectionCovariance] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] (M : CompatibleMetric B) {Ω : Set X}
    (hn : B.NormalizesImagIOn Ω) (hΩ : IsOpen Ω) {f : X → ℝ} (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f)
    (a b : Fin 𝒜.numCharts) (x : RealFourSpace) (hx : x ∈ 𝒜.overlap a b) (hxΩ : (𝒜.chart a).symm x ∈ Ω) :
    ‖(M.frame a).connectionFormJKPart x‖ = ‖(M.frame b).connectionFormJKPart (𝒜.transition a b x)‖ := by
  have hU₀ : IsOpen (𝒜.overlap a b ∩ 𝒜.chartTargetOver Ω a) :=
    ((𝒜.chart a).isOpen_inter_preimage_symm (𝒜.chart b).open_source).inter
      ((𝒜.chart a).isOpen_inter_preimage_symm hΩ)
  have htr := frameTransition_of_isOpen_subset (M.isTransition a b) hU₀ inter_subset_left
  have hWC := @Fact.out TwistedConnectionCovariance _
  unfold TwistedConnectionCovariance at hWC
  have hW := hWC (P := bifundamentalDoubletFirstRep) (A' := 0) (f' := 𝒜.localize f b) (Ψ' := 0)
    (A := transitionPotential (M.frame a) (𝒜.transition a b) (B.liftedTransition a b) 0) (f := 𝒜.localize f a)
    (Ψ := fun y => bifundamentalDoubletFirstRep.positiveAction (B.liftedTransition a b y) ((0 : RealFourSpace → RepresentationSpace) (𝒜.transition a b y))) (1 / 4)
    (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary) htr (fun y hy => hn a b y hy) contDiffOn_const (contDiffOn_localize_of_contMDiff hf b)
    contDiffOn_const (fun _ _ => rfl) (fun y hy => localize_eq_localize_transition f a b y hy.1) (fun _ _ => rfl)
  exact (hW.2 x ⟨hx, hx.1, hxΩ⟩).2.2.1

theorem selfDualFieldStrength_congr_of_eventuallyEq {e : Frame} {A A' : GaugePotential 2 2} {x : RealFourSpace} (h : A =ᶠ[𝓝 x] A') : selfDualFieldStrength e A x = selfDualFieldStrength e A' x := by
  have h1 : ∀ j, fderiv ℝ (fun y => A y j) x = fderiv ℝ (fun y => A' y j) x := fun j =>
    (h.fun_comp (fun w => w j)).fderiv_eq
  have h2 : A x = A' x := h.eq_of_nhds
  simp only [selfDualFieldStrength, fieldStrength, Frame.directionalDeriv, h1, h2]

theorem diagonalImagUnit_ne_zero : diagonalImagUnit ≠ 0 := by
  intro h
  have := EquivariantTubeFunction.diagonalImagUnit_inl 0 0
  rw [h] at this
  simp at this

theorem norm_eq_norm_mul_norm_diagonalImagUnit (w : SelfDualTensor RankTwoGaugeAlgebra) (u : SelfDualTensor ℝ) (h : ∀ b, w b = u b • diagonalImagUnit) : ‖w‖ = ‖u‖ * ‖diagonalImagUnit‖ := by
  rw [PiLp.norm_eq_of_L2 w, PiLp.norm_eq_of_L2 u, ← Real.sqrt_sq (norm_nonneg diagonalImagUnit),
    ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  congr 1
  simp only [h, norm_smul, mul_pow, Finset.sum_mul, Real.norm_eq_abs, sq_abs]

theorem norm_selfDualFieldStrength_referencePotential [IsManifold (𝓡 4) ∞ X] [Fact SeedAndUnitaryGaugeReduction] {S : ConformalStructureData B} {Ω : Set X} (h : S.Admissible Ω)
    (hR : ∀ a y, 𝒜.localize S.cutoff a y = 1 → S.referencePotential a y = seedPotential (S.metric.frame a) (𝒜.localize S.conformalFactor a) y)
    (a : Fin 𝒜.numCharts) (x : RealFourSpace) (hx : x ∈ 𝒜.chartTarget a) (hτ : -1 < S.depth ((𝒜.chart a).symm x)) :
    ‖selfDualFieldStrength (S.metric.frame a) (S.referencePotential a) x‖ = ‖quarterTwistSelfDualCurvature (S.metric.frame a) (𝒜.localize S.conformalFactor a) x‖ * ‖diagonalImagUnit‖ := by
  have hO : IsOpen (𝒜.chartTargetOver {p | -1 < S.depth p} a) :=
    (𝒜.chart a).isOpen_inter_preimage_symm (isOpen_lt continuous_const h.contMDiff_depth.continuous)
  have hev : S.referencePotential a =ᶠ[𝓝 x] seedPotential (S.metric.frame a) (𝒜.localize S.conformalFactor a) := by
    filter_upwards [hO.mem_nhds ⟨hx, hτ⟩] with y hy
    exact hR a y (h.cutoff_eq_one_of_neg_one_le_depth _ (le_of_lt hy.2))
  rw [selfDualFieldStrength_congr_of_eventuallyEq hev]
  exact norm_eq_norm_mul_norm_diagonalImagUnit _ _ fun b =>
    (((Fact.out : SeedAndUnitaryGaugeReduction) _ _ _ (S.metric.frame_isSmoothOn a) (contDiffOn_localize_of_contMDiff h.contMDiff_conformalFactor a)).2.2.2.2.1 x hx).1 b |>.1

theorem norm_quarterTwistSelfDualCurvature_transition [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [Fact SeedAndUnitaryGaugeReduction] [Fact ReferencePotentialBounds]
    [Fact HasSmoothOperations] [Fact HasAssociatedBundleCocycles] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] {S : ConformalStructureData B} {Ω : Set X} (h : S.Admissible Ω)
    (a b : Fin 𝒜.numCharts) (x : RealFourSpace) (hx : x ∈ 𝒜.overlap a b) (hτ : -1 < S.depth ((𝒜.chart a).symm x)) :
    ‖quarterTwistSelfDualCurvature (S.metric.frame a) (𝒜.localize S.conformalFactor a) x‖ = ‖quarterTwistSelfDualCurvature (S.metric.frame b) (𝒜.localize S.conformalFactor b) (𝒜.transition a b x)‖ := by
  have hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := @Fact.out BifundamentalDoubletFirstRepIsQuaternionicUnitary _
  obtain ⟨C', -, hRP⟩ := (Fact.out : ReferencePotentialBounds) 0
  have hR := hRP S hV h
  have hMA := @Fact.out HasSmoothOperations _
  have hsec := (hMA S.metric firstRepCouplings hV).isSmoothSection_selfDualFieldStrength hR.1
  have hBA := @Fact.out HasAssociatedBundleCocycles _
  unfold HasAssociatedBundleCocycles at hBA
  have hapi := hBA (B := B) B.adjointCocycle hV
  have hval := hapi.selfDualCocycle_isOrthogonalCocycle hapi.adjointCocycle_isOrthogonalCocycle
  have hxb : 𝒜.transition a b x ∈ 𝒜.chartTarget b := (S.metric.isTransition a b).isLocalIsometry.mapsTo hx
  have h1 : ‖selfDualFieldStrength (S.metric.frame a) (S.referencePotential a) x‖ = ‖selfDualFieldStrength (S.metric.frame b) (S.referencePotential b) (𝒜.transition a b x)‖ := by
    have := hsec.2 a b x hx
    simp only at this
    rw [this]; exact hval.norm_apply_eq a b x hx _
  rw [norm_selfDualFieldStrength_referencePotential h hR.2.1 a x hx.1 hτ, norm_selfDualFieldStrength_referencePotential h hR.2.1 b _ hxb (by rw [chart_symm_transition a b x hx]; exact hτ)] at h1
  exact mul_right_cancel₀ (norm_ne_zero_iff.2 diagonalImagUnit_ne_zero) h1

theorem localScaleQuantity_transition [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [Fact SeedAndUnitaryGaugeReduction] [Fact ReferencePotentialBounds]
    [Fact HasSmoothOperations] [Fact HasAssociatedBundleCocycles] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] [Fact NaturalUnderLocalIsometry] [Fact LocalIsometryNaturality] [Fact TwistedConnectionCovariance]
    {S : ConformalStructureData B} {Ω : Set X} (h : S.Admissible Ω) (a b : Fin 𝒜.numCharts) (x : RealFourSpace) (hx : x ∈ 𝒜.overlap a b)
    (hτ : -1 < S.depth ((𝒜.chart a).symm x)) : localScaleQuantity S a x = localScaleQuantity S b (𝒜.transition a b x) := by
  unfold localScaleQuantity
  rw [norm_quarterComplexGradient_transition S.metric h.contMDiff_conformalFactor a b x hx, norm_connectionFormJKPart_transition S.metric h.normalizesImagIOn h.isOpen h.contMDiff_conformalFactor a b x hx
    (h.tsupport_cutoff_subset (subset_tsupport _ (by simp [Function.mem_support, h.cutoff_eq_one_of_neg_one_le_depth _ (le_of_lt hτ)]))),
    norm_quarterTwistSelfDualCurvature_transition h a b x hx hτ]

end
end MonopoleEquations.ChartIndependentLocalBounds
