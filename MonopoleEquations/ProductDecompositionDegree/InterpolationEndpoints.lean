import MonopoleEquations.ProductDecompositionDegree.InterpolationPathProperties
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace InterpolationEndpoints

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}

lemma toBlockWeightedExtension_blockWeight_nonneg (f : InterpolationProfile) (Ω : Set (ℝ × (Fin 3 → ℝ))) (n : Fin 3 → ℝ) (β : Fin 3) :
    0 ≤ (f.toBlockWeightedExtension twoScalarBlockProjections Ω).blockWeight n β := by
  fin_cases β <;> simp [InterpolationProfile.toBlockWeightedExtension] <;> exact mul_nonneg (f.increasingCutoff_mem_unitInterval _).1 (f.decreasingCutoff_mem_unitInterval _).1

lemma topologicalCharge_nonpos_of_scalarCurvature_pos [Fact PosScalarWeightedSolutionChargeNonpos] [Fact JointRepresentationAlgebraThreeBlock] {B : LiftedPrincipalBundle bifundamentalTwoDoubletRep 𝒜} (M : CompatibleMetric B) (f : InterpolationProfile)
    (Ω : Set (ℝ × (Fin 3 → ℝ))) (τ : GaugeFactor 2 3 → ℝ) (c : Configuration 𝒜 2 3 BifundamentalTwoDoubletSpace) (hτ : ∀ φ, 0 ≤ τ φ)
    (hs : ∀ a, ∀ x ∈ 𝒜.chartTarget a, 0 < (M.frame a).scalarCurvature x) (hc : (f.toBlockWeightedExtension twoScalarBlockProjections Ω).IsSolution M τ 0 c) :
    ∀ φ, M.topologicalCharge φ c.potential ≤ 0 := by
  obtain ⟨ι₁, ρ₁, ι₂, ρ₂, ι', ρ', hJ, -⟩ := @Fact.out JointRepresentationAlgebraThreeBlock _
  have hP := @Fact.out PosScalarWeightedSolutionChargeNonpos _
  exact hP M (f.toBlockWeightedExtension twoScalarBlockProjections Ω) hJ.isQuaternionicUnitary.1 hJ.irreducibleDecomposition (toBlockWeightedExtension_blockWeight_nonneg f Ω) hτ hs hc

lemma exists_isSolution_ofSameSpinTransitions_of_isRestriction [Fact MetricNotionsCongrOfFrameEqOn] [Fact BundlesRestrictAndExtend] [Fact SolutionsRestrictToSubrepresentation] [Fact ExistsDeformationPath]
    {r s s₀ : ℕ} {V V₀ : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀] [FiniteDimensional ℝ V₀]
    {P : QuaternionicRepresentation r s V} {P₀ : QuaternionicRepresentation r s₀ V₀} {σ : Fin s₀ → Fin s} {ι : V₀ →L[ℝ] V} {ρ : V →L[ℝ] V₀}
    (hv : P.IsQuaternionicUnitary) (hv₀ : P₀.IsQuaternionicUnitary) (hsub : IsSubrepresentation P₀ P σ ι ρ)
    {B : LiftedPrincipalBundle P 𝒜} {B₀ : LiftedPrincipalBundle P₀ 𝒜} (hres : IsRestriction σ B B₀) (N : CompatibleMetric B₀) (𝒟 : DeformationPath B) (B' : B.EquivalentOffFinite)
    (t : ℝ) (A : Fin 𝒜.numCharts → GaugePotential r s) (he : N.frame = (𝒟.metric t).frame)
    (τ : GaugeFactor r s₀ → ℝ) (c' : Configuration 𝒜 r s₀ V₀)
    (H : ∀ (B'' : LiftedPrincipalBundle P₀ 𝒜) (M' : CompatibleMetric B''), IsRestriction σ B'.1 B'' → 𝒜.EqOnTargets M'.frame (B'.metric 𝒟.metric t).frame →
      M'.IsSolution τ 0 c' ∧ ∀ φ, M'.topologicalCharge φ c'.potential = (B'.metric 𝒟.metric t).topologicalCharge (GaugeFactor.inclusion σ φ) A) :
    ∃ B'' : B₀.EquivalentOffFinite, (N.ofSameSpinTransitions B''.2.1).IsSolution τ 0 c' ∧ ∀ φ,
      (∀ A₀, N.IsConnection A₀ → N.topologicalCharge φ A₀ = (𝒟.metric t).topologicalCharge (GaugeFactor.inclusion σ φ) (𝒟.referencePotential t)) ∧
      (N.ofSameSpinTransitions B''.2.1).topologicalCharge φ c'.potential = (B'.metric 𝒟.metric t).topologicalCharge (GaugeFactor.inclusion σ φ) A := by
  have hRB := @Fact.out BundlesRestrictAndExtend _
  obtain ⟨B'', hr''⟩ := (hRB hv hv₀ hsub).1 B'.1
  obtain ⟨-, -, -, hOff, -⟩ := (hRB hv hv₀ hsub).2.2 B B₀ hres
  have hoff : GaugeEquivalentOffFinite B₀ B'' := hOff B'.1 B'' hr'' B'.2
  obtain ⟨hM'', -⟩ := (hRB hv hv₀ hsub).2.2 B'.1 B'' hr''
  obtain ⟨M', hM'e⟩ := hM'' (B'.metric 𝒟.metric t)
  have heq : 𝒜.EqOnTargets M'.frame (B'.metric 𝒟.metric t).frame := by
    intro a x _; rw [hM'e]
  obtain ⟨hs, hl⟩ := H B'' M' hr'' heq
  have heq' : 𝒜.EqOnTargets M'.frame (N.ofSameSpinTransitions hoff.1).frame := by
    intro a x _
    show M'.frame a x = N.frame a x
    rw [hM'e, he]; rfl
  have hMC := @Fact.out MetricNotionsCongrOfFrameEqOn _
  have hC := hMC X 𝒜 r s₀ V₀ P₀ B'' M' (N.ofSameSpinTransitions hoff.1) hv₀ heq'
  refine ⟨⟨B'', hoff⟩, hC.2.1 _ _ _ hs, fun φ => ⟨fun A₀ hA₀ => ?_, ?_⟩⟩
  · have hRS := (@Fact.out SolutionsRestrictToSubrepresentation _) hv hv₀ hsub (𝒟.metric t) N hres he
    obtain ⟨Â, hÂ, hres'⟩ := hRS.2.1 A₀ hA₀
    have h1 := (hRS.1 Â hÂ).2 φ
    have hfun : (fun a => GaugePotential.restrict σ (Â a)) = A₀ := funext hres'
    rw [hfun] at h1
    have h2 := ((@Fact.out ExistsDeformationPath _) 𝒟.metric 𝒟.coupling hv 𝒟.isSmoothFamily_metric 𝒟.contDiff_coupling).2.2.1 t t Â (𝒟.referencePotential t) hÂ (𝒟.isConnection_referencePotential t)
      (GaugeFactor.inclusion σ φ)
    rw [h1, h2]
  · have h4 := (hC.1 c'.potential hs.isSmoothConfiguration.isConnection).2 φ
    have h5 := hl φ
    exact h4.trans h5

end InterpolationEndpoints

open InterpolationEndpoints in
theorem interpolationPathEnds_empty [Fact JointRepresentationAlgebraThreeBlock] [Fact InterpolationSolutionsRescaleAndRestrict] [Fact MetricNotionsCongrOfFrameEqOn] [Fact PosScalarWeightedSolutionChargeNonpos] [Fact SpinorBundleChargeEqOne]
    [Fact TopologicalChargeDiffIsInteger] [Fact BundlesRestrictAndExtend] [Fact SolutionsRestrictToSubrepresentation] [Fact ExistsDeformationPath] : InterpolationPathEndsEmpty := by
  intro X _ _ _ _ _ _ _ 𝒜 hTC B₁ B₂ M₁ M₂ c₁ c₂ hS B hres hcan0 _ 𝒟 f hJP
  obtain ⟨ι₁, ρ₁, ι₂, ρ₂, ι', ρ', hJ, -⟩ := @Fact.out JointRepresentationAlgebraThreeBlock _
  have hv : bifundamentalTwoDoubletRep.IsQuaternionicUnitary := hJ.isQuaternionicUnitary.1
  have hNL := @Fact.out SpinorBundleChargeEqOne _
  have hlev1 : ∀ (M : CompatibleMetric B) A, M.IsConnection A → M.topologicalCharge (Sum.inl 0) A = 1 :=
    fun M A hA => (hNL M 0 hv hcan0).2.2 hTC A hA
  have hη0 : 𝒟.perturbation 0 = 0 := by rw [hJP.perturbation_eq_zero]; rfl
  have hη1 : 𝒟.perturbation 1 = 0 := by rw [hJP.perturbation_eq_zero]; rfl
  refine ⟨?_, ?_, ?_⟩
  · intro B' c hc _ hlev
    rw [hη0] at hc
    have h1 := topologicalCharge_nonpos_of_scalarCurvature_pos (B'.metric 𝒟.metric 0) f _ (𝒟.coupling 0) c (fun φ => (hJP.coupling_pos 0 φ).le)
      (fun a x hx => hJP.scalarCurvature_pos_at_zero a x hx) hc (Sum.inl 0)
    have h2 := hlev.1 (Sum.inl 0)
    have h3 := hlev1 (𝒟.metric 0) (𝒟.referencePotential 0) (𝒟.isConnection_referencePotential 0)
    linarith
  · intro B' c hc hΩ hlev
    rw [hη1] at hc
    obtain ⟨s₀, -, hMe, hc1, -, -, hs1⟩ := hJP.eq_comparisonPath_of_mem_Icc 1 ⟨by norm_num, le_rfl⟩
    have hs₀1 : s₀ = 1 := hs1 rfl
    subst hs₀1
    have hn1 : f.transitionPoint < (f.toBlockWeightedExtension twoScalarBlockProjections (interpolationDomain f)).blockSqNorms (B'.metric 𝒟.metric 1) c (1 : Fin 3) := by
      rcases hΩ with h | h
      · norm_num at h
      · exact h
    have hJT := @Fact.out InterpolationSolutionsRescaleAndRestrict _
    obtain ⟨-, -, -, hw2, hc0, -, -, -, -, -, hsub⟩ := hJT X 𝒜 2 3 BifundamentalTwoDoubletSpace bifundamentalTwoDoubletRep twoScalarBlockProjections f (interpolationDomain f) B'.1
      (B'.metric 𝒟.metric 1) (𝒟.coupling 1) c hv hJ.irreducibleDecomposition hc _ rfl _ rfl _ rfl
    have hw := hw2 (by
      have := (hc0 hn1.le).1
      linarith [f.thresholds_pos_lt.2.1, f.thresholds_pos_lt.2.2.1])
    have hte : (M₁ 1).frame = (𝒟.metric 1).frame := hMe.symm
    obtain ⟨B'', hsol, hlv⟩ := exists_isSolution_ofSameSpinTransitions_of_isRestriction hv hJ.isQuaternionicUnitary.2.1 hJ.isSubrepresentation_first hres (M₁ 1) 𝒟 B' 1 c.potential hte (c₁ 1)
      (Configuration.restrict ![0, 1] ρ₁ ⟨c.potential, fun a x => (f.toBlockWeightedExtension twoScalarBlockProjections (interpolationDomain f)).sqrtWeightOperator
        ((f.toBlockWeightedExtension twoScalarBlockProjections (interpolationDomain f)).blockSqNorms (B'.metric 𝒟.metric 1) c) (c.matterField a x)⟩)
      (fun B₀ M' hr heq => by
        have := hsub 2 (QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)) bifundamentalDoubletFirstRep ![0, 1] ι₁ ρ₁ B₀ M' 1 2 hJ.isQuaternionicUnitary.2.1 hJ.isSubrepresentation_first hr heq
          (Or.inl ⟨rfl, rfl⟩) hJ.first_incl_comp_proj_eq_block_sum hw
        rw [hc1] at this
        exact this)
    refine hS.not_chargeExceedsByOne_of_isSolution_end B'' _ hsol ?_
    obtain ⟨φ, hφ⟩ := hlev.2
    have hφ' : (𝒟.metric 1).topologicalCharge φ (𝒟.referencePotential 1) < ((𝒟.metric 1).ofSameSpinTransitions B'.2.1).topologicalCharge φ c.potential := hφ
    obtain ⟨n, hnr, hn⟩ := (@Fact.out TopologicalChargeDiffIsInteger _) (𝒟.metric 1) B'.2 hv φ
    have hn' := hn (𝒟.referencePotential 1) c.potential (𝒟.isConnection_referencePotential 1) hc.isSmoothConfiguration.isConnection
    rcases φ with i | b
    · have h0 : (0 : ℤ) < n := by exact_mod_cast (show (0 : ℝ) < n by linarith)
      have h1n : (1 : ℤ) ≤ n := by omega
      have h1r : (1 : ℝ) ≤ n := by exact_mod_cast h1n
      unfold CompatibleMetric.ChargeExceedsByOne CompatibleMetric.ChargesGe
      refine ⟨fun A hA φ' => ?_, Sum.inl i, fun A hA => ?_⟩
      · obtain ⟨h1, h2⟩ := hlv φ'
        rw [h1 A hA, h2]
        exact hlev.1 _
      · obtain ⟨h1, h2⟩ := hlv (Sum.inl i)
        rw [h1 A hA, h2]
        show (𝒟.metric 1).topologicalCharge (Sum.inl i) (𝒟.referencePotential 1) + 1 ≤ ((𝒟.metric 1).ofSameSpinTransitions B'.2.1).topologicalCharge (Sum.inl i) c.potential
        linarith
    · exfalso
      rw [hnr rfl] at hn'
      simp at hn'
      linarith
  · intro c hc
    rw [hη0] at hc
    have h1 := topologicalCharge_nonpos_of_scalarCurvature_pos (𝒟.metric 0) f _ (𝒟.coupling 0) c (fun φ => (hJP.coupling_pos 0 φ).le)
      (fun a x hx => hJP.scalarCurvature_pos_at_zero a x hx) hc (Sum.inl 0)
    have h3 := hlev1 (𝒟.metric 0) c.potential hc.isSmoothConfiguration.isConnection
    linarith

instance instFactInterpolationPathEndsEmpty
    [Fact JointRepresentationAlgebraThreeBlock] [Fact InterpolationSolutionsRescaleAndRestrict] [Fact MetricNotionsCongrOfFrameEqOn] [Fact PosScalarWeightedSolutionChargeNonpos] [Fact SpinorBundleChargeEqOne]
    [Fact TopologicalChargeDiffIsInteger] [Fact BundlesRestrictAndExtend] [Fact SolutionsRestrictToSubrepresentation] [Fact ExistsDeformationPath] : Fact InterpolationPathEndsEmpty := ⟨interpolationPathEnds_empty⟩

end MonopoleEquations
