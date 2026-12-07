import MonopoleEquations.ProductDecompositionDegree.InterpolationPathProperties
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace InterpolationDomainBoundary

lemma closure_interpolationDomain_subset (f : InterpolationProfile) : closure (interpolationDomain f) ⊆ {z | z.1 ≤ 3 / 5 ∨ f.transitionPoint ≤ z.2 1} := by
  apply closure_minimal
  · rintro z (h | h)
    · exact Or.inl h.le
    · exact Or.inr h.le
  · exact (isClosed_le continuous_fst continuous_const).union
      (isClosed_le continuous_const ((continuous_apply 1).comp continuous_snd))

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}

lemma exists_isSolution_ofSameSpinTransitions_of_restriction [Fact MetricNotionsCongrOfFrameEqOn] [Fact BundlesRestrictAndExtend] [Fact SolutionsRestrictToSubrepresentation] [Fact ExistsDeformationPath]
    {r s s₀ : ℕ} {V V₀ : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀] [FiniteDimensional ℝ V₀]
    {P : QuaternionicRepresentation r s V} {P₀ : QuaternionicRepresentation r s₀ V₀} {σ : Fin s₀ → Fin s} {ι : V₀ →L[ℝ] V} {ρ : V →L[ℝ] V₀}
    (hv : P.IsQuaternionicUnitary) (hv₀ : P₀.IsQuaternionicUnitary) (hsub : IsSubrepresentation P₀ P σ ι ρ)
    {B : LiftedPrincipalBundle P 𝒜} {B₀ : LiftedPrincipalBundle P₀ 𝒜} (hres : IsRestriction σ B B₀) (N : CompatibleMetric B₀) (𝒟 : DeformationPath B) (B' : B.EquivalentOffFinite)
    (t : ℝ) (A : Fin 𝒜.numCharts → GaugePotential r s) (hlev : TopologicalChargeGE 𝒟 B' t A) (he : N.frame = (𝒟.metric t).frame)
    (τ : GaugeFactor r s₀ → ℝ) (c' : Configuration 𝒜 r s₀ V₀)
    (H : ∀ (B'' : LiftedPrincipalBundle P₀ 𝒜) (M' : CompatibleMetric B''), IsRestriction σ B'.1 B'' → 𝒜.EqOnTargets M'.frame (B'.metric 𝒟.metric t).frame →
      M'.IsSolution τ 0 c' ∧ ∀ φ, M'.topologicalCharge φ c'.potential = (B'.metric 𝒟.metric t).topologicalCharge (GaugeFactor.inclusion σ φ) A) :
    ∃ B'' : B₀.EquivalentOffFinite, (N.ofSameSpinTransitions B''.2.1).IsSolution τ 0 c' ∧ N.ChargesGe B'' c'.potential := by
  have hRB  := @Fact.out BundlesRestrictAndExtend _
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
  have hMC  := @Fact.out MetricNotionsCongrOfFrameEqOn _
  have hC := hMC X 𝒜 r s₀ V₀ P₀ B'' M' (N.ofSameSpinTransitions hoff.1) hv₀ heq'
  refine ⟨⟨B'', hoff⟩, hC.2.1 _ _ _ hs, ?_⟩
  intro A₀ hA₀ φ
  have hRS0  := @Fact.out SolutionsRestrictToSubrepresentation _
  have hRS := hRS0 hv hv₀ hsub (𝒟.metric t) N hres he
  obtain ⟨Â, hÂ, hres'⟩ := hRS.2.1 A₀ hA₀
  have h1 := (hRS.1 Â hÂ).2 φ
  have hfun : (fun a => GaugePotential.restrict σ (Â a)) = A₀ := funext hres'
  rw [hfun] at h1
  have hPE  := @Fact.out ExistsDeformationPath _
  have h2 := (hPE 𝒟.metric 𝒟.coupling hv 𝒟.isSmoothFamily_metric 𝒟.contDiff_coupling).2.2.1 t t Â (𝒟.referencePotential t) hÂ (𝒟.isConnection_referencePotential t)
    (GaugeFactor.inclusion σ φ)
  have h3 := hlev (GaugeFactor.inclusion σ φ)
  have h4 := (hC.1 c'.potential hs.isSmoothConfiguration.isConnection).2 φ
  have h5 := hl φ
  show N.topologicalCharge φ A₀ ≤ (N.ofSameSpinTransitions hoff.1).topologicalCharge φ c'.potential
  linarith

end InterpolationDomainBoundary

open InterpolationDomainBoundary in
theorem jointInterpolationBoundary [Fact JointRepresentationAlgebraThreeBlock] [Fact InterpolationSolutionsRescaleAndRestrict] [Fact MetricNotionsCongrOfFrameEqOn] [Fact BundlesRestrictAndExtend] [Fact SolutionsRestrictToSubrepresentation] [Fact ExistsDeformationPath]
    [Fact MomentMapNonzeroOfPosCharge] [Fact WeightedSolutionGenericOnSphere] [Fact SpinorBundleChargeEqOne] : InterpolationPathAvoidsDomainBoundary := by
  intro X _ _ _ _ _ _ _ 𝒜 hT B₁ B₂ M₁ M₂ c₁ c₂ hS B hr₁ hr₂ hc0 hc1 𝒟 f hJP B' t ht c hsol hlev hcl
  obtain ⟨ι₁, ρ₁, ι₂, ρ₂, ι', ρ', hJ, -, -, -, hρ1, hmu, -⟩ := @Fact.out JointRepresentationAlgebraThreeBlock _
  have hv : bifundamentalTwoDoubletRep.IsQuaternionicUnitary := hJ.isQuaternionicUnitary.1
  set M := B'.metric 𝒟.metric t with hM
  set n : Fin 3 → ℝ := (f.toBlockWeightedExtension twoScalarBlockProjections (interpolationDomain f)).blockSqNorms M c with hn
  set Φ : 𝒜.LocalFamily BifundamentalTwoDoubletSpace := fun a x => (f.toBlockWeightedExtension twoScalarBlockProjections (interpolationDomain f)).sqrtWeightOperator n (c.matterField a x) with hΦ
  have hη : 𝒟.perturbation t = 0 := by rw [hJP.perturbation_eq_zero]; rfl
  have hsol0 : (f.toBlockWeightedExtension twoScalarBlockProjections (interpolationDomain f)).IsSolution M (𝒟.coupling t) 0 c := hη ▸ hsol
  obtain ⟨hn1, hn2, hw1, hw2, hn1', hn2', hblk, hrt, -, hpl, hsub⟩ :=
    (@Fact.out InterpolationSolutionsRescaleAndRestrict _) X 𝒜 2 3 BifundamentalTwoDoubletSpace bifundamentalTwoDoubletRep twoScalarBlockProjections f (interpolationDomain f) B'.1 M (𝒟.coupling t) c hv hJ.irreducibleDecomposition hsol0 n rfl
      ((f.toBlockWeightedExtension twoScalarBlockProjections (interpolationDomain f)).blockWeight n) rfl Φ hΦ
  have hlt := f.thresholds_pos_lt
  have hsq0 : ∀ (β : Fin 3) (v : BifundamentalTwoDoubletSpace), (f.toBlockWeightedExtension twoScalarBlockProjections (interpolationDomain f)).blockWeight n β = 0 → √((f.toBlockWeightedExtension twoScalarBlockProjections (interpolationDomain f)).blockWeight n β) • v = 0 := by
    intro β v h; rw [h, Real.sqrt_zero, zero_smul]
  have hΩ : (t, n) ∈ interpolationDomain f := by
    have h : t ≤ 3 / 5 ∨ f.transitionPoint ≤ n 1 := closure_interpolationDomain_subset f hcl
    by_contra hno
    simp only [interpolationDomain, mem_ofPred_eq, not_or, not_lt] at hno
    have hw1' := hw1 hno.2
    by_cases hc : f.transitionPoint ≤ n 1
    · have hn2e := (hn1' hc).1
      have hw2' := hw2 (by rw [hn2e]; linarith [hlt.2.1, hlt.2.2.1])
      obtain ⟨s, hs, he, hcc1, -, -, -⟩ := hJP.eq_comparisonPath_of_mem_Icc t ⟨hno.1, ht.2⟩
      obtain ⟨B'', hsol'', hlev''⟩ := exists_isSolution_ofSameSpinTransitions_of_restriction hv hJ.isQuaternionicUnitary.2.1 hJ.isSubrepresentation_first hr₁ (M₁ s) 𝒟 B' t c.potential hlev
        he.symm (𝒟.coupling t ∘ GaugeFactor.inclusion ![0, 1]) (Configuration.restrict ![0, 1] ρ₁ ⟨c.potential, Φ⟩)
        (fun B'' M' hr heq => hsub 2 _ bifundamentalDoubletFirstRep ![0, 1] ι₁ ρ₁ B'' M' 1 2 hJ.isQuaternionicUnitary.2.1 hJ.isSubrepresentation_first hr heq
          (Or.inl ⟨rfl, rfl⟩) hJ.first_incl_comp_proj_eq_block_sum hw2')
      rw [hcc1] at hsol''
      obtain ⟨a, x, -, hx⟩ := hS.exists_projInr_ne_zero_of_isSolution s hs B'' _ hsol'' hlev''
      apply hx
      show QuaternionInnerProductSpace.projInr (ρ₁ (Φ a x)) = 0
      rw [(hρ1 (Φ a x)).1, hrt 1 a x, hsq0 1 _ hw1', map_zero]
    · have ht35 : t = 3 / 5 := le_antisymm (h.resolve_right hc) hno.1
      obtain ⟨s, hs, he, -, hcc2, hs0, -⟩ := hJP.eq_comparisonPath_of_mem_Icc t ⟨hno.1, ht.2⟩
      have hs0' := hs0 ht35
      subst hs0'
      obtain ⟨B'', hsol'', hlev''⟩ := exists_isSolution_ofSameSpinTransitions_of_restriction hv hJ.isQuaternionicUnitary.2.2 hJ.isSubrepresentation_second hr₂ (M₂ 0) 𝒟 B' t c.potential hlev
        ((hS.frame_eq 0).trans he.symm) (𝒟.coupling t ∘ GaugeFactor.inclusion ![0, 2]) (Configuration.restrict ![0, 2] ρ₂ ⟨c.potential, Φ⟩)
        (fun B'' M' hr heq => hsub 2 _ bifundamentalDoubletSecondRep ![0, 2] ι₂ ρ₂ B'' M' 2 1 hJ.isQuaternionicUnitary.2.2 hJ.isSubrepresentation_second hr heq
          (Or.inr ⟨rfl, rfl⟩) hJ.second_incl_comp_proj_eq_block_sum hw1')
      rw [hcc2] at hsol''
      exact hS.not_chargesGe_of_isSolution_start B'' _ hsol'' hlev''
  refine ⟨hΩ, ?_⟩
  have hpos : ∀ g : Fin 2, 0 < M.topologicalCharge (.inl g) c.potential := by
    intro g
    have h1 := ((@Fact.out SpinorBundleChargeEqOne _) (𝒟.metric t) g hv (by fin_cases g; exacts [hc0, hc1])).2.2 hT
      (𝒟.referencePotential t) (𝒟.isConnection_referencePotential t)
    have h2 := hlev (.inl g)
    linarith
  have hdec : ∀ v : BifundamentalTwoDoubletSpace, v = twoScalarBlockProjections 0 v + twoScalarBlockProjections 1 v + twoScalarBlockProjections 2 v := by
    intro v
    have := congrArg (fun L : BifundamentalTwoDoubletSpace →L[ℝ] BifundamentalTwoDoubletSpace => L v) hJ.irreducibleDecomposition.sum_eq_one
    simpa [Fin.sum_univ_three, add_assoc] using this.symm
  have hb0 : ∃ a, ∃ x ∈ 𝒜.chartTarget a, twoScalarBlockProjections 0 (c.matterField a x) ≠ 0 := by
    by_contra h0
    push Not at h0
    have hΦ0 : ∀ a, ∀ x ∈ 𝒜.chartTarget a, twoScalarBlockProjections 0 (Φ a x) = 0 := by
      intro a x hx; rw [hrt 0 a x, h0 a x hx, smul_zero]
    by_cases hc : n 1 ≤ f.transitionPoint
    · have hw := hw1 hc
      obtain ⟨a, x, hx, m, α, hαf, hne⟩ := (@Fact.out MomentMapNonzeroOfPosCharge _) M hv hpl (.inl 0) (hpos 0)
      rcases α with ⟨g, m'⟩ | b
      · have hg : g = 0 := by simpa [GaugeAlgebraBasisIndex.factor] using hαf
        subst hg
        have e := hdec (Φ a x)
        rw [hΦ0 a x hx, hrt 1 a x, hsq0 1 _ hw, zero_add, zero_add] at e
        apply hne
        show bifundamentalTwoDoubletRep.momentMap (Φ a x) m (.inl (0, m')) = 0
        rw [e]; exact (hmu (Φ a x) m m').2
      · simp [GaugeAlgebraBasisIndex.factor] at hαf
    · have hw := hw2 (by rw [(hn1' (le_of_lt (not_le.1 hc))).1]; linarith [hlt.2.1, hlt.2.2.1])
      obtain ⟨a, x, hx, m, α, hαf, hne⟩ := (@Fact.out MomentMapNonzeroOfPosCharge _) M hv hpl (.inl 1) (hpos 1)
      rcases α with ⟨g, m'⟩ | b
      · have hg : g = 1 := by simpa [GaugeAlgebraBasisIndex.factor] using hαf
        subst hg
        have e := hdec (Φ a x)
        rw [hΦ0 a x hx, hrt 2 a x, hsq0 2 _ hw, zero_add, add_zero] at e
        apply hne
        show bifundamentalTwoDoubletRep.momentMap (Φ a x) m (.inl (1, m')) = 0
        rw [e]; exact (hmu (Φ a x) m m').1
      · simp [GaugeAlgebraBasisIndex.factor] at hαf
  have hblk' : ∀ β : Fin 3, ∃ a, ∃ x ∈ 𝒜.chartTarget a, twoScalarBlockProjections β (c.matterField a x) ≠ 0 := by
    intro β
    fin_cases β
    · exact hb0
    · exact hblk 1 (by linarith [hlt.1])
    · exact hblk 2 (by linarith [hlt.1])
  exact (@Fact.out WeightedSolutionGenericOnSphere _) M (f.toBlockWeightedExtension twoScalarBlockProjections (interpolationDomain f)) hv hT hJ.irreducibleDecomposition hJ.finite_kernel_groupAction hsol (𝒟.adjointAction_perturbation_eq t) hpos hblk'

instance instFactInterpolationPathAvoidsDomainBoundary
    [Fact JointRepresentationAlgebraThreeBlock] [Fact InterpolationSolutionsRescaleAndRestrict] [Fact MetricNotionsCongrOfFrameEqOn] [Fact BundlesRestrictAndExtend] [Fact SolutionsRestrictToSubrepresentation] [Fact ExistsDeformationPath]
    [Fact MomentMapNonzeroOfPosCharge] [Fact WeightedSolutionGenericOnSphere] [Fact SpinorBundleChargeEqOne] : Fact InterpolationPathAvoidsDomainBoundary := ⟨jointInterpolationBoundary⟩

end MonopoleEquations
