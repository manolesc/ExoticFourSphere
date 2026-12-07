import MonopoleEquations.LinearizationLimits.DeformationAdjointOrthogonalSum
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace DeformationAdjointSurjectivity
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X]
  {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}

theorem exists_eqOnTargets_deformationAdjoint_add_thickening [Fact ExistsResolventOnSections] [Fact ExistsCoordinateScale] [Fact SubmoduleGeEllipticRangeEqTop] [Fact DeformationOperatorGlobalProperties] [Fact WordValuesAreSections] [Fact HasSmoothSectionCalculus]
    (M : CompatibleMetric B) (hP : P.IsQuaternionicUnitary) (p : ThickeningChoice 𝒜 r s V) (c : Configuration 𝒜 r s V) (hp : p.IsAdmissible B) (hc : M.IsSmoothConfigurationSection c)
    (hO : p.IsBlockwiseSurjective M c) (σ0 : 𝒜.LocalFamily (DeformationDomainFiber r s V)) (hσ0 : σ0 ∈ B.positiveFieldCocycle.smoothSections) :
    ∃ χ ∈ B.negativeFieldCocycle.smoothSections, ∃ γ γ' : StandardInnerSpace p.numWords,
      𝒜.EqOnTargets σ0 fun a x => M.localDeformationAdjoint c.potential χ a x + orthogonalSumMk (p.wordCombination M c γ a x).fst (p.wordCombination M c γ' a x).snd := by
  obtain ⟨Dp, Dm, σ, hDp, hDm, hL2, hker, hE⟩ := exists_deformationLinearMaps_of_isConnection M hP c.potential hc.1.isConnection
  have hv : ∀ i, M.wordValue p.shift c (p.word i) ∈ B.positiveFieldCocycle.smoothSections := fun i =>
    (((Fact.out : WordValuesAreSections) r s V X P 𝒜 B M hP p.shift c hp.1 hc).1 (p.word i) (hp.2.1 i)).1
  have hz : ∀ i a x, x ∉ 𝒜.chartTarget a → M.wordValue p.shift c (p.word i) a x = 0 := fun i => (hv i).2
  have m1 : ∀ i, (fun a x => orthogonalSumMk (M.wordValue p.shift c (p.word i) a x).fst (0 : OrthogonalSum (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s)))) ∈ B.positiveFieldCocycle.smoothSections := by
    intro i
    have := orthogonalSumMk_mem_smoothSections M hP (isSmoothSection_components_of_mem_smoothSections M hP (hv i)).1 (isSmoothSection_zero M.frameGeometry B.adjointCocycle) (isSmoothSection_zero M.frameGeometry (B.selfDualCocycle B.adjointCocycle))
      (fun a x hx => ⟨by simp [hz i a x hx], rfl, rfl⟩)
    simpa [orthogonalSumMk_zero] using this
  have m2 : ∀ i, (fun a x => orthogonalSumMk (0 : V) (M.wordValue p.shift c (p.word i) a x).snd) ∈ B.positiveFieldCocycle.smoothSections := by
    intro i
    have := orthogonalSumMk_mem_smoothSections M hP (isSmoothSection_zero M.frameGeometry B.positiveActionCocycle) (isSmoothSection_components_of_mem_smoothSections M hP (hv i)).2.1 (isSmoothSection_components_of_mem_smoothSections M hP (hv i)).2.2
      (fun a x hx => ⟨rfl, by simp [hz i a x hx], by simp [hz i a x hx]⟩)
    exact this
  let f : Fin p.numWords ⊕ Fin p.numWords → B.positiveFieldCocycle.smoothSections := Sum.elim (fun i => ⟨_, m1 i⟩) (fun i => ⟨_, m2 i⟩)
  have hEt : LinearMap.range Dm ⊔ Submodule.span ℝ (Set.range f) = ⊤ := by
    refine hE _ le_sup_left fun y hy => ?_
    have h1 : Dp y = 0 := hker y fun χ => hy _ (Submodule.mem_sup_left ⟨χ, rfl⟩)
    have h2 : ∀ j, σ.innerForm 0 y (f j) = 0 := fun j =>
      hy _ (Submodule.mem_sup_right (Submodule.subset_span ⟨j, rfl⟩))
    have h3 := hO y.1 y.2 (fun a x hx => by
      have := hDp y a hx
      rw [h1] at this
      simpa [CompatibleMetric.localDeformationOperator] using this.symm) (fun i => ⟨?_, ?_⟩)
    · ext1; simpa using h3
    · have := h2 (Sum.inl i)
      rw [hL2] at this
      simpa [f, inner_orthogonalSum] using this
    · have := h2 (Sum.inr i)
      rw [hL2] at this
      simpa [f, inner_orthogonalSum] using this
  have hmem : (⟨σ0, hσ0⟩ : B.positiveFieldCocycle.smoothSections) ∈ LinearMap.range Dm ⊔ Submodule.span ℝ (Set.range f) :=
    hEt ▸ Submodule.mem_top
  obtain ⟨y, ⟨χ, rfl⟩, z, hzs, hyz⟩ := Submodule.mem_sup.1 hmem
  obtain ⟨k, hk⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hzs
  refine ⟨χ.1, χ.2, WithLp.toLp 2 (fun i => k (Sum.inl i)), WithLp.toLp 2 (fun i => k (Sum.inr i)), ?_⟩
  intro a x hx
  have e1 : (Dm χ).1 a x + z.1 a x = σ0 a x := congrArg (fun w : B.positiveFieldCocycle.smoothSections => w.1 a x) hyz
  have e2 : z.1 a x = ∑ j, k j • (f j).1 a x := by
    rw [← hk]; simp only [Submodule.coe_sum, Submodule.coe_smul]; rw [Finset.sum_apply, Finset.sum_apply]; rfl
  rw [← e1, hDm χ a hx, e2, Fintype.sum_sum_type]
  simp only [ThickeningChoice.wordCombination, PiLp.toLp_apply, f, Sum.elim_inl, Sum.elim_inr]
  rw [orthogonalSumMk_sum_smul]

end DeformationAdjointSurjectivity

theorem positiveSections_eq_adjointRange_add_thickening [Fact ExistsResolventOnSections] [Fact ExistsCoordinateScale] [Fact SubmoduleGeEllipticRangeEqTop] [Fact DeformationOperatorGlobalProperties] [Fact WordValuesAreSections] [Fact HasSmoothSectionCalculus] :
    ExistsPrimalDecomposition := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ P 𝒜 B M hP p c hp hc hO σ0 hσ0
  exact DeformationAdjointSurjectivity.exists_eqOnTargets_deformationAdjoint_add_thickening M hP p c hp hc hO σ0 hσ0

instance instFactExistsPrimalDecomposition
    [Fact ExistsResolventOnSections] [Fact ExistsCoordinateScale] [Fact SubmoduleGeEllipticRangeEqTop] [Fact DeformationOperatorGlobalProperties] [Fact WordValuesAreSections] [Fact HasSmoothSectionCalculus] : Fact ExistsPrimalDecomposition :=
  ⟨positiveSections_eq_adjointRange_add_thickening⟩

end MonopoleEquations
