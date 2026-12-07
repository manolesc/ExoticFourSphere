import MonopoleEquations.ProductDecompositionDegree.ProductDegreeSignedZeroCount
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace ProductDecompositionDegree
open ParametrizedGaugeSystem ContinuousLinearMap

section
variable {X₁ Y₁ L₁ L₁' Xb Yb Lb Lb' Xs Ys G₁ G : Type}
  [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁]
  [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [CompleteSpace Y₁]
  [NormedAddCommGroup L₁] [NormedSpace ℝ L₁] [CompleteSpace L₁]
  [NormedAddCommGroup L₁'] [NormedSpace ℝ L₁'] [CompleteSpace L₁']
  [NormedAddCommGroup Xb] [NormedSpace ℝ Xb] [CompleteSpace Xb]
  [NormedAddCommGroup Yb] [NormedSpace ℝ Yb] [CompleteSpace Yb]
  [NormedAddCommGroup Lb] [NormedSpace ℝ Lb] [CompleteSpace Lb]
  [NormedAddCommGroup Lb'] [NormedSpace ℝ Lb'] [CompleteSpace Lb']
  [NormedAddCommGroup Xs] [NormedSpace ℝ Xs] [CompleteSpace Xs]
  [NormedAddCommGroup Ys] [NormedSpace ℝ Ys] [CompleteSpace Ys]
  [Group G₁] [Group G]
  {D : NonlinearData X₁ L₁ L₁' Xb Yb Lb Lb' Xs Ys G₁ G} {𝒢₁ : ParametrizedGaugeSystem X₁ Y₁ L₁ L₁' G₁} {t₁ : ℝ}
  {𝒢 : ParametrizedGaugeSystem (X₁ × Xb × Xs) ((Y₁ × Yb × Ys) × RealCoordinateSpace 1) (L₁ × Lb) (L₁' × Lb') G} {t : ℝ}
  {R₁ : ℝ → X₁ →L[ℝ] (Y₁ × L₁') × RealCoordinateSpace 0}
  {R : ℝ → (X₁ × Xb × Xs) →L[ℝ] (((Y₁ × Yb × Ys) × RealCoordinateSpace 1) × (L₁' × Lb')) × RealCoordinateSpace 0}

theorem hasDegree_or_hasDegree_neg_of_isProductDecomposition [Fact ApproximableIsClosedIdeal] [Fact RelativeSignCalculus] [Fact OrbitMapOpenSeparated] [Fact OperationsPreserveAdmissibility] [Fact SignedZeroCountEqSumSigns]
    [Fact SameGermAlongZerosInvariance] [Fact ExistsRegularLinearPerturbation] [Fact DegreeWellDefined] [Fact ProductInvertibleCoulombGauge]
    [Fact ExistsCutoffOperatorFiniteOrbits] [Fact HomotopySystemOriented] [Fact HomotopyZeroSetCompact] [Fact HomotopyDeformationAtRegularEnd] [Fact DeformationHomotopicToSplit] [Fact SplitOperatorRelativeSign]
    (h₁ : 𝒢₁.IsOrientedIndexZero R₁) (h : 𝒢.IsOrientedIndexZero R) (hD : D.IsProductDecomposition 𝒢₁ t₁ 𝒢 t) (n : ℤ) (hn : 𝒢₁.HasDegree R₁ t₁ n) :
    𝒢.HasDegree R t n ∨ 𝒢.HasDegree R t (-n) := by
  have hB₁ := (Fact.out : DegreeWellDefined) X₁ Y₁ L₁ L₁' G₁ 𝒢₁ R₁ h₁ t₁
  by_cases hz : ∃ y, (t₁, y) ∈ 𝒢₁.zeroSet
  swap
  · push_neg at hz
    have hE1 : 𝒢₁.zeroSetOn {t₁} = ∅ := by
      ext z
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hzz
      have e : z = (t₁, z.2) := Prod.ext hzz.2 rfl
      exact hz z.2 (e ▸ hzz.1)
    have hn0 : n = 0 := hB₁.2.2.1 n 0 hn (hB₁.2.1 hE1)
    have hE : 𝒢.zeroSetOn {t} = ∅ := by
      ext z
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hzz
      have e : z = (t, z.2) := Prod.ext hzz.2 rfl
      have hw : (t, z.2) ∈ 𝒢.zeroSet := e ▸ hzz.1
      obtain ⟨hw1, hw2, hw3⟩ := hD.zeroSet_mem_zeroNeighborhood_domain_bounded z.2 hw
      have hF := hD.fieldEquation_eq z.2 hw1 hw3
      rw [show 𝒢.fieldEquation t z.2 = 0 from hw.2] at hF
      have h0 := congrArg (fun p => p.1.1) hF
      exact hz z.2.1 ⟨hw2, by simpa using h0.symm⟩
    left; rw [hn0]; exact ((Fact.out : DegreeWellDefined) _ _ _ _ G 𝒢 R h t).2.1 hE
  obtain ⟨y₀, hy₀⟩ := hz
  have hO'o : IsOpen {y | y ∈ D.zeroNeighborhood ∧ (t₁, y) ∈ 𝒢₁.domain} :=
    hD.zeroNeighborhood_isOpen_invariant.1.inter (h₁.isAdmissible.isOpen_domain.preimage (continuous_const.prodMk continuous_id))
  have hO'i : ∀ x g, x ∈ {y | y ∈ D.zeroNeighborhood ∧ (t₁, y) ∈ 𝒢₁.domain} →
      𝒢₁.action t₁ g x ∈ {y | y ∈ D.zeroNeighborhood ∧ (t₁, y) ∈ 𝒢₁.domain} :=
    fun x g hx => ⟨hD.zeroNeighborhood_isOpen_invariant.2 g x hx.1, h₁.isAdmissible.act_mem_domain t₁ x g hx.2⟩
  have hy₀O' : y₀ ∈ {y | y ∈ D.zeroNeighborhood ∧ (t₁, y) ∈ 𝒢₁.domain} := ⟨hD.base_zeroSet_subset_zeroNeighborhood y₀ hy₀, hy₀.1⟩
  have hS := ((Fact.out : OperationsPreserveAdmissibility) X₁ Y₁ L₁ L₁' G₁ 𝒢₁ h₁.isAdmissible).2.2.2.2
  obtain ⟨hv', ha', ho', htr'⟩ := hS t₁ (0 : X₁ → Y₁) _ hO'o hO'i (fun x hx => hx.2)
    contDiffOn_const (fun x g _ => by simp)
    (fun x _ => by rw [show fderiv ℝ (0 : X₁ → Y₁) x = 0 by simp]; exact isFiniteRankLimit_zero)
  have hg' : (𝒢₁.linearPerturbationAt t₁ (0 : X₁ → Y₁) {y | y ∈ D.zeroNeighborhood ∧ (t₁, y) ∈ 𝒢₁.domain}).IsOrientedIndexZero (fun _ => R₁ t₁) :=
    ⟨hv', ha' h₁.cutoffPerturbable, ho' 0 R₁ h₁.invariantOrientation⟩
  have hm : 𝒢₁.HasSameGermAlongZeros R₁ t₁ (𝒢₁.linearPerturbationAt t₁ (0 : X₁ → Y₁) {y | y ∈ D.zeroNeighborhood ∧ (t₁, y) ∈ 𝒢₁.domain})
      (fun _ => R₁ t₁) 0 :=
    { action_eq := rfl, configurationAction_eq := rfl, equationAction_eq := rfl, gaugeFixingAction_eq := rfl, expMap_eq := rfl
      actsTrivially_iff := fun g => (htr' ⟨y₀, hy₀O'⟩ g).symm
      orientation_eq := rfl
      exists_isOpen_invariant_germ_eq := ⟨_, hO'o, hO'i, fun x hx => ⟨hx.2, ⟨Set.mem_univ _, hx⟩,
          by show _ = 𝒢₁.fieldEquation t₁ x + (0 : ℝ) • (0 : X₁ → Y₁) x; simp, rfl⟩,
        fun x hx => ⟨hD.base_zeroSet_subset_zeroNeighborhood x hx, hx.1⟩, fun x hx => hx.1.2⟩ }
  have hMA := ((Fact.out : SameGermAlongZerosInvariance) X₁ Y₁ L₁ L₁' G₁ 𝒢₁ h₁.isAdmissible R₁ t₁).2.2 _ _ 0 hv' hm
  have hn' := hMA.2.2.2.2.2 n hn
  have hB' := (Fact.out : DegreeWellDefined) X₁ Y₁ L₁ L₁' G₁ _ _ hg' 0
  have hc' := hB'.2.2.2.1.2 ⟨n, hn'⟩
  obtain ⟨σ, O, hOo, hOi, hOΩ, hOZ, hσs, hσe, hσc, hcF, hrF⟩ :=
    (Fact.out : ExistsRegularLinearPerturbation) X₁ Y₁ L₁ L₁' G₁ _ _ hg' 0 hc'
  have hn2 := hB'.2.2.1 n _ hn' (hB'.2.2.2.2.2 σ O hOo hOi hOΩ hOZ hσs hσe hσc hcF hrF)
  rw [linearPerturbationAt_linearPerturbationAt_zero] at hcF hrF hn2
  have hF : D.IsAdmissiblePerturbation 𝒢₁ t₁ σ O :=
    { isOpen := hOo, action_mem := hOi, subset_domain := fun x hx => ⟨(hOΩ x hx).2.2, (hOΩ x hx).2.1⟩
      zeroSet_subset := fun x hx => hOZ x ⟨⟨Set.mem_univ _, hD.base_zeroSet_subset_zeroNeighborhood x hx, hx.1⟩,
        by show 𝒢₁.fieldEquation t₁ x + (0 : ℝ) • (0 : X₁ → Y₁) x = 0; simpa using hx.2⟩
      contDiffOn := hσs, equivariant := hσe, isFiniteRankLimit_fderiv := hσc }
  obtain ⟨hv2, ha2, ho2, -⟩ := hS t₁ σ O hOo hOi (fun x hx => (hOΩ x hx).2.2) hσs hσe hσc
  obtain ⟨κ, hκ, hd⟩ := exists_hasDegree_sign_mul_signedZeroCount h₁ h hD hF ⟨y₀, hF.zeroSet_subset y₀ hy₀⟩ ⟨hv2, ha2 h₁.cutoffPerturbable, ho2 0 R₁ h₁.invariantOrientation⟩
    hcF hrF
  have hn3 : n = (𝒢₁.linearPerturbationAt t₁ σ O).signedZeroCount (fun _ => R₁ t₁) 1 := hn2
  rw [← hn3] at hd
  rcases hκ with rfl | rfl
  · left; simpa using hd
  · right; simpa using hd

end
end ProductDecompositionDegree

theorem degreeProductFormula_holds [Fact ApproximableIsClosedIdeal] [Fact RelativeSignCalculus] [Fact OrbitMapOpenSeparated] [Fact OperationsPreserveAdmissibility] [Fact SignedZeroCountEqSumSigns]
    [Fact SameGermAlongZerosInvariance] [Fact ExistsRegularLinearPerturbation] [Fact DegreeWellDefined] [Fact ProductInvertibleCoulombGauge]
    [Fact ExistsCutoffOperatorFiniteOrbits] [Fact HomotopySystemOriented] [Fact HomotopyZeroSetCompact] [Fact HomotopyDeformationAtRegularEnd] [Fact DeformationHomotopicToSplit] [Fact SplitOperatorRelativeSign] : DegreeProductFormula := by
  intro X₁ _ _ _ Y₁ _ _ _ L₁ _ _ _ L₁' _ _ _ Xb _ _ _ Yb _ _ _ Lb _ _ _ Lb' _ _ _ Xs _ _ _ Ys _ _ _
    G₁ G _ _ D 𝒢₁ t₁ 𝒢 t R₁ R h₁ h hD n hn
  exact ProductDecompositionDegree.hasDegree_or_hasDegree_neg_of_isProductDecomposition h₁ h hD n hn

instance instFactProductDegree
    [Fact ApproximableIsClosedIdeal] [Fact RelativeSignCalculus] [Fact OrbitMapOpenSeparated] [Fact OperationsPreserveAdmissibility] [Fact SignedZeroCountEqSumSigns]
    [Fact SameGermAlongZerosInvariance] [Fact ExistsRegularLinearPerturbation] [Fact DegreeWellDefined] [Fact ProductInvertibleCoulombGauge]
    [Fact ExistsCutoffOperatorFiniteOrbits] [Fact HomotopySystemOriented] [Fact HomotopyZeroSetCompact] [Fact HomotopyDeformationAtRegularEnd] [Fact DeformationHomotopicToSplit] [Fact SplitOperatorRelativeSign] : Fact DegreeProductFormula :=
  ⟨degreeProductFormula_holds⟩

end MonopoleEquations
