import MonopoleEquations.RadialAndCylinderGauges.CylinderCoverGluing
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations

theorem WindingClassMonotonicity.hasWindingClass_of_le {w R δ δ' : ℝ} {Φ : ℂ → MatterSpace} (h : δ ≤ δ') (hc : HasWindingClass w R δ Φ) : HasWindingClass w R δ' Φ := by
  obtain ⟨g, hg, hu, h1, h2⟩ := hc
  exact ⟨g, hg, hu, fun θ hθ => (h1 θ hθ).trans_le h, h2⟩

theorem uPlaneSolutionNormalForm_holds [Fact SolutionNormalForm] [Fact BranchedExtensionClass] [Fact SolutionsNearOrbitAtInfinity] [Fact SignClassWellDefined] [Fact TypeClassificationProperties] [Fact AdmissiblePerturbationOperations] :
    UPlaneSolutionNormalForm := by
  intro t₀ t' ht₀ ht'
  obtain ⟨δ₁, hδ₁, K, hK, hG⟩ := (Fact.out : BranchedExtensionClass)
  obtain ⟨δ₂, hδ₂, K₂, -, hA⟩ := (Fact.out : SignClassWellDefined)
  have hδ : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
  obtain ⟨R₀, hR₀, -, hN⟩ := (Fact.out : SolutionsNearOrbitAtInfinity) t₀ t' ht₀ ht' (min δ₁ δ₂ / K) (div_pos hδ (by linarith))
  refine ⟨min δ₁ δ₂, hδ, R₀, hR₀, fun R₁ hR₁ R₂ N e he => ?_⟩
  obtain ⟨ε, hε, hN⟩ := hN R₁ hR₁ R₂ N e he
  refine ⟨ε, hε, fun l hl δ hδle h cU hU hC => ?_⟩
  have hP := (Fact.out : AdmissiblePerturbationOperations).1 R₁ R₂ (-Real.pi) N e l he
  have h2 : (2 : ℝ) ≤ R₁ := le_trans hR₀ hR₁
  obtain ⟨y, hy, c, cU', hS, hE, hUE⟩ := (Fact.out : SolutionNormalForm) t₀ t' ht₀ ht' R₁ R₂ (linearCombination l e) h2 hP h cU hU
  obtain ⟨-, -, h3, -⟩ := (Fact.out : TypeClassificationProperties)
  obtain ⟨-, hgood, hsign, -, hiff⟩ := h3 y hy
  have hnear := hN 0 y l c hgood hl hS
  have hc1 := hG (min δ₁ δ₂) hδ (min_le_left _ _) R₁ (by linarith) y hy c cU' hS.1.weightedConfiguration hE
    (fun z hz => hnear z (le_trans hR₁ hz))
  obtain ⟨g, hg, rfl⟩ := hUE
  obtain ⟨a1, -, -⟩ := hA (min δ₁ δ₂) (min_le_right _ _) (R₁ ^ (2 / 3 : ℝ)) (fun u => (planarGaugeAction branchedCoverMetric g cU' u).snd)
  obtain ⟨-, a2, -⟩ := hA (min δ₁ δ₂) (min_le_right _ _) (R₁ ^ (2 / 3 : ℝ)) (fun u => (cU' u).snd)
  have hc2 := a2 (typeClassSign y) g (contDiffOn_univ.1 hg.contDiffOn).continuous (fun u => hg.mem_unitary u (Set.mem_univ u)) hc1
  have hw : typeClassSign y = 1 := a1 (typeClassSign y) 1 hsign (Or.inl rfl) hc2 (WindingClassMonotonicity.hasWindingClass_of_le hδle hC)
  exact ⟨y, hiff.2 hw, c, cU', hS, hE, g, hg, rfl⟩

instance instFactUPlaneSolutionNormalForm
    [Fact SolutionNormalForm] [Fact BranchedExtensionClass] [Fact SolutionsNearOrbitAtInfinity] [Fact SignClassWellDefined] [Fact TypeClassificationProperties] [Fact AdmissiblePerturbationOperations] : Fact UPlaneSolutionNormalForm :=
  ⟨uPlaneSolutionNormalForm_holds⟩
end MonopoleEquations
