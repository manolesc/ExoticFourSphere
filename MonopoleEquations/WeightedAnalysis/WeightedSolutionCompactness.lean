import MonopoleEquations.WeightedAnalysis.GenericPerturbations
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace WeightedSolutionCompactness
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

theorem norm_lt_sqrt_three_add_of_near [Fact SeedReferenceProperties] {δ : ℝ} {v : MatterSpace} (h : NearBasePointOrbit δ v) : ‖v‖ < √3 + δ := by
  obtain ⟨g, hg, hv⟩ := h
  have h3 : ‖basePointSpinor‖ = √3 := by
    rw [← (Fact.out : SeedReferenceProperties).2.2.1, Real.sqrt_sq (norm_nonneg _)]
  have hn : ‖bifundamentalDoubletFirstRep.groupAction g basePointSpinor‖ = ‖basePointSpinor‖ := (show bifundamentalDoubletFirstRep.IsQuaternionicUnitary from QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary).norm_groupAction hg basePointSpinor
  have := norm_sub_norm_le v (bifundamentalDoubletFirstRep.groupAction g basePointSpinor)
  rw [hn, h3] at this
  linarith

theorem section_ext_of_eqOn_puncturedPlane {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {σ : W →L[ℝ] W}
    {u v : rapidEquivariantSubmodule σ} (h : ∀ z ∈ WeightedPuncturedPlane.originComplement, u.1 z = v.1 z) : u = v := by
  apply Subtype.ext
  funext z
  by_cases hz : z = 0
  · subst hz; rw [u.2.2.1, v.2.2.1]
  · exact h z (by simp [WeightedPuncturedPlane.originComplement, hz])

theorem nonlinearRepresentation_unique {D : CouplingPath} {e : ℂ → BoundedPolynomialMap} {N N' : ℝ → rapidEquivariantSubmodule fieldNegationSymmetry → rapidEquivariantSubmodule equationNegationSymmetry}
    {DN DN' : ℝ → rapidEquivariantSubmodule fieldNegationSymmetry → rapidEquivariantSubmodule fieldNegationSymmetry →ₗ[ℝ] rapidEquivariantSubmodule equationNegationSymmetry} (h : D.RepresentsPerturbation e N DN) (h' : D.RepresentsPerturbation e N' DN') :
    N = N' ∧ DN = DN' :=
  ⟨funext fun s => funext fun u => section_ext_of_eqOn_puncturedPlane fun z hz => by rw [h.perturbation_apply s u z hz, h'.perturbation_apply s u z hz],
    funext fun s => funext fun u => LinearMap.ext fun v => section_ext_of_eqOn_puncturedPlane fun z hz => by
      rw [h.perturbationDeriv_apply s u v z hz, h'.perturbationDeriv_apply s u v z hz]⟩

theorem linearCombination_zero {n : ℕ} (e : Fin n → ℂ → BoundedPolynomialMap) : linearCombination (0 : RealCoordinateSpace n) e = 0 := by
  funext z; simp [linearCombination]

theorem linearCombination_fin_zero (l : RealCoordinateSpace 0) (e : Fin 0 → ℂ → BoundedPolynomialMap) : linearCombination l e = 0 := by
  funext z; simp [linearCombination]

def emptyPolynomialFamily : Fin 0 → ℂ → BoundedPolynomialMap := fun j => j.elim0
def emptyNonlinearFamily : Fin 0 → ℝ → rapidEquivariantSubmodule fieldNegationSymmetry → rapidEquivariantSubmodule equationNegationSymmetry := fun j => j.elim0
def emptyNonlinearDerivFamily : Fin 0 → ℝ → rapidEquivariantSubmodule fieldNegationSymmetry → rapidEquivariantSubmodule fieldNegationSymmetry →ₗ[ℝ] rapidEquivariantSubmodule equationNegationSymmetry := fun j => j.elim0

theorem exists_normalizedSection_of_weightedBounds [Fact SectionVariationCorrespondence] [Fact WeightedGaugeGroupAction] [Fact RealizationFieldEquationFormulas] (D : CouplingPath) (hD : D.IsAdmissible) (𝒮 : D.GaugeSliceSystem)
    (h𝒮 : D.IsConcreteRealization 𝒮) {d : ℝ} (hd : 0 < d) (C : ℕ → ℝ) : ∃ C' : ℕ → ℝ, ∀ (s : ℝ) (g : ℂ → GaugeAmbientAlgebra 2 2)
      (c : ℂ → FieldSpace), WeightedGauge (D.torusParameter s) g → WeightedConfiguration (D.weightParameter s) (D.torusParameter s) c →
      (∀ j, WeightedBounds (D.weightParameter s) d j (C j) (planarGaugeAction (warpedMetric (D.weightParameter s)) g c - referenceConfiguration (D.weightParameter s) (D.torusParameter s))) →
      ∃ u : rapidEquivariantSubmodule fieldNegationSymmetry, (∀ z ∈ WeightedPuncturedPlane.originComplement, D.configuration s u.1 z = planarGaugeAction (warpedMetric (D.weightParameter s)) g c z) ∧
        ∀ k, 𝒮.configScale.levelNorm k u ≤ C' k := by
  have hV := (Fact.out : SectionVariationCorrespondence) D hD 𝒮 h𝒮
  have hM := (Fact.out : RealizationFieldEquationFormulas) D hD 𝒮 h𝒮
  choose C' hC' using fun k => hV.2.1 d hd C k
  refine ⟨C', fun s g c hg hc hb => ?_⟩
  have hmem : D.weightParameter s ∈ Icc (0 : ℝ) 1 := (hD.path_isAdmissible.admissibleAt s).mem_unitInterval
  have hgc : WeightedConfiguration (D.weightParameter s) (D.torusParameter s) (planarGaugeAction (warpedMetric (D.weightParameter s)) g c) :=
    ((Fact.out : WeightedGaugeGroupAction) _ hmem (D.torusParameter s)).2.2.2.1 g c hg hc
  choose u hu1 hu2 using fun k => hC' k s _ hgc.contDiffOn hgc.eq_act_apply_neg hb
  have huniq : ∀ k, u k = u 0 := fun k => (hM s (u k)).2.2.1 (u 0) fun z hz => by
    show D.referenceConfigurationAt s z + D.variation s (u k).1 z = D.referenceConfigurationAt s z + D.variation s (u 0).1 z
    rw [hu1 k z hz, hu1 0 z hz]
  refine ⟨u 0, fun z hz => ?_, fun k => huniq k ▸ hu2 k⟩
  show D.referenceConfigurationAt s z + D.variation s (u 0).1 z = _
  rw [hu1 0 z hz]
  show referenceConfiguration (D.weightParameter s) (D.torusParameter s) z + (planarGaugeAction (warpedMetric (D.weightParameter s)) g c z - referenceConfiguration (D.weightParameter s) (D.torusParameter s) z) = _
  abel

theorem exists_subseq_bounded_gaugeAct_of_boundedWeightedSolution [Fact SectionVariationCorrespondence] [Fact WeightedGaugeLifts] [Fact WeightedGaugeGroupAction] [Fact RealizationFieldEquationFormulas]
    (D : CouplingPath) (hD : D.IsAdmissible) (𝒮 : D.GaugeSliceSystem) (h𝒮 : D.IsConcreteRealization 𝒮) {R₁ ε : ℝ} {n : ℕ} {e : Fin n → ℂ → BoundedPolynomialMap}
    (hε : ∀ p : PlanarFieldEquations.ParameterPath, p.IsAdmissible → ∀ (s : ℕ → ℝ) (l : ℕ → RealCoordinateSpace n) (c : ℕ → ℂ → FieldSpace), (∀ i, ‖l i‖ < ε) →
      (∀ i, BoundedWeightedSolution D.firstCoupling D.secondCoupling (p.tauAt (s i)) (p.exponentsAt (s i)) R₁ (linearCombination (l i) e) (c i)) →
      ∃ (φ : ℕ → ℕ) (g : ℕ → ℂ → GaugeAmbientAlgebra 2 2) (d : ℝ) (C : ℕ → ℝ), StrictMono φ ∧ 0 < d ∧ ∀ i,
        WeightedGauge (p.exponentsAt (s (φ i))) (g i) ∧ ∀ j, WeightedBounds (p.tauAt (s (φ i))) d j (C j)
          (planarGaugeAction (warpedMetric (p.tauAt (s (φ i)))) (g i) (c (φ i)) - referenceConfiguration (p.tauAt (s (φ i))) (p.exponentsAt (s (φ i)))))
    (t : ℕ → ℝ) (l : ℕ → RealCoordinateSpace n) (u : ℕ → rapidEquivariantSubmodule fieldNegationSymmetry) (hl : ∀ i, ‖l i‖ < ε)
    (hu : ∀ i, BoundedWeightedSolution D.firstCoupling D.secondCoupling (D.weightParameter (t i)) (D.torusParameter (t i)) R₁ (linearCombination (l i) e) (D.configuration (t i) (u i).1)) :
    ∃ (φ : ℕ → ℕ) (g : ℕ → D.FibreAlgebraSectionSpace) (C : ℕ → ℝ), StrictMono φ ∧ ∀ i, g i ∈ 𝒮.gaugeGroup ∧
      ∀ k, 𝒮.configScale.levelNorm k (𝒮.gaugeAct (t (φ i)) (g i) (u (φ i))) ≤ C k := by
  obtain ⟨φ, g, d, C, hφ, hd, hg⟩ := hε D.path hD.path_isAdmissible t l (fun i => D.configuration (t i) (u i).1) hl hu
  obtain ⟨C', hC'⟩ := exists_normalizedSection_of_weightedBounds D hD 𝒮 h𝒮 hd C
  have key : ∀ i, ∃ g' ∈ 𝒮.gaugeGroup, ∀ k, 𝒮.configScale.levelNorm k (𝒮.gaugeAct (t (φ i)) g' (u (φ i))) ≤ C' k := by
    intro i
    have hc : WeightedConfiguration (D.weightParameter (t (φ i))) (D.torusParameter (t (φ i))) (D.configuration (t (φ i)) (u (φ i)).1) :=
      (((Fact.out : SectionVariationCorrespondence) D hD 𝒮 h𝒮).1 (t (φ i)) (u (φ i))).2
    obtain ⟨u', hu'1, hu'2⟩ := hC' (t (φ i)) (g i) _ (hg i).1 hc (hg i).2
    obtain ⟨g', hg', hact⟩ :=
      (Fact.out : WeightedGaugeLifts) D hD 𝒮 h𝒮 (t (φ i)) (g i) (u (φ i)) u' (hg i).1 hu'1
    exact ⟨g', hg', fun k => hact ▸ hu'2 k⟩
  choose g' hg' hk using key
  exact ⟨φ, g', C', hφ, fun i => ⟨hg' i, hk i⟩⟩
end WeightedSolutionCompactness

open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath WeightedSolutionCompactness

theorem solutionCompactness_holds [Fact SolutionsNearOrbitAtInfinity] [Fact CompactnessAlongPaths] [Fact SectionVariationCorrespondence] [Fact WeightedGaugeLifts] [Fact ZeroRegularityCorrespondence]
    [Fact SpinorBoundDomainOpen] [Fact PerturbationRepresentable] [Fact RealizationFieldEquationFormulas] [Fact WeightedGaugeGroupAction] [Fact SeedReferenceProperties] : SolutionCompactness := by
  intro t₀ t'
  by_cases ht : 1 ≤ t₀ ∧ 2 < t'
  swap
  · exact ⟨2, le_rfl, fun D hD _ _ h0 h1 => absurd ⟨h0 ▸ hD.one_le_firstCoupling, h1 ▸ hD.two_lt_secondCoupling⟩ ht⟩
  have hs3 : √3 < 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  set δ : ℝ := (2 - √3) / 2 with hδdef
  have hδ : 0 < δ := by rw [hδdef]; linarith
  obtain ⟨RP, hRP, hP1, hnear⟩ := (Fact.out : SolutionsNearOrbitAtInfinity) t₀ t' ht.1 ht.2 δ hδ
  obtain ⟨RC, hRC, hC⟩ := (Fact.out : CompactnessAlongPaths) t₀ t' ht.1 ht.2
  refine ⟨max RP RC, le_trans hRP (le_max_left _ _), ?_⟩
  intro D hD 𝒮 h𝒮 h0 h1
  subst h0 h1
  have hZ := (Fact.out : ZeroRegularityCorrespondence) D hD 𝒮 h𝒮
  have hfar : ∀ s (u : rapidEquivariantSubmodule fieldNegationSymmetry), WeightedSolution D.firstCoupling D.secondCoupling (D.weightParameter s) (D.torusParameter s) 0 (D.configuration s u.1) →
      ∀ z : ℂ, RP ≤ ‖z‖ → ‖(D.configuration s u.1 z).snd‖ < 2 := by
    intro s u hw z hz
    have := norm_lt_sqrt_three_add_of_near (hP1 (D.weightParameter s) (D.torusParameter s) _ (hD.path_isAdmissible.admissibleAt s) hw z hz)
    linarith
  have hcpt : ∀ S, 𝒮.IsUnperturbedZeroCompact S := by
    intro S
    obtain ⟨εC, hεC, hCc⟩ := hC (max RP RC) (le_max_right _ _) 0 0 emptyPolynomialFamily (fun j => j.elim0)
    refine ⟨⟨1, one_pos, fun _ _ _ _ _ _ _ _ => trivial⟩, fun t l u h => ?_⟩
    refine exists_subseq_bounded_gaugeAct_of_boundedWeightedSolution D hD 𝒮 h𝒮 hCc t (fun _ => 0) u (fun _ => by simpa using hεC) fun i => ?_
    have hF : 𝒮.equation (t i) (u i) = 0 := by simpa using (h i).2.2.2
    have hw := ((hZ 2 le_rfl 0 0 emptyPolynomialFamily emptyNonlinearFamily emptyNonlinearDerivFamily (fun j => j.elim0) (fun j => j.elim0) (t i) 0 (u i)).1).1
      (by simp [hF])
    rw [linearCombination_fin_zero] at hw
    refine ⟨by rw [linearCombination_fin_zero]; exact hw, fun z hz => (hfar _ _ hw z (le_trans (le_max_left _ _) hz)).le⟩
  refine ⟨hcpt _, fun s => hcpt _, ?_⟩
  intro R₁ hR₁ R₂ n e N DN hpert hrep
  have hRPR : RP ≤ R₁ := le_trans (le_max_left _ _) hR₁
  have hRCR : RC ≤ R₁ := le_trans (le_max_right _ _) hR₁
  have hR2 : 2 ≤ R₁ := le_trans hRP hRPR
  obtain ⟨εP, hεP, hP⟩ := hnear R₁ hRPR R₂ n e hpert
  obtain ⟨εC, hεC, hCc⟩ := hC R₁ hRCR R₂ n e hpert
  have hZe := hZ R₁ hR2 R₂ n e N DN hpert hrep
  have hdom := (Fact.out : SpinorBoundDomainOpen) D hD 𝒮 h𝒮 R₁ hR2
  obtain ⟨ε', hε', hcont⟩ := hdom.2.2 δ hδ
  have hiff : ∀ s (l : RealCoordinateSpace n), ‖l‖ < εP → ∀ u, 𝒮.IsPerturbedZero N (D.spinorBoundDomain R₁) s l u ↔
      BoundedWeightedSolution D.firstCoupling D.secondCoupling (D.weightParameter s) (D.torusParameter s) R₁ (linearCombination l e) (D.configuration s u.1) := by
    intro s l hl u
    constructor
    · rintro ⟨hu, hF⟩
      exact ⟨(hZe s l u).1.1 hF, fun z hz => (((hdom.2.1 s u).1 hu) z hz).le⟩
    · intro hN
      refine ⟨(hdom.2.1 s u).2 fun z hz => ?_, (hZe s l u).1.2 hN.1⟩
      have := norm_lt_sqrt_three_add_of_near (hP (D.weightParameter s) (D.torusParameter s) l _ (hD.path_isAdmissible.admissibleAt s) hl hN z (le_trans hRPR hz))
      linarith
  have hmin1 : ∀ {x : ℝ}, x < min εP εC → x < εP := fun h => lt_of_lt_of_le h (min_le_left _ _)
  have hmin2 : ∀ {x : ℝ}, x < min εP εC → x < εC := fun h => lt_of_lt_of_le h (min_le_right _ _)
  refine ⟨min εP εC, lt_min hεP hεC, fun s => ⟨fun j => ?_, hdom.1, fun u hF => ?_, lt_min hεP hεC,
    ⟨⟨ε', hε', fun t _ l hl u hu u' hu' => ?_⟩, fun t l u h => ?_⟩⟩,
    fun s l hl => ⟨hiff s l (hmin1 hl), fun c hc => ?_⟩⟩
  · obtain ⟨N', DN', hr', hp'⟩ := (Fact.out : PerturbationRepresentable) D hD 𝒮 h𝒮 R₁ R₂ (e j) hR2 (hpert j)
    obtain ⟨h1, h2⟩ := nonlinearRepresentation_unique (hrep j) hr'
    rw [h1, h2]; exact hp'
  · have hw := (hZe s 0 u).1.1 (by simp [hF])
    rw [linearCombination_zero] at hw
    exact (hdom.2.1 s u).2 fun z hz => hfar s u hw z (le_trans hRPR hz)
  · have hN := (hiff t l (hmin1 hl) u).1 hu
    refine (hdom.2.1 t u').2 fun z hz => ?_
    have h1 := norm_lt_sqrt_three_add_of_near (hP (D.weightParameter t) (D.torusParameter t) l _ (hD.path_isAdmissible.admissibleAt t) (hmin1 hl) hN z (le_trans hRPR hz))
    have h2 := hcont t u u' hu' z (by linarith)
    have h3 := norm_sub_norm_le (D.configuration t u'.1 z).snd (D.configuration t u.1 z).snd
    linarith
  · exact exists_subseq_bounded_gaugeAct_of_boundedWeightedSolution D hD 𝒮 h𝒮 hCc t l u (fun i => hmin2 (h i).2.1)
      (fun i => (hiff (t i) (l i) (hmin1 (h i).2.1) (u i)).1 (h i).2.2)
  · obtain ⟨φ, g, d, C, -, hd, hg⟩ := hCc D.path hD.path_isAdmissible (fun _ => s) (fun _ => l) (fun _ => c)
      (fun _ => hmin2 hl) (fun _ => hc)
    obtain ⟨C', hC'⟩ := exists_normalizedSection_of_weightedBounds D hD 𝒮 h𝒮 hd C
    obtain ⟨u, hu, -⟩ := hC' s (g 0) c (hg 0).1 hc.1.weightedConfiguration (hg 0).2
    exact ⟨u, g 0, (hg 0).1, fun z hz => hu z hz⟩

instance instFactModuliSpaceCompact
    [Fact SolutionsNearOrbitAtInfinity] [Fact CompactnessAlongPaths] [Fact SectionVariationCorrespondence] [Fact WeightedGaugeLifts] [Fact ZeroRegularityCorrespondence]
    [Fact SpinorBoundDomainOpen] [Fact PerturbationRepresentable] [Fact RealizationFieldEquationFormulas] [Fact WeightedGaugeGroupAction] [Fact SeedReferenceProperties] : Fact SolutionCompactness :=
  ⟨solutionCompactness_holds⟩
end MonopoleEquations
