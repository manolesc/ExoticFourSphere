import MonopoleEquations.WeightedAnalysis.PerturbedFieldEquation
open scoped Topology ContDiff
open Filter Set MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace GenericRegularity
open ParametrizedGaugeSystem

variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
  [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]
  (𝒢 : ParametrizedGaugeSystem X Y L L' G)

theorem exists_surjective_trivialThickening_linearized [Fact TrivialThickeningPreservesAdmissibility] [Fact OrbitDirectionsEquivariant] {n : ℕ} (σ : Fin n → ℝ → X → Y) {O : Set (ℝ × X)}
    (hV : 𝒢.IsAdmissible) (hO : 𝒢.IsOpenInvariant O) (hOΩ : O ⊆ 𝒢.domain) (hP : ∀ j, 𝒢.IsEquivariantPerturbation O (σ j)) (t ε : ℝ)
    (hε : 0 < ε)
    (hseq : ∀ (x : ℕ → X) (l : ℕ → RealCoordinateSpace n) (l₀ : RealCoordinateSpace n), (∀ i, (t, x i) ∈ O ∧ ‖l i‖ < ε ∧
      𝒢.fieldEquation t (x i) = ∑ j, l i j • σ j t (x i)) → Tendsto l atTop (𝓝 l₀) → ‖l₀‖ < ε →
      ∃ (φ : ℕ → ℕ) (g : ℕ → G) (x₀ : X), StrictMono φ ∧ (t, x₀) ∈ O ∧
        Tendsto (fun i => 𝒢.action t (g i) (x (φ i))) atTop (𝓝 x₀))
    (hspan : ∀ x, (t, x) ∈ O → 𝒢.fieldEquation t x = 0 → ∀ y, ∃ (v : X) (c : RealCoordinateSpace n),
      y = 𝒢.linearizedEquation t x v + ∑ j, c j • σ j t x) :
    ∃ ε₁, 0 < ε₁ ∧ ε₁ ≤ ε ∧ ∀ x (l : RealCoordinateSpace n), (t, x) ∈ O → ‖l‖ < ε₁ →
      𝒢.fieldEquation t x = ∑ j, l j • σ j t x → Function.Surjective ((𝒢.trivialThickening σ O ε).linearizedEquation t (x, l)) := by
  have hTV := (Fact.out : TrivialThickeningPreservesAdmissibility) X Y L L' G 𝒢 n σ O ε hO hOΩ hP
  have h𝒯V : (𝒢.trivialThickening σ O ε).IsAdmissible := (hTV.2 hV).1
  obtain ⟨hgo, -⟩ := SurjectiveThickeningExistence.isOpen_submersiveLocus_and_action_mem 𝒢 hV σ O hO hOΩ hP
  by_contra hcon
  push Not at hcon
  have hc : ∀ i : ℕ, ∃ x, ∃ l : RealCoordinateSpace n, (t, x) ∈ O ∧ ‖l‖ < min ε (1 / ((i : ℝ) + 1)) ∧
      𝒢.fieldEquation t x = ∑ j, l j • σ j t x ∧ ¬ Function.Surjective ((𝒢.trivialThickening σ O ε).linearizedEquation t (x, l)) :=
    fun i => hcon _ (lt_min hε (by positivity)) (min_le_left _ _)
  choose x l hxO hl hF hns using hc
  have hl0 : Tendsto l atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun i => norm_nonneg _) (fun i => ((hl i).trans_le (min_le_right _ _)).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨φ, g, x₀, hφ, hx₀, hy⟩ := hseq x l 0
    (fun i => ⟨hxO i, (hl i).trans_le (min_le_left _ _), hF i⟩) hl0 (by simpa using hε)
  have hZ : ∀ i, 𝒢.fieldEquation t (𝒢.action t (g i) (x (φ i))) =
      ∑ j, (l (φ i)) j • σ j t (𝒢.action t (g i) (x (φ i))) :=
    fun i => fieldEquation_action_eq_sum_of_eq_sum 𝒢 σ hV hOΩ hP (hxO _) _ (hF _) _
  have hx₀F : 𝒢.fieldEquation t x₀ = 0 := by
    have := fieldEquation_eq_sum_of_tendsto 𝒢 σ hV hO hOΩ hP hx₀ _ (l ∘ φ) 0 hy (hl0.comp hφ.tendsto_atTop) hZ
    simpa using this
  have hgood : (t, (x₀, (0 : RealCoordinateSpace n))) ∈ SurjectiveThickeningExistence.submersiveLocus 𝒢 σ O := by
    refine ⟨⟨hx₀, by simp⟩, ?_⟩
    show Function.Surjective ((𝒢.trivialThickening σ O 1).linearizedEquation t (x₀, 0))
    rw [SurjectiveThickeningExistence.surjective_trivialThickening_linearizedEquation_iff 𝒢 σ O 1 t x₀ (SurjectiveThickeningExistence.differentiableAt_fieldEquation_of_mem_domain 𝒢 hV (hOΩ hx₀))
      (fun j => SurjectiveThickeningExistence.differentiableAt_of_isEquivariantPerturbation 𝒢 hO (hP j) hx₀)]
    refine eq_top_iff.2 fun y _ => ?_
    obtain ⟨v, c, rfl⟩ := hspan x₀ hx₀ hx₀F y
    exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨v, rfl⟩) (Submodule.mem_sup_right
      (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)))
  have hw : Tendsto (fun i => (t, (𝒢.action t (g i) (x (φ i)), l (φ i)))) atTop
      (𝓝 (t, (x₀, (0 : RealCoordinateSpace n)))) :=
    tendsto_const_nhds.prodMk_nhds (hy.prodMk_nhds (hl0.comp hφ.tendsto_atTop))
  obtain ⟨i, hi⟩ := (hw.eventually (hgo.mem_nhds hgood)).exists
  have hs : Function.Surjective
      ((𝒢.trivialThickening σ O ε).linearizedEquation t ((𝒢.trivialThickening σ O ε).action t (g i) (x (φ i), l (φ i)))) := hi.2
  exact hns (φ i) (RegularPerturbationExistence.surjective_linearizedEquation_of_surjective_at_action _ h𝒯V
    (show (t, (x (φ i), l (φ i))) ∈ (𝒢.trivialThickening σ O ε).domain from
      ⟨hxO _, (hl _).trans_le (min_le_left _ _)⟩) (g i) hs)

theorem exists_countable_isLiftedChart_cover [Fact BasisSignWellDefined] [Fact HasLiftedCharts] (𝒮 : ParametrizedGaugeSystem X Y L L' G) (hV : 𝒮.IsAdmissible) {r : ℕ}
    {R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace r} (hR : 𝒮.InvariantOrientation r R) [SecondCountableTopology (ℝ × X)]
    (K : Set (ℝ × X)) (hKZ : K ⊆ 𝒮.zeroSet) (hs : ∀ z ∈ K, Function.Surjective (𝒮.linearizedEquation z.1 z.2)) :
    ∃ (ι : Type) (_ : Countable ι) (V : ι → Set (ℝ × RealCoordinateSpace r)) (ψ : ι → ℝ × RealCoordinateSpace r → X),
      (∀ j, 𝒮.IsLiftedChart (V j) (ψ j)) ∧ ∀ z ∈ K, ∃ j, ∃ v ∈ V j, 𝒮.toOrbitSpace z = 𝒮.toOrbitSpace (v.1, ψ j v) := by
  choose V ψ hc v hv hπ using fun (z : K) => RegularPerturbationExistence.exists_liftedChart_of_surjective 𝒮 hV hR (hKZ z.2) (hs z z.2)
  choose O' hO' himg using fun (z : K) => (hc z).exists_isOpen_image_eq_inter (V z) subset_rfl (hc z).isOpen
  obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable (fun z : K => 𝒮.toOrbitSpace ⁻¹' O' z)
    (fun z => (hO' z).preimage continuous_quot_mk)
  have := hTc.to_subtype
  refine ⟨T, inferInstance, fun j => V j.1, fun j => ψ j.1, fun j => hc _, ?_⟩
  intro z hz
  have hmem : z ∈ ⋃ w : K, 𝒮.toOrbitSpace ⁻¹' O' w := by
    refine mem_iUnion.2 ⟨⟨z, hz⟩, ?_⟩
    have : 𝒮.toOrbitSpace z ∈ (fun w => 𝒮.toOrbitSpace (w.1, ψ ⟨z, hz⟩ w)) '' V ⟨z, hz⟩ :=
      ⟨v _, hv _, (hπ _).symm⟩
    rw [himg] at this
    exact this.1
  rw [← hTU] at hmem
  simp only [mem_iUnion] at hmem
  obtain ⟨j, hjT, hzj⟩ := hmem
  have : 𝒮.toOrbitSpace z ∈ O' j ∩ 𝒮.orbitZeroSet := ⟨hzj, z, hKZ hz, rfl⟩
  rw [← himg] at this
  obtain ⟨w, hw, hw'⟩ := this
  exact ⟨⟨j, hjT⟩, w, hw, hw'.symm⟩

theorem volume_image_fibre_critical_eq_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ} {ι : Type} [Countable ι]
    (V : ι → Set (ℝ × RealCoordinateSpace N)) (ψ : ι → ℝ × RealCoordinateSpace N → E × RealCoordinateSpace N)
    (hV : ∀ j, IsOpen (V j)) (hψ : ∀ j, ContDiffOn ℝ ∞ (ψ j) (V j)) (t : ℝ) :
    volume (⋃ j, (fun u' => (ψ j (t, u')).2) ''
      {u | (t, u) ∈ V j ∧ (ContinuousLinearMap.snd ℝ E (RealCoordinateSpace N) ∘L fibreFderiv (ψ j) (t, u)).det = 0}) = 0 := by
  refine measure_iUnion_null fun j => ?_
  refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (f' := fun u => ContinuousLinearMap.snd ℝ E (RealCoordinateSpace N) ∘L fibreFderiv (ψ j) (t, u)) ?_ ?_
  · intro u hu
    exact (RegularPerturbationExistence.contDiffAt_and_hasFDerivAt_snd_fibre (V j) (ψ j) (hV j) (hψ j) t u hu.1).2.hasFDerivWithinAt
  · intro u hu
    exact hu.2

end GenericRegularity
end MonopoleEquations
