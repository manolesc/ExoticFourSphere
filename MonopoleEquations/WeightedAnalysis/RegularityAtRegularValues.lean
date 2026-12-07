import MonopoleEquations.WeightedAnalysis.CriticalValuesMeasureZero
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

theorem isRegularAt_of_not_mem_criticalValues [Fact TrivialThickeningPreservesAdmissibility] [Fact OrbitDirectionsEquivariant] [Fact OperationsPreserveAdmissibility] [Fact OrbitMapOpenSeparated] {n : ℕ}
    (σ : Fin n → ℝ → X → Y) {O : Set (ℝ × X)}
    (hV : 𝒢.IsAdmissible) (hO : 𝒢.IsOpenInvariant O) (hOΩ : O ⊆ 𝒢.domain) (hP : ∀ j, 𝒢.IsEquivariantPerturbation O (σ j)) (t ε ε₁ : ℝ)
    (hε₁ : ε₁ ≤ ε)
    (hseq : ∀ (x : ℕ → X) (l : ℕ → RealCoordinateSpace n) (l₀ : RealCoordinateSpace n), (∀ i, (t, x i) ∈ O ∧ ‖l i‖ < ε ∧
      𝒢.fieldEquation t (x i) = ∑ j, l i j • σ j t (x i)) → Tendsto l atTop (𝓝 l₀) → ‖l₀‖ < ε →
      ∃ (φ : ℕ → ℕ) (g : ℕ → G) (x₀ : X), StrictMono φ ∧ (t, x₀) ∈ O ∧
        Tendsto (fun i => 𝒢.action t (g i) (x (φ i))) atTop (𝓝 x₀))
    (hsurj : ∀ x (l : RealCoordinateSpace n), (t, x) ∈ O → ‖l‖ < ε₁ → 𝒢.fieldEquation t x = ∑ j, l j • σ j t x →
      Function.Surjective ((𝒢.trivialThickening σ O ε).linearizedEquation t (x, l)))
    {ι : Type} (V : ι → Set (ℝ × RealCoordinateSpace n)) (ψ : ι → ℝ × RealCoordinateSpace n → X × RealCoordinateSpace n)
    (hch : ∀ j, (𝒢.trivialThickening σ O ε).IsLiftedChart (V j) (ψ j))
    (hcov : ∀ z ∈ (𝒢.trivialThickening σ O ε).zeroSet, z.1 = t → ‖z.2.2‖ < ε₁ →
      ∃ j, ∃ v ∈ V j, (𝒢.trivialThickening σ O ε).toOrbitSpace z = (𝒢.trivialThickening σ O ε).toOrbitSpace (v.1, ψ j v))
    (l : RealCoordinateSpace n) (hl : ‖l‖ < ε₁)
    (hreg : l ∉ ⋃ j, (fun u' => (ψ j (t, u')).2) ''
      {u | (t, u) ∈ V j ∧ (ContinuousLinearMap.snd ℝ X (RealCoordinateSpace n) ∘L fibreFderiv (ψ j) (t, u)).det = 0}) :
    (𝒢.withFieldEquation (fun t x => 𝒢.fieldEquation t x - ∑ j, l j • σ j t x) O).IsRegularAt t := by
  have hTV := (Fact.out : TrivialThickeningPreservesAdmissibility) X Y L L' G 𝒢 n σ O ε hO hOΩ hP
  have h𝒯V : (𝒢.trivialThickening σ O ε).IsAdmissible := (hTV.2 hV).1
  set 𝒯 := 𝒢.trivialThickening σ O ε with h𝒯
  set 𝒢' := 𝒢.withFieldEquation (fun t x => 𝒢.fieldEquation t x - ∑ j, l j • σ j t x) O with h𝒢'
  have h𝒢'V : 𝒢'.IsAdmissible := isAdmissible_withFieldEquation_sub_sum 𝒢 σ hV hO hOΩ hP l
  have hQ := ((Fact.out : OrbitMapOpenSeparated) _ _ _ _ _ 𝒯 h𝒯V).2.2.1
  have hlε : ‖l‖ < ε := hl.trans_le hε₁
  have rep : ∀ x, (t, x) ∈ O → 𝒢.fieldEquation t x = ∑ j, l j • σ j t x → ∃ j u, (t, u) ∈ V j ∧
      𝒯.toOrbitSpace (t, (x, l)) = 𝒯.toOrbitSpace (t, ψ j (t, u)) ∧ (ψ j (t, u)).2 = l ∧
      (ContinuousLinearMap.snd ℝ X (RealCoordinateSpace n) ∘L fibreFderiv (ψ j) (t, u)).det ≠ 0 := by
    intro x hx hF
    have hz : (t, (x, l)) ∈ 𝒯.zeroSet := ⟨⟨hx, hlε⟩, sub_eq_zero.2 hF⟩
    obtain ⟨j, ⟨p₁, p₂⟩, hv, hπ⟩ := hcov _ hz rfl hl
    obtain ⟨h1, g, h2⟩ := (hQ _ _).1 hπ
    have hv1 : p₁ = t := h1
    rw [hv1] at hv hπ h2
    have hψl : (ψ j (t, p₂)).2 = l := congrArg Prod.snd h2
    refine ⟨j, p₂, hv, hπ, hψl, fun hdet => hreg ?_⟩
    exact mem_iUnion.2 ⟨j, p₂, ⟨hv, hdet⟩, hψl⟩
  have hsurjZ : ∀ x, (t, x) ∈ 𝒢'.zeroSet → Function.Surjective (𝒢'.linearizedEquation t x) := by
    intro x hx
    have hxO : (t, x) ∈ O := hx.1
    have hxF : 𝒢.fieldEquation t x = ∑ j, l j • σ j t x := sub_eq_zero.1 hx.2
    obtain ⟨j, u, hu, hπ, hψl, hdet⟩ := rep x hxO hxF
    obtain ⟨-, g, h2⟩ := (hQ _ _).1 hπ
    have h2' : ψ j (t, u) = (𝒢.action t g x, l) := h2
    have hb := (hch j).isBasis_fibreDeriv (t, u) hu
    have hker : ∀ c, 𝒯.linearizedEquation t (ψ j (t, u)) (fibreFderiv (ψ j) (t, u) c) = 0 := by
      intro c
      have : fibreFderiv (ψ j) (t, u) c ∈ (𝒯.linearizedEquation t (ψ j (t, u))).ker := by
        have hb2 := hb.2
        simp only at hb2
        rw [← hb2]; exact ⟨(c, 0), by simp⟩
      exact this
    have hs0 : Function.Surjective (𝒯.linearizedEquation t (ψ j (t, u))) := by
      rw [h2']; exact hsurj _ l (hO.2 t x g hxO) hl (fieldEquation_action_eq_sum_of_eq_sum 𝒢 σ hV hOΩ hP hxO l hxF g)
    have hs1 := RegularPerturbationExistence.surjective_comp_inl_of_det_ne_zero _ _ hs0 hker hdet
    have hmemΩ : (t, ψ j (t, u)) ∈ 𝒯.domain := ((hch j).mem_zeroSet (t, u) hu).1
    rw [h2'] at hmemΩ hs1
    have hDF := RegularPerturbationExistence.linearizedEquation_trivialThickening_comp_inl 𝒢 σ O ε h𝒯V hmemΩ
    rw [hDF] at hs1
    exact RegularPerturbationExistence.surjective_linearizedEquation_of_surjective_at_action 𝒢' h𝒢'V hxO g hs1
  refine ⟨?_, hsurjZ⟩
  by_contra hinf
  have hinf' : (𝒢'.orbitZeroSetOn {t}).Infinite := hinf
  set f := Set.Infinite.natEmbedding _ hinf' with hfdef
  have hf : ∀ i, ∃ x, (t, x) ∈ 𝒢'.zeroSet ∧ 𝒢'.toOrbitSpace (t, x) = (f i : 𝒢'.OrbitSpace) := by
    intro i
    obtain ⟨⟨s, x⟩, ⟨hz, hs⟩, he⟩ := (f i).2
    have hs' : s = t := hs
    rw [hs'] at hz he
    exact ⟨x, hz, he⟩
  choose x hxZ hxf using hf
  have hxO : ∀ i, (t, x i) ∈ O := fun i => (hxZ i).1
  have hxF : ∀ i, 𝒢.fieldEquation t (x i) = ∑ j, l j • σ j t (x i) := fun i => sub_eq_zero.1 (hxZ i).2
  obtain ⟨φ, g, x₀, hφ, hx₀, hy⟩ := hseq x (fun _ => l) l (fun i => ⟨hxO i, hlε, hxF i⟩)
    tendsto_const_nhds hlε
  have hZ : ∀ i, 𝒢.fieldEquation t (𝒢.action t (g i) (x (φ i))) =
      ∑ j, (fun _ : ℕ => l) i j • σ j t (𝒢.action t (g i) (x (φ i))) :=
    fun i => fieldEquation_action_eq_sum_of_eq_sum 𝒢 σ hV hOΩ hP (hxO _) _ (hxF _) _
  have hx₀F : 𝒢.fieldEquation t x₀ = ∑ j, l j • σ j t x₀ :=
    fieldEquation_eq_sum_of_tendsto 𝒢 σ hV hO hOΩ hP hx₀ _ (fun _ => l) l hy tendsto_const_nhds hZ
  obtain ⟨j, u, hu, hπ0, hψl, hdet⟩ := rep x₀ hx₀ hx₀F
  obtain ⟨hcd, hfd⟩ := RegularPerturbationExistence.contDiffAt_and_hasFDerivAt_snd_fibre (V j) (ψ j) (hch j).isOpen (hch j).contDiffOn t u hu
  obtain ⟨U, hUo, huU, hinj⟩ := RegularPerturbationExistence.exists_injOn_of_det_ne_zero _ u hcd _ hfd hdet
  obtain ⟨O'', hO''o, hO''img⟩ := (hch j).exists_isOpen_image_eq_inter (V j ∩ Prod.snd ⁻¹' U) inter_subset_left
    ((hch j).isOpen.inter (hUo.preimage continuous_snd))
  have h0 : 𝒯.toOrbitSpace (t, (x₀, l)) ∈ O'' := by
    rw [hπ0]
    have : 𝒯.toOrbitSpace (t, ψ j (t, u)) ∈ O'' ∩ 𝒯.orbitZeroSet := by
      rw [← hO''img]; exact ⟨(t, u), ⟨hu, huU⟩, rfl⟩
    exact this.1
  have hw : Tendsto (fun i => (t, (𝒢.action t (g i) (x (φ i)), l))) atTop (𝓝 (t, (x₀, l))) :=
    tendsto_const_nhds.prodMk_nhds (hy.prodMk_nhds tendsto_const_nhds)
  have hev : ∀ᶠ i in atTop, 𝒯.toOrbitSpace (t, (𝒢.action t (g i) (x (φ i)), l)) = 𝒯.toOrbitSpace (t, ψ j (t, u)) := by
    filter_upwards [hw.eventually ((hO''o.preimage continuous_quot_mk).mem_nhds h0)] with i hi
    have hzi : (t, (𝒢.action t (g i) (x (φ i)), l)) ∈ 𝒯.zeroSet :=
      ⟨⟨hO.2 t _ _ (hxO _), hlε⟩, sub_eq_zero.2 (fieldEquation_action_eq_sum_of_eq_sum 𝒢 σ hV hOΩ hP (hxO _) l (hxF _) _)⟩
    have hmem : 𝒯.toOrbitSpace (t, (𝒢.action t (g i) (x (φ i)), l)) ∈ O'' ∩ 𝒯.orbitZeroSet := ⟨hi, _, hzi, rfl⟩
    rw [← hO''img] at hmem
    obtain ⟨⟨p₁, p₂⟩, ⟨hvV, hvU⟩, hv⟩ := hmem
    obtain ⟨h1, g1, h2⟩ := (hQ _ _).1 hv.symm
    have hv1 : p₁ = t := h1
    rw [hv1] at h2 hv
    have hv2 : (ψ j (t, p₂)).2 = (ψ j (t, u)).2 := by
      rw [hψl]; exact congrArg Prod.snd h2
    have hvu : p₂ = u := hinj hvU huU hv2
    rw [hvu] at hv
    exact hv.symm
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  have hNN : 𝒯.toOrbitSpace (t, (𝒢.action t (g N) (x (φ N)), l)) =
      𝒯.toOrbitSpace (t, (𝒢.action t (g (N + 1)) (x (φ (N + 1))), l)) :=
    (hN N le_rfl).trans (hN (N + 1) (Nat.le_succ N)).symm
  obtain ⟨-, h, hh⟩ := (hQ _ _).1 hNN
  have hh' : 𝒢.action t (g (N + 1)) (x (φ (N + 1))) = 𝒢.action t h (𝒢.action t (g N) (x (φ N))) :=
    congrArg Prod.fst hh
  have e1 : 𝒢'.toOrbitSpace (t, x (φ N)) = 𝒢'.toOrbitSpace (t, 𝒢.action t (g N) (x (φ N))) := Quot.sound ⟨rfl, g N, rfl⟩
  have e2 : 𝒢'.toOrbitSpace (t, 𝒢.action t (g N) (x (φ N))) = 𝒢'.toOrbitSpace (t, 𝒢.action t (g (N + 1)) (x (φ (N + 1)))) := by
    rw [hh']; exact Quot.sound ⟨rfl, h, rfl⟩
  have e3 : 𝒢'.toOrbitSpace (t, x (φ (N + 1))) = 𝒢'.toOrbitSpace (t, 𝒢.action t (g (N + 1)) (x (φ (N + 1)))) :=
    Quot.sound ⟨rfl, g (N + 1), rfl⟩
  have heq : (f (φ N) : 𝒢'.OrbitSpace) = f (φ (N + 1)) := by
    rw [← hxf, ← hxf, e1, e2, ← e3]
  have := f.injective (Subtype.ext heq)
  exact (hφ (Nat.lt_succ_self N)).ne this

end GenericRegularity
end MonopoleEquations
