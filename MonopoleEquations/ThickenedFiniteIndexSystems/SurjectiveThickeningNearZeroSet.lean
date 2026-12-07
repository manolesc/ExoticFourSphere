import MonopoleEquations.ThickenedFiniteIndexSystems.SubmersiveLocusOpen
open scoped Topology ContDiff
open Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace SurjectiveThickeningExistence
open ParametrizedGaugeSystem

variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
  [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]

theorem exists_trivialThickening_surjective_near_zeroSetOn [Fact ExistsEquivariantCutoffPerturbation] [Fact TrivialThickeningPreservesAdmissibility] [Fact OrbitDirectionsEquivariant] [Fact OrbitZeroSetCompactIffCompactLift] [Fact OperationsPreserveAdmissibility]
    (𝒢 : ParametrizedGaugeSystem X Y L L' G) (hV : 𝒢.IsAdmissible) (hA : 𝒢.AdmitsCutoffPerturbation) (S : Set ℝ) (W : ℝ × X → Set (ℝ × X))
    (hS : IsCompact S) (hZq : IsCompact (𝒢.orbitZeroSetOn S)) (hW : ∀ z, W z ∈ 𝓝 z) :
    ∃ (N : ℕ) (σ : Fin N → ℝ → X → Y) (O₀ : Set (ℝ × X)) (ε₀ : ℝ), 0 < N ∧ 0 < ε₀ ∧ 𝒢.IsOpenInvariant O₀ ∧
      O₀ ⊆ 𝒢.domain ∧ 𝒢.zeroSetOn S ⊆ O₀ ∧ (∀ i, 𝒢.IsEquivariantPerturbation O₀ (σ i)) ∧
      (∀ i, ∀ z ∈ O₀, σ i z.1 z.2 ≠ 0 → ∃ z₀ ∈ 𝒢.zeroSetOn S, ∃ g, (z.1, 𝒢.action z.1 g z.2) ∈ W z₀) ∧
      ∀ z ∈ O₀, ∀ l : RealCoordinateSpace N, ‖l‖ < ε₀ → Function.Surjective ((𝒢.trivialThickening σ O₀ ε₀).linearizedEquation z.1 (z.2, l)) := by
  have hWV : 𝒢.IsWeaklyAdmissible := ((Fact.out : OperationsPreserveAdmissibility) X Y L L' G 𝒢 hV).1
  obtain ⟨K, hK, hKZ, hKc⟩ := ((Fact.out : OrbitZeroSetCompactIffCompactLift) X Y L L' G 𝒢 hWV S hS).1.1 hZq
  have hloc : ∀ z ∈ K, ∃ (m : ℕ) (τ : Fin m → ℝ → X → Y) (O : Set (ℝ × X)), 𝒢.IsOpenInvariant O ∧ O ⊆ 𝒢.domain ∧
      𝒢.zeroSet ⊆ O ∧ (∀ j, 𝒢.IsEquivariantPerturbation O (τ j)) ∧
      (∀ j, ∀ w ∈ O, τ j w.1 w.2 ≠ 0 → ∃ g, (w.1, 𝒢.action w.1 g w.2) ∈ W z) ∧
      (fun p : ℝ × X => (p.1, (p.2, (0 : RealCoordinateSpace m)))) ⁻¹' submersiveLocus 𝒢 τ O ∈ 𝓝 z := by
    intro z hz
    obtain ⟨m, τ, O, hO, hOΩ, hZO, hP, hsupp, hspan⟩ :=
      exists_localized_perturbations_sup_span_eq_top 𝒢 hV hA z (hKZ hz).1 (W z) (hW z)
    refine ⟨m, τ, O, hO, hOΩ, hZO, hP, hsupp, ?_⟩
    refine IsOpen.mem_nhds (((isOpen_submersiveLocus_and_action_mem 𝒢 hV τ O hO hOΩ hP).1).preimage (by fun_prop)) ?_
    have hzO : (z.1, z.2) ∈ O := hZO (hKZ hz).1
    refine ⟨⟨hzO, by simp⟩, ?_⟩
    exact (surjective_trivialThickening_linearizedEquation_iff 𝒢 τ O 1 z.1 z.2 (differentiableAt_fieldEquation_of_mem_domain 𝒢 hV (hOΩ hzO)) (fun j => differentiableAt_of_isEquivariantPerturbation 𝒢 hO (hP j) hzO)).2 hspan
  choose! m τ O hO hOΩ hZO hP hsupp hU using hloc
  obtain ⟨t, htK, hcov⟩ := hK.elim_nhds_subcover _ hU
  let ι := Option (Σ k : t, Fin (m k))
  let e := Fintype.equivFin ι
  let σ : Fin (Fintype.card ι) → ℝ → X → Y := fun i =>
    Option.elim (e.symm i) (fun _ _ => 0) (fun p => τ p.1 p.2)
  have hσ_of : ∀ (k : t) (j : Fin (m k)), σ (e (some ⟨k, j⟩)) = τ k j := by
    intro k j; simp [σ]
  have hσ_cases : ∀ i, σ i = (fun _ _ => 0) ∨ ∃ (k : t) (j : Fin (m k)), σ i = τ k j := by
    intro i
    rcases h : e.symm i with _ | p
    · left; simp [σ, h]
    · right; exact ⟨p.1, p.2, by simp [σ, h]⟩
  let O' := 𝒢.domain ∩ ⋂ k : t, O k
  have hO' : 𝒢.IsOpenInvariant O' := by
    refine ⟨hV.isOpen_domain.inter (isOpen_iInter_of_finite fun k : t => (hO k (htK k k.2)).1), ?_⟩
    rintro s x g ⟨h1, h2⟩
    exact ⟨hV.act_mem_domain s x g h1, mem_iInter.2 fun k => (hO k (htK k k.2)).2 s x g (mem_iInter.1 h2 k)⟩
  have hO'Ω : O' ⊆ 𝒢.domain := inter_subset_left
  have hO'k : ∀ k : t, O' ⊆ O k := fun k w hw => mem_iInter.1 hw.2 k
  have hZO' : 𝒢.zeroSet ⊆ O' := fun w hw => ⟨hw.1, mem_iInter.2 fun k => hZO k (htK k k.2) hw⟩
  have hP' : ∀ i : Fin (Fintype.card ι), 𝒢.IsEquivariantPerturbation O' (σ i) := by
    intro i
    rcases hσ_cases i with h | ⟨k, j, h⟩
    · rw [h]; exact isEquivariantPerturbation_zero 𝒢 O'
    · rw [h]; exact isEquivariantPerturbation_mono (hP k (htK k k.2) j) (hO'k k)
  obtain ⟨hGo, hGinv⟩ := isOpen_submersiveLocus_and_action_mem 𝒢 hV σ O' hO' hO'Ω hP'
  have hK0 : ∀ k ∈ K, ((k, (0 : RealCoordinateSpace (Fintype.card ι))) : (ℝ × X) × RealCoordinateSpace (Fintype.card ι)) ∈
      {q : (ℝ × X) × RealCoordinateSpace (Fintype.card ι) | (q.1.1, (q.1.2, q.2)) ∈ submersiveLocus 𝒢 σ O'} := by
    intro k hk
    obtain ⟨x, hx, hkx⟩ := mem_iUnion₂.1 (hcov hk)
    obtain ⟨⟨hkO, -⟩, hs⟩ := hkx
    have hsp := (surjective_trivialThickening_linearizedEquation_iff 𝒢 (τ x) (O x) 1 k.1 k.2 (differentiableAt_fieldEquation_of_mem_domain 𝒢 hV (hOΩ x (htK x hx) hkO))
      (fun j => differentiableAt_of_isEquivariantPerturbation 𝒢 (hO x (htK x hx)) (hP x (htK x hx) j) hkO)).1 hs
    have hkO' : (k.1, k.2) ∈ O' := hZO' (hKZ hk).1
    have hsp' : (𝒢.linearizedEquation k.1 k.2).range ⊔ Submodule.span ℝ (Set.range fun i => σ i k.1 k.2) = ⊤ := by
      refine eq_top_iff.2 (le_trans (eq_top_iff.1 hsp) (sup_le_sup_left (Submodule.span_mono ?_) _))
      rintro _ ⟨j, rfl⟩
      exact ⟨e (some ⟨⟨x, hx⟩, j⟩), by simp only [hσ_of]⟩
    refine ⟨⟨hkO', by simp⟩, ?_⟩
    exact (surjective_trivialThickening_linearizedEquation_iff 𝒢 σ O' 1 k.1 k.2 (differentiableAt_fieldEquation_of_mem_domain 𝒢 hV (hO'Ω hkO'))
      (fun i => differentiableAt_of_isEquivariantPerturbation 𝒢 hO' (hP' i) hkO')).2 hsp'
  have hUo : IsOpen {q : (ℝ × X) × RealCoordinateSpace (Fintype.card ι) | (q.1.1, (q.1.2, q.2)) ∈ submersiveLocus 𝒢 σ O'} :=
    hGo.preimage (by fun_prop)
  obtain ⟨V, ε₀, hε₀, hVo, hKV, hVU⟩ := exists_tube_subset_of_isCompact hK hUo hK0
  have hcont : ∀ g : G, Continuous fun p : ℝ × X => (p.1, 𝒢.action p.1 g p.2) := fun g =>
    continuous_fst.prodMk (((Fact.out : OrbitDirectionsEquivariant) X Y L L' G 𝒢 hV).2.2.1 g).continuous
  let O₀ := {p : ℝ × X | p ∈ O' ∧ ∃ g, (p.1, 𝒢.action p.1 g p.2) ∈ V}
  have hO₀e : O₀ = O' ∩ ⋃ g : G, (fun p : ℝ × X => (p.1, 𝒢.action p.1 g p.2)) ⁻¹' V := by
    ext p; simp [O₀]
  have hO₀ : 𝒢.IsOpenInvariant O₀ := by
    refine ⟨hO₀e ▸ hO'.1.inter (isOpen_iUnion fun g => hVo.preimage (hcont g)), ?_⟩
    rintro s x h ⟨hx, g, hg⟩
    refine ⟨hO'.2 s x h hx, g * h⁻¹, ?_⟩
    rw [← hV.act_mul, inv_mul_cancel_right]; exact hg
  have hO₀O' : O₀ ⊆ O' := fun p hp => hp.1
  refine ⟨Fintype.card ι, σ, O₀, ε₀, Fintype.card_pos_iff.2 ⟨none⟩, hε₀, hO₀, hO₀O'.trans hO'Ω,
    ?_, fun i => isEquivariantPerturbation_mono (hP' i) hO₀O', ?_, ?_⟩
  · intro z hz
    obtain ⟨g, hg⟩ := hKc z hz
    exact ⟨hZO' hz.1, g, hKV hg⟩
  · intro i w hw hne
    rcases hσ_cases i with h | ⟨k, j, h⟩
    · rw [h] at hne; exact absurd rfl hne
    · rw [h] at hne
      exact ⟨k, hKZ (htK k k.2), hsupp k (htK k k.2) j w (hO'k k (hO₀O' hw)) hne⟩
  · rintro z ⟨hz, g, hg⟩ l hl
    have h1 := hGinv _ (hVU _ hg l hl) g⁻¹
    have h2 : 𝒢.action z.1 g⁻¹ (𝒢.action z.1 g z.2) = z.2 := by
      rw [← hV.act_mul, inv_mul_cancel, hV.act_one]
    simp only [h2] at h1
    exact h1.2

end SurjectiveThickeningExistence
end MonopoleEquations
