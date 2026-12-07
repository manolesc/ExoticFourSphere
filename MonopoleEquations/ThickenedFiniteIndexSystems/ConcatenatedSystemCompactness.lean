import MonopoleEquations.ThickenedFiniteIndexSystems.ConcatenatedSystemOrientation
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations.SystemConcatenation
open MonopoleEquations ParametrizedGaugeSystem

variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup L'] [NormedSpace ℝ L']
  [Group G]
variable {𝒢 𝒢₂ : ParametrizedGaugeSystem X Y L L' G} {O : Set X} {R R₂ : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace 0}

theorem isCompact_setOf_mem_Icc_reparam_mem {K : Set (ℝ × X)} (hK : IsCompact K) (β : ℝ → ℝ) (hβ : Continuous β) (a b : ℝ) :
    IsCompact {z : ℝ × X | z.1 ∈ Icc a b ∧ (β z.1, z.2) ∈ K} := by
  refine ((isCompact_Icc (a := a) (b := b)).prod (hK.image continuous_snd)).of_isClosed_subset ?_ ?_
  · exact (isClosed_Icc.preimage continuous_fst).inter
      (hK.isClosed.preimage (by fun_prop : Continuous fun z : ℝ × X => (β z.1, z.2)))
  · rintro z ⟨h1, h2⟩
    exact ⟨h1, ⟨_, h2, rfl⟩⟩

theorem exists_isCompact_meets_orbits_concatSystem_zeroSetOn (hO : AgreeNearJunction 𝒢 𝒢₂ O) (K1 K2 : Set (ℝ × X))
    (hK1 : IsCompact K1) (hK1s : K1 ⊆ 𝒢.zeroSetOn (Icc 0 1))
    (hK1c : ∀ z ∈ 𝒢.zeroSetOn (Icc 0 1), ∃ g, (z.1, 𝒢.action z.1 g z.2) ∈ K1)
    (hK2 : IsCompact K2) (hK2s : K2 ⊆ 𝒢₂.zeroSetOn (Icc 0 1))
    (hK2c : ∀ z ∈ 𝒢₂.zeroSetOn (Icc 0 1), ∃ g, (z.1, 𝒢₂.action z.1 g z.2) ∈ K2) :
    ∃ K : Set (ℝ × X), IsCompact K ∧ K ⊆ (concatSystem 𝒢 𝒢₂ O).zeroSetOn (Icc 0 1) ∧
      ∀ z ∈ (concatSystem 𝒢 𝒢₂ O).zeroSetOn (Icc 0 1), ∃ g, (z.1, (concatSystem 𝒢 𝒢₂ O).action z.1 g z.2) ∈ K := by
  refine ⟨{z : ℝ × X | z.1 ∈ Icc 0 (1/2) ∧ (timeReparamOntoReal z.1, z.2) ∈ K1} ∪
    {z : ℝ × X | z.1 ∈ Icc (1/2) 1 ∧ (timeReparamLateRise z.1, z.2) ∈ K2},
    (isCompact_setOf_mem_Icc_reparam_mem hK1 timeReparamOntoReal continuous_timeReparamOntoReal _ _).union (isCompact_setOf_mem_Icc_reparam_mem hK2 timeReparamLateRise continuous_timeReparamLateRise _ _), ?_, ?_⟩
  · rintro z (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · obtain ⟨⟨hΩ, hF⟩, -⟩ := hK1s h2
      have hz3 : z ∈ (concatSystem 𝒢 𝒢₂ O).domain := by
        rcases lt_or_eq_of_le h1.2 with h | h
        · exact mem_concatSystem_domain_iff.2 (Or.inl ⟨h, hΩ⟩)
        · refine mem_concatSystem_domain_iff.2 (Or.inr (Or.inr ⟨⟨by rw [h]; norm_num, by rw [h]; norm_num⟩, ?_⟩))
          refine hO.2.2.2.1 _ ?_
          have e : timeReparamOntoReal z.1 = 1 := timeReparamOntoReal_eq_one (by rw [h]; norm_num)
          rw [e] at hΩ hF
          exact ⟨hΩ, hF⟩
      refine ⟨⟨hz3, ?_⟩, ⟨h1.1, by linarith [h1.2]⟩⟩
      rw [concatSystem_fieldEquation_of_le_half h1.2]; exact hF
    · obtain ⟨⟨hΩ, hF⟩, -⟩ := hK2s h2
      have hz3 : z ∈ (concatSystem 𝒢 𝒢₂ O).domain ∧ z ∈ lateRegion O := by
        rcases lt_or_eq_of_le h1.1 with h | h
        · exact ⟨mem_concatSystem_domain_iff.2 (Or.inr (Or.inl ⟨h, hΩ⟩)), Or.inl h⟩
        · have hO' : z.2 ∈ O := by
            refine hO.2.2.2.2 _ ?_
            have e : timeReparamLateRise z.1 = 0 := timeReparamLateRise_eq_zero_of_le (by rw [← h]; norm_num)
            rw [e] at hΩ hF
            exact ⟨hΩ, hF⟩
          have hI : z.1 ∈ Ioo (1/4 : ℝ) (3/4) := ⟨by rw [← h]; norm_num, by rw [← h]; norm_num⟩
          exact ⟨mem_concatSystem_domain_iff.2 (Or.inr (Or.inr ⟨hI, hO'⟩)), Or.inr ⟨hI, hO'⟩⟩
      refine ⟨⟨hz3.1, ?_⟩, ⟨by linarith [h1.1], h1.2⟩⟩
      rw [(concatSystem_fieldEquation_gaugeFixing_of_mem_lateRegion hO hz3.2).1]; exact hF
  · rintro z ⟨⟨hΩ, hF⟩, h01⟩
    by_cases h : z.1 ≤ 1/2
    · rw [concatSystem_fieldEquation_of_le_half h] at hF
      obtain ⟨g, hg⟩ := hK1c (timeReparamOntoReal z.1, z.2) ⟨⟨mem_domain_of_mem_concatSystem_domain_of_le_half hO hΩ h, hF⟩, timeReparamOntoReal_mem_Icc h01.1⟩
      refine ⟨g, Or.inl ⟨⟨h01.1, h⟩, ?_⟩⟩
      show (timeReparamOntoReal z.1, (concatSystem 𝒢 𝒢₂ O).action z.1 g z.2) ∈ K1
      rw [concatSystem_action_of_le_half h]; exact hg
    · have h' := not_le.1 h
      rw [concatSystem_fieldEquation_of_half_lt h'] at hF
      obtain ⟨g, hg⟩ := hK2c (timeReparamLateRise z.1, z.2) ⟨⟨mem_domain_of_mem_concatSystem_domain_of_half_lt hO hΩ h', hF⟩, timeReparamLateRise_mem_Icc _⟩
      refine ⟨g, Or.inr ⟨⟨h'.le, h01.2⟩, ?_⟩⟩
      show (timeReparamLateRise z.1, (concatSystem 𝒢 𝒢₂ O).action z.1 g z.2) ∈ K2
      rw [concatSystem_action_of_half_lt h']; exact hg

end MonopoleEquations.SystemConcatenation
