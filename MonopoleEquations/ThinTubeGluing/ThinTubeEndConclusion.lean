import MonopoleEquations.ThinTubeGluing.SolutionCount

noncomputable section
namespace MonopoleEquations

theorem endConclusion_of_endGivesAprioriEstimates [Fact EndGivesAprioriEstimates] [Fact ExistsCountingData] [Fact GaugeDegreeNeZero] : ThinTubeGaugeDegreeNonzero := by
  intro δ₀ n hT C hC
  obtain ⟨θ₀, hθ₀, δ₈, hδ₈, hcount⟩ := (Fact.out : ExistsCountingData) δ₀ n hT
  obtain ⟨δ₁, hδ₁, R₀, hEnv⟩ := (Fact.out : EndGivesAprioriEstimates) δ₀ n hT C θ₀ hC hθ₀
  refine ⟨min δ₁ δ₈, lt_min hδ₁ hδ₈, R₀, ?_⟩
  intro δ hδ hδm hδ₀ R hR
  obtain ⟨K, θ₁, hθ₁, hEnv'⟩ := hEnv δ hδ (hδm.trans (min_le_left _ _)) hδ₀ R hR 4 le_rfl
  obtain ⟨θ₂, hθ₂, hcount'⟩ := hcount K
  refine ⟨min θ₁ θ₂, lt_min hθ₁ hθ₂, ?_⟩
  intro X _ _ _ _ _ _ _ hX 𝒜 B S Ω _ hTy hTP
  obtain ⟨L, ρ, T, ζ, W, ε, v, hO⟩ := hTP
  obtain ⟨l₀, hl⟩ := hEnv' (min θ₁ θ₂) (lt_min hθ₁ hθ₂) (min_le_left _ _) X 𝒜 B S Ω L ρ T hX hTy ζ W ε v hO
  refine ⟨l₀, fun l hl₀ k hk => ?_⟩
  obtain ⟨Xe, δ₂, J, r, I, _, z, Xw, Re, hK⟩ :=
    hcount' δ hδ (hδm.trans (min_le_right _ _)) (min θ₁ θ₂) (min_le_right _ _) X 𝒜 B S Ω L ρ T _ (hl l hl₀)
  exact (Fact.out : GaugeDegreeNeZero) X 𝒜 B S Ω L ρ T _ Xe δ δ₂ J r I z Xw Re hK k hk

instance instFactThinTubeGaugeDegreeNonzero [Fact EndGivesAprioriEstimates] [Fact ExistsCountingData] [Fact GaugeDegreeNeZero] :
    Fact ThinTubeGaugeDegreeNonzero := ⟨endConclusion_of_endGivesAprioriEstimates⟩

end MonopoleEquations
