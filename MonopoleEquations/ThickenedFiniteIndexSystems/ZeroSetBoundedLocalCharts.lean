import MonopoleEquations.ThickenedFiniteIndexSystems.LiftedChartCovering
open scoped Topology ContDiff RealInnerProductSpace
open Filter Set
noncomputable section
namespace MonopoleEquations
open ThickeningData ParametrizedGaugeSystem

theorem zeroSetHasBoundedLocalCharts [Fact ThickenedZeroSetDescription] [Fact FramedChartsHaveSmoothLifts] [Fact ExistsFramedChart] [Fact ConstraintExtensionIsAdmissible] [Fact LevelCompletionFiniteIndex]
    [Fact OrbitMapOpenSeparated] [Fact CompletedPerturbationIsAdmissible] [Fact ThickeningIsAdmissible] [Fact ScaledSystemAdmissible] : ZeroSetHasBoundedLocalCharts := by
  intro SX SY SL SA ST _ _ _ _ _ _ _ _ _ _ 𝒮 h𝒮 k hk J G _ 𝒢 val hR q σ κ hext SW SP _ _ _ _ N Θ hΘ
    O₀ O₁ ε r T hT ix hJ hO₀ hO₁ hO hε hgood 𝒢' T' t₀ u₀ ξ₀ hrg
  obtain ⟨hG'v, -, hT'v, hZiff, -, -, hact, -⟩ := (Fact.out : ThickenedZeroSetDescription) SX SY SL SA ST 𝒮 h𝒮 k hk J G 𝒢 val hR
    q σ κ hext SW SP N Θ hΘ O₀ O₁ ε r T hT ix hJ hO₀ hO₁ hO hε hgood
  have hc : ((t₀, 𝒮.configScale.toCompletedLevel (k + 1) u₀, Θ.toExtendedLevel k ξ₀) : ℝ × _ × _) ∈ (T'.toGaugeSystem 𝒢').zeroSet := (hZiff t₀ u₀ ξ₀).2 hrg
  obtain ⟨W, hW, hreg⟩ := (Fact.out : FramedChartsHaveSmoothLifts) SX SY SL SA ST 𝒮 h𝒮 k hk J G 𝒢 val hR
    q σ κ hext SW SP N Θ hΘ O₀ O₁ ε r T hT ix hJ hO₀ hO₁ hO hε hgood t₀ u₀ ξ₀ hrg
  obtain ⟨⟨h0le, hn⟩, -⟩ := (Fact.out : ExistsFramedChart) _ _ _ _ _ 𝒢' hG'v _ _ T' r hT'v _ hc W hW
  have hval : 𝒢.IsAdmissible := ((Fact.out : ScaledSystemAdmissible) SX SY SL SA ST 𝒮 h𝒮 k hk J G 𝒢 val hR).2 hJ
  obtain ⟨hpert, hκs, hκi, -, -⟩ := (Fact.out : CompletedPerturbationIsAdmissible) SX SY SL SA ST 𝒮 h𝒮 k hk J G 𝒢 val hR q σ κ hext
  have hpert' : 𝒢.IsEquivariantPerturbation (𝒢.domain ∩ O₁) (completedPerturbation 𝒮 k σ) :=
    ⟨hpert.contDiffOn.mono (subset_univ _), fun t x g _ => hpert.apply_action_eq t x g (mem_univ _),
      fun t x _ => hpert.isFiniteRankLimit_fderiv t x (mem_univ _)⟩
  obtain ⟨-, -, -, hind, -⟩ := (Fact.out : ConstraintExtensionIsAdmissible) _ _ _ _ _ 𝒢 hval q (completedPerturbation 𝒮 k σ)
    (𝒮.configScale.smoothExtensionInto (k + 1) κ) O₁ hO₁ hpert' hκs.contDiffOn (fun t x g _ => hκi t x g)
  have hmem : (t₀, 𝒮.configScale.toCompletedLevel (k + 1) u₀) ∈ 𝒢.domain ∩ O₁ := hT'v.domain_subset hc.1.1
  have h1 := hind (t₀, 𝒮.configScale.toCompletedLevel (k + 1) u₀) hmem
  have h1' : index (𝒢'.deformationOperator t₀ (𝒮.configScale.toCompletedLevel (k + 1) u₀)) = index (𝒢.deformationOperator t₀ (𝒮.configScale.toCompletedLevel (k + 1) u₀)) - q := h1
  have h2 : index (𝒢.deformationOperator t₀ (𝒮.configScale.toCompletedLevel (k + 1) u₀)) = index (𝒢.deformationOperator t₀ 0) :=
    ((Fact.out : LevelCompletionFiniteIndex) SX SY SL SA ST 𝒮 h𝒮 k hk J G 𝒢 val hR).2.1 _ _ _ _
  have hK : (T'.toGaugeSystem 𝒢').IsAdmissible := ((Fact.out : ThickeningIsAdmissible) _ _ _ _ _ 𝒢' hG'v _ _ T' r hT'v).1
  refine ⟨?_, fun n hnn => ?_⟩
  · have : (0 : ℤ) ≤ index (𝒢'.deformationOperator t₀ (𝒮.configScale.toCompletedLevel (k + 1) u₀)) + r := h0le
    omega
  obtain ⟨V, ψ, fr, hfc⟩ := hn n (by
    show index (𝒢'.deformationOperator t₀ (𝒮.configScale.toCompletedLevel (k + 1) u₀)) + r = n
    omega)
  obtain ⟨γ, u, ξ, χ, hV, hsm⟩ := hreg n V ψ fr hfc
  obtain ⟨D, e, hDV, hbdd, hlip, W₂, hW₂, hcov⟩ :=
    LiftedChartBall.exists_bounded_reparam_covering_of_isLiftedChart (T'.toGaugeSystem 𝒢') hK hfc.isLiftedChart t₀ hfc.center_mem.1 γ _ hsm
  have hcen : ψ (t₀, 0) = (𝒮.configScale.toCompletedLevel (k + 1) u₀, Θ.toExtendedLevel k ξ₀) := hfc.center_mem.2
  rw [hcen] at hW₂
  refine ⟨D, fun ζ => (e ζ).1, fun ζ => u (e ζ), fun ζ => ξ (e ζ), fun ζ => χ (e ζ),
    fun ζ hζ => ⟨(hV _ (hDV ζ hζ)).2.2.1, (hV _ (hDV ζ hζ)).2.2.2.1⟩, hbdd, hlip, W₂, hW₂, ?_⟩
  intro t' u' ξ' hrg' hw'
  obtain ⟨ζ, hζ, ht, g, hg⟩ := hcov _ ((hZiff t' u' ξ').2 hrg') hw'
  rw [(hV _ (hDV ζ hζ)).1] at hg
  obtain ⟨g', hg', -, hu, hξ⟩ := hact t' g u' ξ' (u (e ζ)) (ξ (e ζ)) hg
  exact ⟨ζ, hζ, g', hg', ht, hu, hξ⟩

instance instFactThickenedZeroSetChart
    [Fact ThickenedZeroSetDescription] [Fact FramedChartsHaveSmoothLifts] [Fact ExistsFramedChart] [Fact ConstraintExtensionIsAdmissible] [Fact LevelCompletionFiniteIndex]
    [Fact OrbitMapOpenSeparated] [Fact CompletedPerturbationIsAdmissible] [Fact ThickeningIsAdmissible] [Fact ScaledSystemAdmissible] : Fact ZeroSetHasBoundedLocalCharts := ⟨zeroSetHasBoundedLocalCharts⟩

end MonopoleEquations
