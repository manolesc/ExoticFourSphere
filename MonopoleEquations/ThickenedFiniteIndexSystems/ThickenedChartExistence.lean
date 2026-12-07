import MonopoleEquations.ThickenedFiniteIndexSystems.PositivelyOrientedFramedChart
noncomputable section
namespace MonopoleEquations

theorem existsFramedChart_holds [Fact ThickeningIsAdmissible] [Fact ExistsLiftedChartInSlice] [Fact IsLiftedChartOfOpenSubset] [Fact OrthonormalFrameProperties] [Fact ConstantReferenceSignProperties]
    [Fact ThickenedReferenceOperatorProperties] : ExistsFramedChart := by
  intro X Y L L' G _ _ _ _ _ _ _ _ _ _ _ _ _ 𝒢 hv Λ H _ _ _ _ _ _ Θ r hΘ c hc W hW
  obtain ⟨hSV, hind, -, -⟩ := (Fact.out : ThickeningIsAdmissible) X Y L L' G 𝒢 hv Λ H Θ r hΘ
  obtain ⟨hindc, hsurj⟩ := hind c hc.1
  obtain ⟨N, φ, hN, hcN, hNO, hφ, hfr⟩ :=
    ((Fact.out : OrthonormalFrameProperties) X Y L L' G 𝒢 hv Λ H Θ r hΘ).1 (c.1, c.2.1) hc.1.1
  have hCE := fun n => (Fact.out : ExistsLiftedChartInSlice) _ _ _ _ _ (Θ.toGaugeSystem 𝒢) hSV n c hc hsurj
  refine ⟨⟨?_, fun n hn => ?_⟩, fun R hR hr =>
    FramedChartExistence.exists_isFramedChart_isPositivelyOriented 𝒢 hv Θ r hΘ hSV c hc hsurj W hW N φ hN hcN hNO hφ hfr R hR hr⟩
  · rw [← hindc]; exact (hCE 0).1.1
  · obtain ⟨v₀, hb, hδ⟩ := (hCE n).1.2 (hindc.trans hn)
    obtain ⟨V, ψ, h, -, -⟩ := FramedChartExistence.exists_isFramedChart_of_surjective 𝒢 Θ hSV c hc hsurj W hW N φ hN hcN hφ hfr v₀ hb hδ
    exact ⟨V, ψ, _, h⟩

instance instFactExistsThickenedChart
    [Fact ThickeningIsAdmissible] [Fact ExistsLiftedChartInSlice] [Fact IsLiftedChartOfOpenSubset] [Fact OrthonormalFrameProperties] [Fact ConstantReferenceSignProperties]
    [Fact ThickenedReferenceOperatorProperties] : Fact ExistsFramedChart := ⟨existsFramedChart_holds⟩

end MonopoleEquations
