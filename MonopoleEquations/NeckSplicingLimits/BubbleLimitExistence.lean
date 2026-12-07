import MonopoleEquations.NeckSplicingLimits.BubbleEnergyQuantization
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations

theorem bubbleLimitExists_of_rescaledFamilyBounds [Fact RescaledFamilyBounds] [Fact ConcentrationEnergyLowerBound] [Fact ConcentrationSetLocallyFinite] [Fact AntiSelfDualPunctureBound] [Fact NeckDecayUnderJetControl]
    [Fact AnnulusIntegralSmall] [Fact BubbleLimitWithEnergyAtoms] [Fact CoordinatePotentialComparison] [Fact TendstoSmoothLocallyProperties] : RescaledBubbleLimitAtPoint := by
  intro r s V _ _ _ P τ hP ι l C K e A j x₀ R₀ e' hL z lam pq hS
  obtain ⟨hsmooth, hBF, E, hE⟩ :=
    (Fact.out : RescaledFamilyBounds) r s V P τ hP ι l C K e A j x₀ R₀ e' hL z lam pq hS
  exact BubbleEnergyQuantization.exists_rescaled_limit_energy_quantized τ hP hL hS (fun n => blowUpConfiguration (e n) (A n) (ball x₀ R₀) (z n) (lam n) pq)
    (fun _ => rfl) (fun n k y => lam n ^ (2 * k + 4) * j n k (rescalingMap (e n) (z n) (lam n) pq y))
    (fun _ _ _ => rfl) hsmooth hBF E hE

instance instFactBubblingAtConcentrationPoint
    [Fact RescaledFamilyBounds] [Fact ConcentrationEnergyLowerBound] [Fact ConcentrationSetLocallyFinite] [Fact AntiSelfDualPunctureBound] [Fact NeckDecayUnderJetControl]
    [Fact AnnulusIntegralSmall] [Fact BubbleLimitWithEnergyAtoms] [Fact CoordinatePotentialComparison] [Fact TendstoSmoothLocallyProperties] : Fact RescaledBubbleLimitAtPoint :=
  ⟨bubbleLimitExists_of_rescaledFamilyBounds⟩

end MonopoleEquations
