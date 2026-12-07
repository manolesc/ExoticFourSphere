import MonopoleEquations.NeckSplicingLimits.LinearizedBubbleTree
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace UniformL2Estimate
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {ι κ : Type} {l : Filter ι} {l' : Filter κ} {f : κ → ι}

theorem tendstoSmoothLocally_comp_tendsto {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {U : Set E} {u : ι → E → W} {g : E → W} (h : TendstoSmoothLocally l U u g)
    (hf : Tendsto f l' l) : TendstoSmoothLocally l' U (fun q => u (f q)) g :=
  ⟨h.isOpen, h.contDiffOn, fun x hx k => by
    obtain ⟨ρ, hρ, H⟩ := h.tendsto_iteratedFDeriv x hx k
    exact ⟨ρ, hρ, fun ε hε => hf.eventually (H ε hε)⟩⟩

theorem eventuallyUnitaryLocally_comp_tendsto {g : ι → RealFourSpace → GaugeAmbientAlgebra r s} {U : Set RealFourSpace} (h : EventuallyUnitaryLocally l g U) (hf : Tendsto f l' l) :
    EventuallyUnitaryLocally l' (fun q => g (f q)) U := fun x hx => by
  obtain ⟨ρ, hρ, H⟩ := h x hx
  exact ⟨ρ, hρ, hf.eventually H⟩

theorem tendstoSectionsModGauge_comp_tendsto {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {S : Finset X}
    {g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} {ρ : GaugeAmbientAlgebra r s → W → W} {u : ι → 𝒜.LocalFamily W} {u' : 𝒜.LocalFamily W}
    (h : TendstoSectionsModGauge l S g ρ u u') (hf : Tendsto f l' l) :
    TendstoSectionsModGauge l' S (fun q => g (f q)) ρ (fun q => u (f q)) u' := fun a => tendstoSmoothLocally_comp_tendsto (h a) hf

theorem tendstoModGaugeOffFinite_comp_tendsto {B : LiftedPrincipalBundle P 𝒜} {M : ℝ → CompatibleMetric B} {Bn : ι → B.EquivalentOffFinite} {tn : ι → ℝ} {cn : ι → Configuration 𝒜 r s V}
    {B' : B.EquivalentOffFinite} {t' : ℝ} {c' : Configuration 𝒜 r s V} {S : Finset X} {g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)}
    (h : TendstoModGaugeOffFinite l M Bn tn cn B' t' c' S g) (hf : Tendsto f l' l) :
    TendstoModGaugeOffFinite l' M (fun q => Bn (f q)) (fun q => tn (f q)) (fun q => cn (f q)) B' t' c' S (fun q => g (f q)) :=
  ⟨h.tendsto_time.comp hf, h.limit_isConfiguration, fun a => eventuallyUnitaryLocally_comp_tendsto (h.eventuallyUnitary a) hf, fun a => tendstoSmoothLocally_comp_tendsto (h.tendsto_potential a) hf,
    fun a => tendstoSmoothLocally_comp_tendsto (h.tendsto_matterField a) hf, fun a b => tendstoSmoothLocally_comp_tendsto (h.tendsto_transition a b) hf⟩

variable [MeasurableSpace X]

theorem energyConcentration_comp_tendsto {B : LiftedPrincipalBundle P 𝒜} {M : ℝ → CompatibleMetric B} {tn : ι → ℝ} {cn : ι → Configuration 𝒜 r s V} {t' : ℝ}
    {c' : Configuration 𝒜 r s V} {S : Finset X} {m : X → GaugeFactor r s → ℕ} (h : EnergyConcentration l M tn cn t' c' S m)
    (hf : Tendsto f l' l) : EnergyConcentration l' M (fun q => tn (f q)) (fun q => cn (f q)) t' c' S m :=
  ⟨h.multiplicity_ne_zero, fun φ hφ fa => ⟨(h.tendsto_integral_factorNormSq φ hφ fa).1.comp hf, (h.tendsto_integral_factorNormSq φ hφ fa).2.comp hf⟩⟩

theorem isSolutionFamilyLimit_comp_tendsto {B : LiftedPrincipalBundle P 𝒜} {𝒟 : DeformationPath B} {p : ThickeningChoice 𝒜 r s V} {Bn : ι → B.EquivalentOffFinite}
    {z : ι → StabilizedConfiguration 𝒜 r s V p.numWords} {B' : B.EquivalentOffFinite} {z' : StabilizedConfiguration 𝒜 r s V p.numWords} {S : Finset X}
    {g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} {m : X → GaugeFactor r s → ℕ} (h : IsSolutionFamilyLimit l 𝒟 p Bn z B' z' S g m)
    (hf : Tendsto f l' l) : IsSolutionFamilyLimit l' 𝒟 p (fun q => Bn (f q)) (fun q => z (f q)) B' z' S (fun q => g (f q)) m :=
  ⟨tendstoModGaugeOffFinite_comp_tendsto (tn := fun n => (z n).time) (cn := fun n => (z n).configuration) h.tendstoModGauge hf,
    energyConcentration_comp_tendsto (tn := fun n => (z n).time) (cn := fun n => (z n).configuration) h.energyConcentration hf, h.isSolution_limit, ⟨h.tendsto_parameters.1.comp hf, h.tendsto_parameters.2.comp hf⟩,
    fun i w hw => tendstoSectionsModGauge_comp_tendsto (h.tendsto_wordValues i w hw) hf, h.tendsto_blockSqNorms.comp hf, h.tendsto_normSq.comp hf⟩

theorem boundedSolutionFamily_comp_tendsto {B : LiftedPrincipalBundle P 𝒜} {𝒟 : DeformationPath B} {p : ThickeningChoice 𝒜 r s V} {κ₀ : ℝ} {Bn : ι → B.EquivalentOffFinite}
    {z : ι → StabilizedConfiguration 𝒜 r s V p.numWords} (h : BoundedSolutionFamily l 𝒟 p κ₀ Bn z) (hf : Tendsto f l' l) :
    BoundedSolutionFamily l' 𝒟 p κ₀ (fun q => Bn (f q)) (fun q => z (f q)) :=
  hf.eventually h

end UniformL2Estimate
end MonopoleEquations
