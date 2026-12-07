import MonopoleEquations.LinearizationLimits.ScalarPartInnerProductIdentity
open scoped Quaternion RealInnerProductSpace ContDiff Topology Manifold
open Set Filter MeasureTheory Metric
noncomputable section
namespace MonopoleEquations
namespace DeformationScalarPartLimit
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}
  {M : ℝ → CompatibleMetric B}
variable {ι : Type} {l : Ultrafilter ι} {Bn : ι → B.EquivalentOffFinite} {tn : ι → ℝ} {cn : ι → Configuration 𝒜 r s V} {B' : B.EquivalentOffFinite}
  {t' : ℝ} {c' : Configuration 𝒜 r s V} {S : Finset X} {g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)}

theorem tendstoSectionsModGauge_gaugeAlgebraComponent [Fact StandardRepresentationsCompatible] [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp] (hP : P.IsQuaternionicUnitary)
    {B₀ : LiftedPrincipalBundle P 𝒜} (M₀ : CompatibleMetric B₀)
    {σn : ι → 𝒜.LocalFamily (DeformationDomainFiber r s V)} {σ : 𝒜.LocalFamily (DeformationDomainFiber r s V)} (h : TendstoSectionsModGauge (l : Filter ι) S g (gaugeAction P.domainFiberTangentAction) σn σ) :
    TendstoSectionsModGauge (l : Filter ι) S g (gaugeAction gaugeAdjointAction) (fun n => gaugeAlgebraComponent (σn n)) (gaugeAlgebraComponent σ) := by
  obtain ⟨-, -, ⟨gWp', -, -, -, gAd, -⟩, -⟩ := (@Fact.out StandardRepresentationsCompatible _) r s V X P 𝒜 B₀ M₀ hP
  intro a
  have h1 := (h a).continuousLinearMap ((orthogonalSumFst (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s))).comp (orthogonalSumSnd V (OrthogonalSum (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s)))))
  refine h1.congr_of_forall_eq (fun n x => ?_) (fun x => ?_)
  · rw [gWp', gAd]
    simp [QuaternionicRepresentation.positiveGaugeAction, orthogonalSumMk, gaugeAlgebraComponent, orthogonalSumFst, orthogonalSumSnd]
  · simp [gaugeAlgebraComponent, orthogonalSumFst, orthogonalSumSnd]

theorem tendstoSectionsModGauge_deformationScalarPart [Fact StandardRepresentationsCompatible] [Fact OperatorsTendstoModGauge] [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp] (hP : P.IsQuaternionicUnitary)
    (hM : CompatibleMetric.IsSmoothFamily M) (hc : TendstoModGaugeOffFinite (l : Filter ι) M Bn tn cn B' t' c' S g)
    (hev : ∀ᶠ n in (l : Filter ι), tn n ∈ Icc (-1 : ℝ) 2 ∧ ((Bn n).metric M (tn n)).IsSmoothConfiguration (cn n))
    {wn : ι → 𝒜.LocalFamily (ConfigurationFibre r s V)} {w : 𝒜.LocalFamily (ConfigurationFibre r s V)} (hs : ∀ᶠ n in (l : Filter ι), 𝒜.IsSmooth (wn n))
    (h : TendstoSectionsModGauge (l : Filter ι) S g (gaugeAction P.configurationFibreAction) wn w) :
    TendstoSectionsModGauge (l : Filter ι) S g (gaugeAction gaugeAdjointAction) (fun n => deformationScalarPart (M (tn n)) (cn n) (wn n)) (deformationScalarPart (M t') c' w) := by
  obtain ⟨-, -, ⟨-, -, gP, -, gAd, -, -, -, -, gZ⟩, -⟩ := (@Fact.out StandardRepresentationsCompatible _) r s V X P 𝒜 B (M 0) hP
  have hO := (@Fact.out OperatorsTendstoModGauge _) r s V X P 𝒜 B M hP hM ι l Bn tn cn B' t' c' S g hc hev
  have hΦ : TendstoSectionsModGauge (l : Filter ι) S g (gaugeAction P.positiveAction) (fun n => (cn n).matterField) c'.matterField := by
    rw [gP]; exact hc.tendsto_matterField
  have hZ := ((hO.2.2.2.2 (fun _ => 0) 0 (fun n => (cn n).matterField) c'.matterField wn w tendsto_const_nhds hΦ).2 hs h)
  intro a
  have h1 := (hZ a).continuousLinearMap ((orthogonalSumFst (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s))).comp
    (orthogonalSumFst (OrthogonalSum (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s))) V))
  refine h1.congr_of_forall_eq (fun n x => ?_) (fun x => ?_)
  · rw [gZ, gAd]
    simp [orthogonalSumMk, deformationScalarPart, orthogonalSumFst]
  · simp [deformationScalarPart, orthogonalSumFst]

end DeformationScalarPartLimit
end MonopoleEquations
