import MonopoleEquations.LinearizationLimits.DeformationScalarPartConvergence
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

theorem isQuotientOrthogonalRep_adjoint_and_associatedCocycle_eq [Fact StandardRepresentationsCompatible] (hP : P.IsQuaternionicUnitary) {B₀ : LiftedPrincipalBundle P 𝒜} (M₀ : CompatibleMetric B₀) :
    IsQuotientOrthogonalRep P (gaugeAdjointAction (r := r) (s := s)) ∧ B₀.associatedCocycle gaugeAdjointAction = B₀.adjointCocycle ∧ B₀.associatedCocycle P.domainFiberTangentAction = B₀.positiveFieldCocycle ∧ B₀.associatedCocycle P.configurationFibreAction = B₀.configCocycle := by
  obtain ⟨⟨oAd, -⟩, ⟨eAd, -, -, -, -, eWp, -, eX, -⟩, -⟩ := (@Fact.out StandardRepresentationsCompatible _) r s V X P 𝒜 B₀ M₀ hP
  exact ⟨oAd, eAd, eWp, eX⟩

theorem tendsto_l2NormSq_gaugeComponent_sub_deformationScalarPart [Fact ConvergentSectionsCalculus] [Fact OperatorsTendstoModGauge] [Fact StandardRepresentationsCompatible] [Fact DeformationOperatorGlobalProperties] [Fact HasSmoothOperations] [Fact HasSmoothSectionCalculus]
    [Fact AtlasPropertiesHold] [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp] (hP : P.IsQuaternionicUnitary) (hM : CompatibleMetric.IsSmoothFamily M)
    (hc : TendstoModGaugeOffFinite (l : Filter ι) M Bn tn cn B' t' c' S g)
    (hev : ∀ᶠ n in (l : Filter ι), tn n ∈ Icc (-1 : ℝ) 2 ∧ ((Bn n).metric M (tn n)).IsSmoothConfiguration (cn n))
    {σn : ι → 𝒜.LocalFamily (DeformationDomainFiber r s V)} {σ : 𝒜.LocalFamily (DeformationDomainFiber r s V)} (hσ : σ ∈ B'.1.positiveFieldCocycle.smoothSections)
    (hσn : TendstoVanishingNearSections (l : Filter ι) S g P.domainFiberTangentAction Bn σn σ)
    {wn : ι → 𝒜.LocalFamily (ConfigurationFibre r s V)} {w : 𝒜.LocalFamily (ConfigurationFibre r s V)} (hw : w ∈ B'.1.configCocycle.smoothSections)
    (hwn : TendstoVanishingNearSections (l : Filter ι) S g P.configurationFibreAction Bn wn w) :
    Tendsto (fun n => (M (tn n)).l2NormSq (fun a x => gaugeAlgebraComponent (σn n) a x - deformationScalarPart (M (tn n)) (cn n) (wn n) a x)) l
      (𝓝 ((M t').l2NormSq (fun a x => gaugeAlgebraComponent σ a x - deformationScalarPart (M t') c' w a x))) := by
  have oAd := (isQuotientOrthogonalRep_adjoint_and_associatedCocycle_eq hP (M 0)).1
  have hSP := (@Fact.out ConvergentSectionsCalculus _) r s V X P 𝒜 B M hP hM ι l Bn tn cn B' t' c' S g hc hev (InfinitesimalGaugeAlgebra r s)
    gaugeAdjointAction oAd
  obtain ⟨⟨Oσ, hOσ, hSOσ, hσev⟩, hσc⟩ := hσn
  obtain ⟨⟨Ow, hOw, hSOw, hwev⟩, hwc⟩ := hwn
  have hU : ∀ᶠ n in (l : Filter ι), ((Bn n).1.associatedCocycle gaugeAdjointAction).IsSmoothSection (gaugeAlgebraComponent (σn n)) ∧ 𝒜.VanishesOn Oσ (gaugeAlgebraComponent (σn n)) := by
    filter_upwards [hσev] with n hn
    have e := isQuotientOrthogonalRep_adjoint_and_associatedCocycle_eq hP ((Bn n).metric M 0)
    rw [e.2.1]
    rw [e.2.2.1] at hn
    exact ⟨isSmoothSection_gaugeAlgebraComponent hP ((Bn n).metric M 0) hn.1.1, fun a x hx => by simp [gaugeAlgebraComponent, hn.2 a x hx]⟩
  have hU' : (B'.1.associatedCocycle gaugeAdjointAction).IsSmoothSection (gaugeAlgebraComponent σ) := by
    rw [(isQuotientOrthogonalRep_adjoint_and_associatedCocycle_eq hP (B'.metric M 0)).2.1]; exact isSmoothSection_gaugeAlgebraComponent hP (B'.metric M 0) hσ.1
  have hUc := tendstoSectionsModGauge_gaugeAlgebraComponent hP (M 0) hσc
  have hV : ∀ᶠ n in (l : Filter ι), ((Bn n).1.associatedCocycle gaugeAdjointAction).IsSmoothSection (deformationScalarPart (M (tn n)) (cn n) (wn n)) ∧
      𝒜.VanishesOn Ow (deformationScalarPart (M (tn n)) (cn n) (wn n)) := by
    filter_upwards [hwev, hev] with n hn he
    have e := isQuotientOrthogonalRep_adjoint_and_associatedCocycle_eq hP ((Bn n).metric M 0)
    rw [e.2.1]
    rw [e.2.2.2] at hn
    exact ⟨isSmoothSection_deformationScalarPart hP ((Bn n).metric M (tn n)) he.2 hn.1.1, vanishesOn_deformationScalarPart (M (tn n)) (cn n) hOw hn.2⟩
  have hV' : (B'.1.associatedCocycle gaugeAdjointAction).IsSmoothSection (deformationScalarPart (M t') c' w) := by
    rw [(isQuotientOrthogonalRep_adjoint_and_associatedCocycle_eq hP (B'.metric M 0)).2.1]; exact isSmoothSection_deformationScalarPart hP (B'.metric M t') hc.limit_isConfiguration hw.1
  have hVc := tendstoSectionsModGauge_deformationScalarPart hP hM hc hev (hwev.mono fun n h => h.1.1.1) hwc
  obtain ⟨-, C1, hC1⟩ := (hSP _ _ (hU.mono fun n h => h.1) hU' hUc).2.1 Oσ hOσ hSOσ (hU.mono fun n h => h.2)
  obtain ⟨-, C2, hC2⟩ := (hSP _ _ (hV.mono fun n h => h.1) hV' hVc).2.1 Ow hOw hSOw (hV.mono fun n h => h.2)
  have hB : ∀ᶠ n in (l : Filter ι), 𝒜.IsNormBoundedBy (gaugeAlgebraComponent (σn n)) (max C1 C2) ∧
      𝒜.IsNormBoundedBy (deformationScalarPart (M (tn n)) (cn n) (wn n)) (max C1 C2) := by
    filter_upwards [hC1, hC2] with n h1 h2
    exact ⟨fun a x hx => (h1 a x hx).trans (le_max_left _ _), fun a x hx => (h2 a x hx).trans (le_max_right _ _)⟩
  exact ((hSP _ _ (hU.mono fun n h => h.1) hU' hUc).2.2.2 _ _ (hV.mono fun n h => h.1) hV' hVc).2.2 _ hB |>.2

end DeformationScalarPartLimit
end MonopoleEquations
