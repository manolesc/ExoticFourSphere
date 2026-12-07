import MonopoleEquations.LinearizationLimits.ShiftedInverseConvergence
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations

namespace WordValueConvergence
open ShiftedInverseConvergence

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {ι : Type} {l : Ultrafilter ι} {S : Finset X} {g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)}

section
variable (hU : ∀ a, IsOpen (𝒜.chartTargetOver (↑S)ᶜ a)) (hN : ∀ a, EventuallyUnitaryLocally (l : Filter ι) (fun n => g n a) (𝒜.chartTargetOver (↑S)ᶜ a))
include hU hN

theorem tendstoSectionsModGauge_comp_equivariant [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp] {u : ι → 𝒜.LocalFamily (DeformationDomainFiber r s V)} {u' : 𝒜.LocalFamily (DeformationDomainFiber r s V)}
    (hu : TendstoSectionsModGauge (l : Filter ι) S g P.positiveGaugeAction u u') (L : 𝒜.LocalFamily (DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V)) (hL : 𝒜.IsSmooth L)
    (heq : ∀ a x, ∀ h ∈ unitary (GaugeAmbientAlgebra r s), ∀ v, L a x (P.positiveGaugeAction h v) = P.positiveGaugeAction h (L a x v)) :
    TendstoSectionsModGauge (l : Filter ι) S g P.positiveGaugeAction (fun n a x => L a x (u n a x)) (fun a x => L a x (u' a x)) := by
  intro a
  have h0 := (tendstoSmoothLocally_const (l := (l : Filter ι)) (hU a) ((hL a).mono inter_subset_left)).bilinear
    (ContinuousLinearMap.id ℝ (DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V)) (hu a)
  refine tendstoSmoothLocally_congr h0 (fun x hx => ?_) (fun y _ => rfl)
  obtain ⟨ρ, hρ, hev⟩ := hN a x hx
  exact ⟨ρ, hρ, hev.mono fun n hn y hy => (heq a y _ (hn.mem_unitary y hy) _).symm⟩

theorem tendstoSectionsModGauge_bilinear [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp] {u v : ι → 𝒜.LocalFamily (DeformationDomainFiber r s V)}
    {u' v' : 𝒜.LocalFamily (DeformationDomainFiber r s V)} (hu : TendstoSectionsModGauge (l : Filter ι) S g P.positiveGaugeAction u u')
    (hv : TendstoSectionsModGauge (l : Filter ι) S g P.positiveGaugeAction v v') (Q : DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V)
    (heq : ∀ h ∈ unitary (GaugeAmbientAlgebra r s), ∀ p q, Q (P.positiveGaugeAction h p) (P.positiveGaugeAction h q) = P.positiveGaugeAction h (Q p q)) :
    TendstoSectionsModGauge (l : Filter ι) S g P.positiveGaugeAction (fun n a x => Q (u n a x) (v n a x)) (fun a x => Q (u' a x) (v' a x)) := by
  intro a
  have h0 := (hu a).bilinear Q (hv a)
  refine tendstoSmoothLocally_congr h0 (fun x hx => ?_) (fun y _ => rfl)
  obtain ⟨ρ, hρ, hev⟩ := hN a x hx
  exact ⟨ρ, hρ, hev.mono fun n hn y hy => (heq _ (hn.mem_unitary y hy) _ _).symm⟩

theorem tendstoSectionsModGauge_const [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp] (c0 : DeformationDomainFiber r s V)
    (heq : ∀ h ∈ unitary (GaugeAmbientAlgebra r s), P.positiveGaugeAction h c0 = c0) :
    TendstoSectionsModGauge (l : Filter ι) S g P.positiveGaugeAction (fun _ _ _ => c0) (fun _ _ => c0) := by
  intro a
  refine tendstoSmoothLocally_congr (TendstoSmoothLocally.const (l := l) (hU a) c0) (fun x hx => ?_) (fun y _ => rfl)
  obtain ⟨ρ, hρ, hev⟩ := hN a x hx
  exact ⟨ρ, hρ, hev.mono fun n hn y hy => heq _ (hn.mem_unitary y hy)⟩

end

theorem tendstoSectionsModGauge_congr {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {ρ : GaugeAmbientAlgebra r s → W → W}
    {u v : ι → 𝒜.LocalFamily W} {u' v' : 𝒜.LocalFamily W} (h : TendstoSectionsModGauge (l : Filter ι) S g ρ u u')
    (he : ∀ᶠ n in (l : Filter ι), u n = v n) (he' : u' = v') : TendstoSectionsModGauge (l : Filter ι) S g ρ v v' := by
  intro a
  refine tendstoSmoothLocally_congr (h a) (fun x _ => ⟨1, one_pos, he.mono fun n hn y _ => by rw [hn]⟩) (fun y _ => by rw [he'])

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X]
  [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜} {M : ℝ → CompatibleMetric B}
  {ι : Type} {l : Ultrafilter ι} {Bn : ι → B.EquivalentOffFinite} {tn : ι → ℝ} {cn : ι → Configuration 𝒜 r s V} {B' : B.EquivalentOffFinite} {t' : ℝ}
  {c' : Configuration 𝒜 r s V} {S : Finset X} {g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)}

theorem positiveGaugeAction_orthogonalSumMk_zero (g0 : GaugeAmbientAlgebra r s) (φ : V) : P.positiveGaugeAction g0 (orthogonalSumMk φ 0) = orthogonalSumMk (P.groupAction g0 φ) 0 := by
  apply orthogonalSum_ext
  · rfl
  · show orthogonalSumMk (InfinitesimalGaugeAlgebra.adjointAction g0 (0 : OrthogonalSum (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s))).fst) (selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction g0) (0 : OrthogonalSum (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s))).snd) = 0
    apply orthogonalSum_ext
    · show InfinitesimalGaugeAlgebra.adjointAction g0 0 = 0; exact map_zero _
    · show selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction g0) 0 = 0; exact map_zero _

theorem tendstoSectionsModGauge_wordValue [Fact ShiftedInverseTendstoModGauge] [Fact WordValuesAreSections] [Fact WordValuesUniformlyBounded] [Fact SourcesAreSmoothSections] [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp]
    (hP : P.IsQuaternionicUnitary) (hM : CompatibleMetric.IsSmoothFamily M) (hR : TendstoModGaugeOffFinite (l : Filter ι) M Bn tn cn B' t' c' S g)
    (hev : ∀ᶠ n in (l : Filter ι), tn n ∈ Icc (-1 : ℝ) 2 ∧ ((Bn n).metric M (tn n)).IsSmoothConfiguration (cn n))
    (b m : ℝ) (hBig : IsLargeShift M b m)
    (hcn : ∀ᶠ n in (l : Filter ι), (cn n).matterField ∈ (Bn n).1.positiveActionCocycle.smoothSections ∧ 𝒜.IsNormBoundedBy (cn n).matterField b ∧
      𝒜.IsNormBoundedBy ((M (tn n)).localSelfDualCurvature (cn n).potential) b) (hc' : c'.matterField ∈ B'.1.positiveActionCocycle.smoothSections) (w : OperatorWord 𝒜 r s V) (hw : w.IsAdmissible B) :
    TendstoSectionsModGauge (l : Filter ι) S g P.positiveGaugeAction (fun n => ((Bn n).metric M (tn n)).wordValue m (cn n) w) ((B'.metric M t').wordValue m c' w) := by
  have hm : 0 < m := lt_of_lt_of_le one_pos hBig.1
  have hU : ∀ a, IsOpen (𝒜.chartTargetOver (↑S)ᶜ a) := fun a => (hR.tendsto_potential a).isOpen
  have hN := hR.eventuallyUnitary
  obtain ⟨hOp, hWd, hSub, -, -, ⟨Q₁, Q₂, hQf, hQeq⟩, hCeq⟩ := (Fact.out : SourcesAreSmoothSections) r s V X P 𝒜 B (M t') hP
  have step : ∀ w : OperatorWord 𝒜 r s V, w.IsAdmissible B → w ≠ .field →
      TendstoSectionsModGauge (l : Filter ι) S g P.positiveGaugeAction (fun n => w.sourceTerm P (((Bn n).metric M (tn n)).wordValue m (cn n)))
        (w.sourceTerm P ((B'.metric M t').wordValue m c')) →
      TendstoSectionsModGauge (l : Filter ι) S g P.positiveGaugeAction (fun n => ((Bn n).metric M (tn n)).wordValue m (cn n) w)
        ((B'.metric M t').wordValue m c' w) := by
    intro w hw hne hsrc
    obtain ⟨C, hC⟩ := (Fact.out : WordValuesUniformlyBounded) r s V X P 𝒜 B M hP hM b m hBig w hw
    have hwS : ∀ B₁ : B.EquivalentOffFinite, w.IsAdmissible B₁.1 := fun B₁ => (hWd w hw).1 B₁.1 B₁.2.1
    have hVS' := ((Fact.out : WordValuesAreSections) r s V X P 𝒜 B'.1 (B'.metric M t') hP m c' hm ⟨hR.limit_isConfiguration, hc'⟩).1 w (hwS B')
    have hVS := (hev.and hcn).mono fun n hn => ((Fact.out : WordValuesAreSections) r s V X P 𝒜 (Bn n).1
      ((Bn n).metric M (tn n)) hP m (cn n) hm ⟨hn.1.2, hn.2.1⟩).1 w (hwS (Bn n))
    have hf : ∀ᶠ n in (l : Filter ι), (Bn n).1.positiveFieldCocycle.IsSmoothSection (w.sourceTerm P (((Bn n).metric M (tn n)).wordValue m (cn n))) ∧
        𝒜.IsNormBoundedBy (w.sourceTerm P (((Bn n).metric M (tn n)).wordValue m (cn n))) C :=
      (hVS.and (hev.and hcn)).mono fun n hn => ⟨hn.1.2.1,
        (hC (tn n) hn.2.1.1 (Bn n) (cn n) ⟨hn.2.1.2, hn.2.2.1⟩ hn.2.2.2.1 hn.2.2.2.2 w (hSub w)).2⟩
    have hGr := (Fact.out : ShiftedInverseTendstoModGauge) r s V X P 𝒜 B M hP hM ι l Bn tn cn B' t' c' S g hR hev m _ _ C hm hf
      hVS'.2.1 hsrc
    exact tendstoSectionsModGauge_congr hGr (hVS.mono fun n hn => (hn.2.2.1 hne).1.symm) (hVS'.2.2.1 hne).1.symm
  induction w with
  | field =>
    intro a
    have h := tendstoSmoothLocally_orthogonalSumMk (hR.tendsto_matterField a) (TendstoSmoothLocally.const (l := l) (hU a) (0 : OrthogonalSum (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s))))
    exact h.congr_of_forall_eq (fun n y => (positiveGaugeAction_orthogonalSumMk_zero _ _).symm) (fun y => rfl)
  | applyMap o w ih =>
    obtain ⟨ho, hw'⟩ := hw
    obtain ⟨-, -, ⟨L, CL, hLsm, hLe, -⟩, hoeq⟩ := hOp o ho
    refine step _ ⟨ho, hw'⟩ (by intro h; cases h) ?_
    have h := tendstoSectionsModGauge_comp_equivariant hU hN (ih hw') L hLsm fun a x h hh v => by rw [hLe, hLe, hoeq a x h hh]
    exact tendstoSectionsModGauge_congr h (Eventually.of_forall fun n => funext fun a => funext fun x => hLe _ _ _)
      (funext fun a => funext fun x => hLe _ _ _)
  | momentMap w w' ih ih' =>
    obtain ⟨h1, h2⟩ := hw
    refine step _ ⟨h1, h2⟩ (by intro h; cases h) ?_
    have h := tendstoSectionsModGauge_bilinear hU hN (ih h1) (ih' h2) Q₁ fun h hh p q => (hQeq h hh p q).1
    exact tendstoSectionsModGauge_congr h (Eventually.of_forall fun n => funext fun a => funext fun x => (hQf _ _).1)
      (funext fun a => funext fun x => (hQf _ _).1)
  | action w w' ih ih' =>
    obtain ⟨h1, h2⟩ := hw
    refine step _ ⟨h1, h2⟩ (by intro h; cases h) ?_
    have h := tendstoSectionsModGauge_bilinear hU hN (ih h1) (ih' h2) Q₂ fun h hh p q => (hQeq h hh p q).2
    exact tendstoSectionsModGauge_congr h (Eventually.of_forall fun n => funext fun a => funext fun x => (hQf _ _).2)
      (funext fun a => funext fun x => (hQf _ _).2)
  | constant b0 =>
    exact step _ hw (by intro h; cases h) (tendstoSectionsModGauge_const hU hN _ fun h hh => hCeq h hh b0)

end
end WordValueConvergence

theorem wordValuesTendstoModGauge_holds [Fact ShiftedInverseTendstoModGauge] [Fact WordValuesAreSections] [Fact WordValuesUniformlyBounded] [Fact SourcesAreSmoothSections] [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure]
    [Fact UniformContDiffBoundComp] : WordValueTendstoModGauge := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ P 𝒜 B M hP hM ι l Bn tn cn B' t' c' S g hR hev b m hBig hcn hc' w hw
  exact WordValueConvergence.tendstoSectionsModGauge_wordValue hP hM hR hev b m hBig hcn hc' w hw

instance instFactWordValuesConverge
    [Fact ShiftedInverseTendstoModGauge] [Fact WordValuesAreSections] [Fact WordValuesUniformlyBounded] [Fact SourcesAreSmoothSections] [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp] :
    Fact WordValueTendstoModGauge := ⟨wordValuesTendstoModGauge_holds⟩
end MonopoleEquations
