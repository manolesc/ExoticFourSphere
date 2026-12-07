import MonopoleEquations.LinearizationLimits.CoupledOperatorConvergence
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations

namespace ShiftedInverseConvergence

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X]
  [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜} {M : ℝ → CompatibleMetric B}
  {ι : Type} {l : Ultrafilter ι} {Bn : ι → B.EquivalentOffFinite} {tn : ι → ℝ} {cn : ι → Configuration 𝒜 r s V} {B' : B.EquivalentOffFinite} {t' : ℝ}
  {c' : Configuration 𝒜 r s V} {S : Finset X} {g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)}

theorem tendstoSmoothLocally_shiftedInverse_on_chart [Fact DeformationOperatorLocalCalculus] [Fact OperatorsTendstoModGauge] [Fact StandardRepresentationsCompatible] [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp]
    [Fact ShiftedInverseTendstoLocallyL2] [Fact InteriorEllipticRegularity] [Fact ShiftedInverseCharacterization]
    (hP : P.IsQuaternionicUnitary) (hM : CompatibleMetric.IsSmoothFamily M) (hR : TendstoModGaugeOffFinite (l : Filter ι) M Bn tn cn B' t' c' S g)
    (hev : ∀ᶠ n in (l : Filter ι), tn n ∈ Icc (-1 : ℝ) 2 ∧ ((Bn n).metric M (tn n)).IsSmoothConfiguration (cn n))
    (m : ℝ) (f : ι → 𝒜.LocalFamily (DeformationDomainFiber r s V)) (f' : 𝒜.LocalFamily (DeformationDomainFiber r s V)) (C : ℝ) (hm : 0 < m)
    (hf : ∀ᶠ n in (l : Filter ι), (Bn n).1.positiveFieldCocycle.IsSmoothSection (f n) ∧ 𝒜.IsNormBoundedBy (f n) C) (hf' : B'.1.positiveFieldCocycle.IsSmoothSection f')
    (hs : TendstoSectionsModGauge (l : Filter ι) S g P.positiveGaugeAction f f') (a : Fin 𝒜.numCharts) :
    TendstoSmoothLocally (l : Filter ι) (𝒜.chartTargetOver (↑S)ᶜ a)
      (fun n x => P.positiveGaugeAction (g n a x) (((Bn n).metric M (tn n)).shiftedCompositeOperatorInverse m (cn n).potential (f n) a x))
      (((B'.metric M t').shiftedCompositeOperatorInverse m c'.potential f') a) := by
  have hU : IsOpen (𝒜.chartTargetOver (↑S)ᶜ a) := (hR.tendsto_potential a).isOpen
  have hUa : 𝒜.chartTargetOver (↑S)ᶜ a ⊆ 𝒜.chartTarget a := inter_subset_left
  have he' : ((M t').frame a).IsSmoothOn (𝒜.chartTargetOver (↑S)ᶜ a) := frame_isSmoothOn_mono ((M t').frame_isSmoothOn a) hU hUa
  have hA' : ContDiffOn ℝ ∞ (c'.potential a) (𝒜.chartTargetOver (↑S)ᶜ a) := (hR.limit_isConfiguration.isConnection.smooth a).mono hUa
  have hIG' := ((Fact.out : ShiftedInverseCharacterization) r s V X P 𝒜 B'.1 (B'.metric M t') hP m c'.potential hm hR.limit_isConfiguration.isConnection).2 f' hf'
  have hIG'' : (B'.metric M t').IsShiftedCompositeOperatorSolution m c'.potential f' ((B'.metric M t').shiftedCompositeOperatorInverse m c'.potential f') := hIG'.1
  have hG'sm : ContDiffOn ℝ ∞ (((B'.metric M t').shiftedCompositeOperatorInverse m c'.potential f') a) (𝒜.chartTargetOver (↑S)ᶜ a) :=
    (hIG''.1.1.1 a).mono hUa
  have hIG : ∀ᶠ n in (l : Filter ι), ((Bn n).metric M (tn n)).IsShiftedCompositeOperatorSolution m (cn n).potential (f n)
      (((Bn n).metric M (tn n)).shiftedCompositeOperatorInverse m (cn n).potential (f n)) := (hev.and hf).mono fun n hn =>
    (((Fact.out : ShiftedInverseCharacterization) r s V X P 𝒜 (Bn n).1 ((Bn n).metric M (tn n)) hP m (cn n).potential hm hn.1.2.isConnection).2
      (f n) hn.2.1).1
  have hG'eq : ∀ y ∈ 𝒜.chartTargetOver (↑S)ᶜ a, m • ((B'.metric M t').shiftedCompositeOperatorInverse m c'.potential f') a y + P.adjointChiralCodiffOperator ((M t').frame a) (c'.potential a)
      (P.unperturbedDeformationOperator ((M t').frame a) (c'.potential a) (((B'.metric M t').shiftedCompositeOperatorInverse m c'.potential f') a)) y = f' a y := fun y hy => by
    have h := hIG''.2 a y (hUa hy); rwa [equivalentOffFinite_metric_frame] at h
  have hloc : ∀ x ∈ 𝒜.chartTargetOver (↑S)ᶜ a, ∃ ρ > 0, ball x ρ ⊆ 𝒜.chartTargetOver (↑S)ᶜ a ∧ ∀ᶠ n in (l : Filter ι),
      IsSmoothUnitaryOn (g n a) (ball x ρ) ∧ ((M (tn n)).frame a).IsSmoothOn (ball x ρ) ∧
      ContDiffOn ℝ ∞ ((cn n).potential a) (ball x ρ) ∧
      ContDiffOn ℝ ∞ ((((Bn n).metric M (tn n)).shiftedCompositeOperatorInverse m (cn n).potential (f n)) a) (ball x ρ) ∧
      ∀ y ∈ ball x ρ, m • (((Bn n).metric M (tn n)).shiftedCompositeOperatorInverse m (cn n).potential (f n)) a y + P.adjointChiralCodiffOperator ((M (tn n)).frame a) ((cn n).potential a)
        (P.unperturbedDeformationOperator ((M (tn n)).frame a) ((cn n).potential a) ((((Bn n).metric M (tn n)).shiftedCompositeOperatorInverse m (cn n).potential (f n)) a)) y = f n a y := by
    intro x hx
    obtain ⟨ρ, hρ, hunit⟩ := hR.eventuallyUnitary a x hx
    obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU x hx
    have hb0 : ball x (min ρ ε) ⊆ 𝒜.chartTargetOver (↑S)ᶜ a := (ball_subset_ball (min_le_right _ _)).trans hεU
    have hb0' : ball x (min ρ ε) ⊆ ball x ρ := ball_subset_ball (min_le_left _ _)
    refine ⟨min ρ ε, lt_min hρ hε, hb0, ?_⟩
    filter_upwards [hunit, hev, hIG] with n hn hc hg
    refine ⟨⟨hn.contDiffOn.mono hb0', fun y hy => hn.mem_unitary y (hb0' hy)⟩,
      frame_isSmoothOn_mono ((M (tn n)).frame_isSmoothOn a) isOpen_ball (hb0.trans hUa),
      (hc.2.isConnection.smooth a).mono (hb0.trans hUa), (hg.1.1.1 a).mono (hb0.trans hUa), fun y hy => ?_⟩
    have h := hg.2 a y (hUa (hb0 hy)); rwa [equivalentOffFinite_metric_frame] at h
  have hecv : TendstoSmoothLocally (l : Filter ι) (𝒜.chartTargetOver (↑S)ᶜ a) (fun n => (M (tn n)).frame a) ((M t').frame a) :=
    tendstoSmoothLocally_mono (tendstoSmoothLocally_of_contDiffOn_prod (𝒜.chart a).open_target (fun z : ℝ × RealFourSpace => (M z.1).frame a z.2) (hM a) tn t' hR.tendsto_time) hU hUa
  have hGL := fun K hKU hK => (Fact.out : ShiftedInverseTendstoLocallyL2) r s V X P 𝒜 B M hP hM ι l Bn tn cn B' t' c' S g hR hev m f f' C hm
    hf hf' hs a K hKU hK
  exact tendstoSmoothLocally_positiveGaugeAction_of_tendsto_integral P hU m (E := fun n => (M (tn n)).frame a) (A := fun n => (cn n).potential a) (gg := fun n => g n a)
    (G := fun n => (((Bn n).metric M (tn n)).shiftedCompositeOperatorInverse m (cn n).potential (f n)) a) (F0 := fun n => f n a)
    hP he' hecv hA' hG'sm hG'eq hloc (tendstoSmoothLocally_deformationZerothOrderTerm hP hM hR hev a) (tendstoSmoothLocally_adjointDeformationZerothOrderTerm hP hM hR hev a) (hs a)
    (fun K hKU hK => (hGL K hKU hK).1) (fun K hKU hK => (hGL K hKU hK).2)

end ShiftedInverseConvergence

theorem shiftedInverseTendstoModGauge [Fact DeformationOperatorLocalCalculus] [Fact OperatorsTendstoModGauge] [Fact StandardRepresentationsCompatible] [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp]
    [Fact ShiftedInverseTendstoLocallyL2] [Fact InteriorEllipticRegularity] [Fact ShiftedInverseCharacterization] : ShiftedInverseTendstoModGauge := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ P 𝒜 B M hP hM ι l Bn tn cn B' t' c' S g hR hev m f f' C hm hf hf' hs a
  exact ShiftedInverseConvergence.tendstoSmoothLocally_shiftedInverse_on_chart hP hM hR hev m f f' C hm hf hf' hs a

instance instFactSolutionGraphConvergence
    [Fact DeformationOperatorLocalCalculus] [Fact OperatorsTendstoModGauge] [Fact StandardRepresentationsCompatible] [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp]
    [Fact ShiftedInverseTendstoLocallyL2] [Fact InteriorEllipticRegularity] [Fact ShiftedInverseCharacterization] : Fact ShiftedInverseTendstoModGauge := ⟨shiftedInverseTendstoModGauge⟩

end MonopoleEquations
