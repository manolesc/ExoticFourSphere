import MonopoleEquations.LinearizationLimits.CompactSetEventualBounds
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ShiftedInverseEnergyEstimate

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V}

theorem standardRepresentation_cocycles_eq [Fact StandardRepresentationsCompatible] (hP : P.IsQuaternionicUnitary) (B0 : LiftedPrincipalBundle P 𝒜) (M0 : CompatibleMetric B0) :
    IsQuotientOrthogonalRep P P.domainFiberTangentAction ∧ IsQuotientOrthogonalRep P P.targetFiberTangentAction ∧ B0.associatedCocycle P.domainFiberTangentAction = B0.positiveFieldCocycle ∧ B0.associatedCocycle P.targetFiberTangentAction = B0.negativeFieldCocycle ∧
      gaugeAction P.domainFiberTangentAction = P.positiveGaugeAction ∧ gaugeAction P.targetFiberTangentAction = P.negativeGaugeAction := by
  obtain ⟨⟨-, -, -, -, -, h1, h2, -⟩, ⟨-, -, -, -, -, h3, h4, -⟩, ⟨h5, h6, -⟩, -⟩ :=
    (‹Fact StandardRepresentationsCompatible›).out r s V X P 𝒜 B0 M0 hP
  exact ⟨h1, h2, h3, h4, h5, h6⟩

section
variable {B : LiftedPrincipalBundle P 𝒜} (B' : B.EquivalentOffFinite) (M : ℝ → CompatibleMetric B) (t : ℝ)
theorem metric_l2NormSq {W : Type} [NormedAddCommGroup W] (u : 𝒜.LocalFamily W) : (B'.metric M t).l2NormSq u = (M t).l2NormSq u :=
  integral_eq_of_hasSameSpinTransitions (M t) B'.2.1 _
theorem metric_localDeformationOperator (A : Fin 𝒜.numCharts → GaugePotential r s) (u : 𝒜.LocalFamily (DeformationDomainFiber r s V)) : (B'.metric M t).localDeformationOperator A u = (M t).localDeformationOperator A u := rfl
theorem metric_localDeformationAdjoint (A : Fin 𝒜.numCharts → GaugePotential r s) (u : 𝒜.LocalFamily (DeformationTargetFiber r s V)) : (B'.metric M t).localDeformationAdjoint A u = (M t).localDeformationAdjoint A u := rfl
theorem metric_frame : (B'.metric M t).frame = (M t).frame := rfl
end

section
variable {B : LiftedPrincipalBundle P 𝒜} {M : ℝ → CompatibleMetric B} {ι : Type} {l : Ultrafilter ι} {Bn : ι → B.EquivalentOffFinite} {tn : ι → ℝ}
  {cn : ι → Configuration 𝒜 r s V} {B' : B.EquivalentOffFinite} {t' : ℝ} {c' : Configuration 𝒜 r s V} {S : Finset X}
  {g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)}

theorem exists_cutoff_approximating_sections [Fact ExistsTransportedSectionSequence] [Fact ConvergentSectionsCalculus] [Fact OperatorsTendstoModGauge] [Fact ShiftedInverseCharacterization] [Fact DeformationOperatorLocalCalculus] [Fact DeformationOperatorGlobalProperties]
    [Fact StandardRepresentationsCompatible] [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact AtlasPropertiesHold] [Fact HasMetricConnectionCalculus]
    (hP : P.IsQuaternionicUnitary) (hM : CompatibleMetric.IsSmoothFamily M) (hR : TendstoModGaugeOffFinite (l : Filter ι) M Bn tn cn B' t' c' S g)
    (hev : ∀ᶠ n in (l : Filter ι), tn n ∈ Icc (-1 : ℝ) 2 ∧ ((Bn n).metric M (tn n)).IsSmoothConfiguration (cn n))
    {m : ℝ} (hm : 0 < m) {f : ι → 𝒜.LocalFamily (DeformationDomainFiber r s V)} {f' : 𝒜.LocalFamily (DeformationDomainFiber r s V)} {C : ℝ}
    (hf : ∀ᶠ n in (l : Filter ι), (Bn n).1.positiveFieldCocycle.IsSmoothSection (f n) ∧ 𝒜.IsNormBoundedBy (f n) C) (hf' : B'.1.positiveFieldCocycle.IsSmoothSection f')
    (hfc : TendstoSectionsModGauge (l : Filter ι) S g P.positiveGaugeAction f f') (hCf : 𝒜.IsNormBoundedBy f' C)
    {Bu Bχ : ℝ} (hBu : 𝒜.IsNormBoundedBy ((B'.metric M t').shiftedCompositeOperatorInverse m c'.potential f') Bu)
    (hBχ : 𝒜.IsNormBoundedBy ((M t').localDeformationOperator c'.potential ((B'.metric M t').shiftedCompositeOperatorInverse m c'.potential f')) Bχ)
    {ε : ℝ} (hε : 0 < ε) {β : X → ℝ} (hβ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ β)
    (hβO : ∃ O, IsOpen O ∧ ↑S ⊆ O ∧ ∀ q ∈ O, β q = 0)
    (hβ1 : (M t').l2NormSq (𝒜.localize fun q => 1 - β q) ≤ ε)
    (hβ2 : (M t').l2NormSq (fun c => covariantDeriv ((M t').frame c) (0 : Connection ℝ) (𝒜.localize β c)) ≤ ε) :
    ∃ (a : ι → 𝒜.LocalFamily (DeformationDomainFiber r s V)) (b : ι → 𝒜.LocalFamily (DeformationTargetFiber r s V)),
      (∀ᶠ n in (l : Filter ι),
        (M (tn n)).l2NormSq (((Bn n).metric M (tn n)).shiftedCompositeOperatorInverse m (cn n).potential (f n) - a n) ≤
          (2 * C ^ 2 + 2 * ((∑ i, ‖P.adjointDeformationSymbol i‖) * Bχ) ^ 2 + ((∑ i, ‖P.deformationSymbol i‖) * Bu) ^ 2 + 2) / min m 1 ^ 2 * ε ∧
        (M (tn n)).l2NormSq ((M (tn n)).localDeformationOperator (cn n).potential (((Bn n).metric M (tn n)).shiftedCompositeOperatorInverse m (cn n).potential (f n)) -
          (M (tn n)).localDeformationOperator (cn n).potential (a n)) ≤
          (2 * C ^ 2 + 2 * ((∑ i, ‖P.adjointDeformationSymbol i‖) * Bχ) ^ 2 + ((∑ i, ‖P.deformationSymbol i‖) * Bu) ^ 2 + 2) / min m 1 ^ 2 * ε ∧
        (M (tn n)).l2NormSq (b n - (M (tn n)).localDeformationOperator (cn n).potential (a n)) ≤ (((∑ i, ‖P.deformationSymbol i‖) * Bu) ^ 2 + 1) * ε ∧
        (Bn n).1.positiveFieldCocycle.IsSmoothSection (a n) ∧ (Bn n).1.negativeFieldCocycle.IsSmoothSection (b n)) ∧
      TendstoSectionsModGauge (l : Filter ι) S g P.positiveGaugeAction a (fun c x => 𝒜.localize β c x • (B'.metric M t').shiftedCompositeOperatorInverse m c'.potential f' c x) ∧
      TendstoSectionsModGauge (l : Filter ι) S g P.negativeGaugeAction b
        (fun c x => 𝒜.localize β c x • 𝒜.indicatorTarget ((M t').localDeformationOperator c'.potential ((B'.metric M t').shiftedCompositeOperatorInverse m c'.potential f')) c x) := by
  have hAt := isAdmissible_of_fact 𝒜
  have hpot' : (B'.metric M t').IsConnection c'.potential := hR.limit_isConfiguration.isConnection
  obtain ⟨-, hgr'⟩ := (‹Fact ShiftedInverseCharacterization›).out r s V X P 𝒜 B'.1 (B'.metric M t') hP m c'.potential hm hpot'
  obtain ⟨⟨hu'sec, heq'⟩, -⟩ := hgr' f' hf'
  obtain ⟨hWp', hWminus', -, -, -, -, -, -, hA'⟩ := (‹Fact DeformationOperatorGlobalProperties›).out r s V X P 𝒜 B'.1 (B'.metric M t') hP
  obtain ⟨-, -, hdp', hdm', -⟩ := hA' c'.potential hpot'
  obtain ⟨okp, okm, hκp', hκm', hgp, hgm⟩ := standardRepresentation_cocycles_eq hP B'.1 (B'.metric M t')
  have hκnp : ∀ n, (Bn n).1.associatedCocycle P.domainFiberTangentAction = (Bn n).1.positiveFieldCocycle := fun n =>
    (standardRepresentation_cocycles_eq hP (Bn n).1 ((Bn n).metric M (tn n))).2.2.1
  have hκnm : ∀ n, (Bn n).1.associatedCocycle P.targetFiberTangentAction = (Bn n).1.negativeFieldCocycle := fun n =>
    (standardRepresentation_cocycles_eq hP (Bn n).1 ((Bn n).metric M (tn n))).2.2.2.1
  have hFG := l2NormSq_cutoff_defects_le hP (B'.metric M t') hpot' hβ hf' hu'sec.1 heq' hCf hBu hBχ
  simp only [metric_l2NormSq, metric_localDeformationAdjoint, metric_localDeformationOperator, metric_frame] at hFG
  obtain ⟨hF', hG'⟩ := hFG
  generalize hu' : (B'.metric M t').shiftedCompositeOperatorInverse m c'.potential f' = u' at hu'sec heq' hBu hBχ hF' hG' ⊢
  have hCp' := (‹Fact HasSmoothSectionCalculus›).out (B'.metric M t').frameGeometry B'.1.positiveFieldCocycle B'.1.positiveFieldCocycle
  have hCm' := (‹Fact HasSmoothSectionCalculus›).out (B'.metric M t').frameGeometry B'.1.negativeFieldCocycle B'.1.negativeFieldCocycle
  have hdpu' : B'.1.negativeFieldCocycle.IsSmoothSection ((M t').localDeformationOperator c'.potential u') := hdp' u' hu'sec.1
  have hσa : B'.1.positiveFieldCocycle.IsSmoothSection (fun c x => 𝒜.localize β c x • u' c x) :=
    hCp'.isSmoothSection_smul (hAt.isCompatible_localize β) (hAt.isSmooth_localize hβ) hu'sec.1
  have hσas : (fun c x => 𝒜.localize β c x • u' c x) ∈ B'.1.positiveFieldCocycle.smoothSections :=
    ⟨hσa, fun c x hx => by simp [hu'sec.2 c x hx]⟩
  have hσb : B'.1.negativeFieldCocycle.IsSmoothSection (fun c x => 𝒜.localize β c x • 𝒜.indicatorTarget ((M t').localDeformationOperator c'.potential u') c x) :=
    hCm'.isSmoothSection_smul (hAt.isCompatible_localize β) (hAt.isSmooth_localize hβ) (hCm'.isSmoothSection_indicatorTarget hdpu')
  have hσbs : (fun c x => 𝒜.localize β c x • 𝒜.indicatorTarget ((M t').localDeformationOperator c'.potential u') c x) ∈ B'.1.negativeFieldCocycle.smoothSections :=
    ⟨hσb, fun c x hx => by simp [FiniteAtlas.indicatorTarget, hx]⟩
  obtain ⟨O, hO, hSO, hβ0⟩ := hβO
  have hvan : ∀ c, ∀ x ∈ 𝒜.chartTargetOver O c, 𝒜.localize β c x = 0 := fun c x hx => hβ0 _ hx.2
  have TS := (‹Fact ExistsTransportedSectionSequence›).out r s V X P 𝒜 B M hP hM ι l Bn tn cn B' t' c' S g hR hev
  obtain ⟨a, ⟨Oa, hOa, hSOa, hea⟩, hSCa⟩ := TS (DeformationDomainFiber r s V) P.domainFiberTangentAction okp _ (by rw [hκp']; exact hσas)
    ⟨O, hO, hSO, fun c x hx => by simp [hvan c x hx]⟩
  obtain ⟨b, ⟨Ob, hOb, hSOb, heb⟩, hSCb⟩ := TS (DeformationTargetFiber r s V) P.targetFiberTangentAction okm _ (by rw [hκm']; exact hσbs)
    ⟨O, hO, hSO, fun c x hx => by simp [hvan c x hx]⟩
  rw [hgp] at hSCa
  rw [hgm] at hSCb
  simp only [hκnp] at hea
  simp only [hκnm] at heb
  refine ⟨a, b, ?_, hSCa, hSCb⟩
  have SPp := (‹Fact ConvergentSectionsCalculus›).out r s V X P 𝒜 B M hP hM ι l Bn tn cn B' t' c' S g hR hev (DeformationDomainFiber r s V) P.domainFiberTangentAction okp
  have SPm := (‹Fact ConvergentSectionsCalculus›).out r s V X P 𝒜 B M hP hM ι l Bn tn cn B' t' c' S g hR hev (DeformationTargetFiber r s V) P.targetFiberTangentAction okm
  simp only [hκnp, hκp', hgp] at SPp
  simp only [hκnm, hκm', hgm] at SPm
  have OC := (‹Fact OperatorsTendstoModGauge›).out r s V X P 𝒜 B M hP hM ι l Bn tn cn B' t' c' S g hR hev
  simp only [hgp, hgm] at OC
  obtain ⟨-, OCdp, OCdm, -⟩ := OC
  have hpotn : ∀ᶠ n in (l : Filter ι), ((Bn n).metric M (tn n)).IsConnection (cn n).potential := hev.mono fun n h => h.2.isConnection
  have hdmn : ∀ᶠ n in (l : Filter ι), (Bn n).1.positiveFieldCocycle.IsSmoothSection ((M (tn n)).localDeformationAdjoint (cn n).potential (b n)) := by
    filter_upwards [hpotn, heb] with n hn hb
    exact (((‹Fact DeformationOperatorGlobalProperties›).out r s V X P 𝒜 (Bn n).1 ((Bn n).metric M (tn n)) hP).2.2.2.2.2.2.2.2 _ hn).2.2.2.1 _
      hb.1.1
  have hdpn : ∀ᶠ n in (l : Filter ι), (Bn n).1.negativeFieldCocycle.IsSmoothSection ((M (tn n)).localDeformationOperator (cn n).potential (a n)) := by
    filter_upwards [hpotn, hea] with n hn ha
    exact (((‹Fact DeformationOperatorGlobalProperties›).out r s V X P 𝒜 (Bn n).1 ((Bn n).metric M (tn n)) hP).2.2.2.2.2.2.2.2 _ hn).2.2.1 _
      ha.1.1
  have hma : ∀ᶠ n in (l : Filter ι), (Bn n).1.positiveFieldCocycle.IsSmoothSection (m • a n) :=
    hea.mono fun n h => (Submodule.smul_mem _ m h.1).1
  have hmσa : B'.1.positiveFieldCocycle.IsSmoothSection (m • fun c x => 𝒜.localize β c x • u' c x) := (Submodule.smul_mem _ m hσas).1
  have hdmσb : B'.1.positiveFieldCocycle.IsSmoothSection ((M t').localDeformationAdjoint c'.potential
      (fun c x => 𝒜.localize β c x • 𝒜.indicatorTarget ((M t').localDeformationOperator c'.potential u') c x)) := hdm' _ hσb
  have hdpσa : B'.1.negativeFieldCocycle.IsSmoothSection ((M t').localDeformationOperator c'.potential (fun c x => 𝒜.localize β c x • u' c x)) := hdp' _ hσa
  have hSCma := (SPp a _ (hea.mono fun n h => h.1.1) hσa hSCa).2.2.1 (fun _ => m) m tendsto_const_nhds
  have hSCdmb := OCdm b _ (heb.mono fun n h => h.1.1.1) hSCb
  have hvn : ∀ᶠ n in (l : Filter ι), (Bn n).1.positiveFieldCocycle.IsSmoothSection (m • a n + (M (tn n)).localDeformationAdjoint (cn n).potential (b n)) := by
    filter_upwards [hma, hdmn] with n h1 h2
    exact ((‹Fact HasSmoothSectionCalculus›).out (B'.metric M t').frameGeometry (Bn n).1.positiveFieldCocycle (Bn n).1.positiveFieldCocycle).isSmoothSection_add h1 h2
  have hv' : B'.1.positiveFieldCocycle.IsSmoothSection ((m • fun c x => 𝒜.localize β c x • u' c x) + (M t').localDeformationAdjoint c'.potential
      (fun c x => 𝒜.localize β c x • 𝒜.indicatorTarget ((M t').localDeformationOperator c'.potential u') c x)) := hCp'.isSmoothSection_add hmσa hdmσb
  have hSCv := ((SPp (fun n => m • a n) _ hma hmσa hSCma).2.2.2 _ _ hdmn hdmσb hSCdmb).1
  have hSCdpa := (OCdp a _ (hea.mono fun n h => h.1.1.1) hSCa).1
  have hvv : ∀ᶠ n in (l : Filter ι), 𝒜.VanishesOn (Oa ∩ Ob) (m • a n + (M (tn n)).localDeformationAdjoint (cn n).potential (b n)) := by
    filter_upwards [hea, heb] with n ha hb c x hx
    have hxa : x ∈ 𝒜.chartTargetOver Oa c := ⟨hx.1, hx.2.1⟩
    have hxb : x ∈ 𝒜.chartTargetOver Ob c := ⟨hx.1, hx.2.2⟩
    have hev0 : b n c =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(hAt.isOpen_chartImage Ob hOb c).mem_nhds hxb] with y hy
      exact hb.2 c y hy
    simp only [Pi.add_apply, Pi.smul_apply, ha.2 c x hxa, smul_zero, zero_add]
    exact adjointChiralCodiffOperator_eq_zero_of_eventuallyEq_zero P hP _ _ hev0
  have hvw : ∀ᶠ n in (l : Filter ι), 𝒜.VanishesOn Oa ((M (tn n)).localDeformationOperator (cn n).potential (a n)) := by
    filter_upwards [hea] with n ha c x hx
    have hev0 : a n c =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(hAt.isOpen_chartImage Oa hOa c).mem_nhds hx] with y hy
      exact ha.2 c y hy
    exact deformationOperator_eq_zero_of_eventuallyEq_zero P hP _ _ hev0
  obtain ⟨Cv, hCv⟩ := ((SPp _ _ hvn hv' hSCv).2.1 (Oa ∩ Ob) (hOa.inter hOb) (subset_inter hSOa hSOb) hvv).2
  obtain ⟨Cw, hCw⟩ := ((SPm _ _ hdpn hdpσa hSCdpa).2.1 Oa hOa hSOa hvw).2
  obtain ⟨Cb, hCb⟩ := ((SPm b _ (heb.mono fun n h => h.1.1) hσb hSCb).2.1 Ob hOb hSOb (heb.mono fun n h => h.2)).2
  have bdm : ∀ {W : Type} [NormedAddCommGroup W] {u : 𝒜.LocalFamily W} {C₁ C₂ : ℝ}, 𝒜.IsNormBoundedBy u C₁ → C₁ ≤ C₂ →
      𝒜.IsNormBoundedBy u C₂ := fun h hC c x hx => (h c x hx).trans hC
  have hTF := (((SPp f f' (hf.mono fun n h => h.1) hf' hfc).2.2.2 _ _ hvn hv' hSCv).2.2 (max C Cv)
    (by filter_upwards [hf, hCv] with n h1 h2
        exact ⟨bdm h1.2 (le_max_left _ _), bdm h2 (le_max_right _ _)⟩)).2
  have hTG := (((SPm b _ (heb.mono fun n h => h.1.1) hσb hSCb).2.2.2 _ _ hdpn hdpσa hSCdpa).2.2 (max Cb Cw)
    (by filter_upwards [hCb, hCw] with n h1 h2
        exact ⟨bdm h1 (le_max_left _ _), bdm h2 (le_max_right _ _)⟩)).2
  beta_reduce at hTF hTG
  have hF2 := hTF.eventually (Iic_mem_nhds (lt_add_of_pos_right _ hε))
  have hG2 := hTG.eventually (Iic_mem_nhds (lt_add_of_pos_right _ hε))
  have hF'' := hF'.trans (add_le_add (mul_le_mul_of_nonneg_left hβ1 (by positivity))
    (mul_le_mul_of_nonneg_left hβ2 (by positivity)))
  have hG'' := hG'.trans (mul_le_mul_of_nonneg_left hβ2 (by positivity))
  filter_upwards [hev, hf, hea, heb, hF2, hG2] with n hn hfn ha hb hF2n hG2n
  have hpot := hn.2.isConnection
  obtain ⟨-, hgrn⟩ := (‹Fact ShiftedInverseCharacterization›).out r s V X P 𝒜 (Bn n).1 ((Bn n).metric M (tn n)) hP m (cn n).potential hm hpot
  obtain ⟨⟨hun, heqn⟩, -⟩ := hgrn (f n) hfn.1
  have hE := sq_min_one_mul_l2NormSq_sub_le hP ((Bn n).metric M (tn n)) hm hpot hfn.1 hun.1 ha.1.1 hb.1.1 heqn
  simp only [metric_l2NormSq, metric_localDeformationOperator, metric_localDeformationAdjoint] at hE
  have n1 := l2NormSq_nonneg (M (tn n)) (((Bn n).metric M (tn n)).shiftedCompositeOperatorInverse m (cn n).potential (f n) - a n)
  have n2' := l2NormSq_nonneg (M (tn n)) ((M (tn n)).localDeformationOperator (cn n).potential (((Bn n).metric M (tn n)).shiftedCompositeOperatorInverse m (cn n).potential (f n)) -
    (M (tn n)).localDeformationOperator (cn n).potential (a n))
  have hμ : 0 < min m 1 ^ 2 := by have := lt_min hm one_pos; positivity
  have key : min m 1 ^ 2 * ((M (tn n)).l2NormSq (((Bn n).metric M (tn n)).shiftedCompositeOperatorInverse m (cn n).potential (f n) - a n) +
      (M (tn n)).l2NormSq ((M (tn n)).localDeformationOperator (cn n).potential (((Bn n).metric M (tn n)).shiftedCompositeOperatorInverse m (cn n).potential (f n)) -
        (M (tn n)).localDeformationOperator (cn n).potential (a n))) ≤
      (2 * C ^ 2 + 2 * ((∑ i, ‖P.adjointDeformationSymbol i‖) * Bχ) ^ 2 + ((∑ i, ‖P.deformationSymbol i‖) * Bu) ^ 2 + 2) * ε := by
    linarith [hE, hF2n, hF'', hG2n, hG'']
  refine ⟨?_, ?_, by linarith [hG2n, hG''], ha.1.1, hb.1.1⟩
  · rw [div_mul_eq_mul_div, le_div_iff₀ hμ]
    linarith [mul_nonneg hμ.le n2', key]
  · rw [div_mul_eq_mul_div, le_div_iff₀ hμ]
    linarith [mul_nonneg hμ.le n1, key]

end

end ShiftedInverseEnergyEstimate
end MonopoleEquations
