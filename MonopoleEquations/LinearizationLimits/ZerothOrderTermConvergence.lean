import MonopoleEquations.LinearizationLimits.DeformationOperatorLocalForm
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations

namespace ShiftedInverseConvergence

def starCLM (r s : ℕ) : GaugeAmbientAlgebra r s →L[ℝ] GaugeAmbientAlgebra r s := LinearMap.toContinuousLinearMap
  { toFun := star
    map_add' := star_add
    map_smul' := fun c a => by
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
      · change star (c • a.1 i) = c • star (a.1 i)
        ext <;> simp
      · change star (c • a.2 i) = c • star (a.2 i)
        apply Complex.ext <;> simp }

theorem contDiffOn_star {r s : ℕ} {g : RealFourSpace → GaugeAmbientAlgebra r s} {O : Set RealFourSpace} (hg : ContDiffOn ℝ ∞ g O) :
    ContDiffOn ℝ ∞ (fun y => star (g y)) O := (starCLM r s).contDiff.comp_contDiffOn hg

theorem contDiff_smul_of_tsupport_subset {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {β : RealFourSpace → ℝ} (hβ : ContDiff ℝ ∞ β)
    {O : Set RealFourSpace} (hO : IsOpen O) {h : RealFourSpace → W} (hh : ContDiffOn ℝ ∞ h O) (hs : tsupport β ⊆ O) :
    ContDiff ℝ ∞ (fun y => β y • h y) := by
  rw [contDiff_iff_contDiffAt]; intro y
  by_cases hy : y ∈ O
  · exact hβ.contDiffAt.smul (hh.contDiffAt (hO.mem_nhds hy))
  · have h0 := (notMem_tsupport_iff_eventuallyEq.1 (fun h' => hy (hs h')))
    have : (fun y => β y • h y) =ᶠ[𝓝 y] fun _ => 0 := h0.mono fun z hz => by simp [hz]
    exact contDiffAt_const.congr_of_eventuallyEq this

theorem frame_isSmoothOn_mono {e : Frame} {U U' : Set RealFourSpace} (h : e.IsSmoothOn U) (hU' : IsOpen U')
    (hs : U' ⊆ U) : e.IsSmoothOn U' :=
  ⟨hU', h.contDiffOn.mono hs, fun x hx => h.isInvertible x (hs hx)⟩

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X]
  [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜} {M : ℝ → CompatibleMetric B}
  {ι : Type} {l : Ultrafilter ι} {Bn : ι → B.EquivalentOffFinite} {tn : ι → ℝ} {cn : ι → Configuration 𝒜 r s V} {B' : B.EquivalentOffFinite} {t' : ℝ}
  {c' : Configuration 𝒜 r s V} {S : Finset X} {g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)}

theorem tendstoSmoothLocally_deformationZerothOrderTerm [Fact DeformationOperatorLocalCalculus] [Fact OperatorsTendstoModGauge] [Fact StandardRepresentationsCompatible] [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp]
    (hP : P.IsQuaternionicUnitary) (hM : CompatibleMetric.IsSmoothFamily M) (hR : TendstoModGaugeOffFinite (l : Filter ι) M Bn tn cn B' t' c' S g)
    (hev : ∀ᶠ n in (l : Filter ι), tn n ∈ Icc (-1 : ℝ) 2 ∧ ((Bn n).metric M (tn n)).IsSmoothConfiguration (cn n)) (a : Fin 𝒜.numCharts) :
    TendstoSmoothLocally (l : Filter ι) (𝒜.chartTargetOver (↑S)ᶜ a)
      (fun n => deformationZerothOrderTerm P ((M (tn n)).frame a) (gaugeTransform ((M (tn n)).frame a) (g n a) ((cn n).potential a)))
      (deformationZerothOrderTerm P ((M t').frame a) (c'.potential a)) := by
  have hU : IsOpen (𝒜.chartTargetOver (↑S)ᶜ a) := (hR.tendsto_potential a).isOpen
  have hUa : 𝒜.chartTargetOver (↑S)ᶜ a ⊆ 𝒜.chartTarget a := inter_subset_left
  have he' : ((M t').frame a).IsSmoothOn (𝒜.chartTargetOver (↑S)ᶜ a) := frame_isSmoothOn_mono ((M t').frame_isSmoothOn a) hU hUa
  have hA' : ContDiffOn ℝ ∞ (c'.potential a) (𝒜.chartTargetOver (↑S)ᶜ a) := (hR.limit_isConfiguration.isConnection.smooth a).mono hUa
  have hop := (Fact.out : OperatorsTendstoModGauge) r s V X P 𝒜 B M hP hM ι l Bn tn cn B' t' c' S g hR hev
  obtain ⟨-, -, ⟨hWp, hWneg, -⟩, -⟩ := (Fact.out : StandardRepresentationsCompatible) r s V X P 𝒜 B (M t') hP
  refine tendstoSmoothLocally_clm_of_apply hU fun v => ?_
  refine tendstoSmoothLocally_of_local hU ((contDiffOn_zerothOrderTerms P hP he' hA').1.clm_apply contDiffOn_const) fun x0 hx0 => ?_
  obtain ⟨ρ, hρ, hunit⟩ := hR.eventuallyUnitary a x0 hx0
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU x0 hx0
  have hρ0 : 0 < min ρ ε := lt_min hρ hε
  have hb0 : ball x0 (min ρ ε) ⊆ 𝒜.chartTargetOver (↑S)ᶜ a := (ball_subset_ball (min_le_right _ _)).trans hεU
  have hb0' : ball x0 (min ρ ε) ⊆ ball x0 ρ := ball_subset_ball (min_le_left _ _)
  have hunit0 : ∀ᶠ n in (l : Filter ι), IsSmoothUnitaryOn (g n a) (ball x0 (min ρ ε)) :=
    hunit.mono fun n h => ⟨h.contDiffOn.mono hb0', fun y hy => h.mem_unitary y (hb0' hy)⟩
  let β : ContDiffBump x0 := ⟨min ρ ε / 4, min ρ ε / 2, by positivity, by linarith⟩
  have hβs : tsupport β ⊆ ball x0 (min ρ ε) := by
    rw [β.tsupport_eq]; exact closedBall_subset_ball (show min ρ ε / 2 < min ρ ε by linarith)
  have hβ1 : ∀ y ∈ ball x0 (min ρ ε / 4), β y = 1 := fun y hy =>
    β.one_of_mem_closedBall (ball_subset_closedBall hy)
  have hβ0 : ∀ y ∉ ball x0 (min ρ ε), β y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport (fun h => hy (hβs h))
  let u : ι → 𝒜.LocalFamily (DeformationDomainFiber r s V) := fun n a' y => if a' = a then β y • P.positiveGaugeAction (star (g n a y)) v else 0
  let u' : 𝒜.LocalFamily (DeformationDomainFiber r s V) := fun a' y => if a' = a then β y • v else 0
  have hsm : ∀ᶠ n in (l : Filter ι), 𝒜.IsSmooth (u n) := hunit0.mono fun n hn a' => by
    by_cases h : a' = a
    · simp only [u, if_pos h]; subst h
      exact (contDiff_smul_of_tsupport_subset β.contDiff isOpen_ball (contDiffOn_positiveGaugeAction P hP (contDiffOn_star hn.contDiffOn) contDiffOn_const)
        hβs).contDiffOn
    · simp only [u, if_neg h]; exact contDiffOn_const
  have hsec : TendstoSectionsModGauge (l : Filter ι) S g (gaugeAction P.domainFiberTangentAction) u u' := by
    rw [hWp]; intro a'
    by_cases h : a' = a
    · subst h
      have h0 : TendstoSmoothLocally (l : Filter ι) (𝒜.chartTargetOver (↑S)ᶜ a') (fun _ y => β y • v) (fun y => β y • v) :=
        tendstoSmoothLocally_const hU (β.contDiff.smul contDiff_const).contDiffOn
      refine tendstoSmoothLocally_congr h0 (fun x _ => ⟨1, one_pos, hunit0.mono fun n hn y _ => ?_⟩) (fun y _ => by simp [u'])
      simp only [u, if_pos rfl]
      by_cases hy : y ∈ ball x0 (min ρ ε)
      · rw [positiveGaugeAction_smul P hP, positiveGaugeAction_positiveGaugeAction_star P hP (hn.mem_unitary y hy)]
      · rw [hβ0 y hy, zero_smul, zero_smul, positiveGaugeAction_zero P hP]
    · have h0 := TendstoSmoothLocally.const (l := l) (hR.tendsto_potential a').isOpen (0 : DeformationDomainFiber r s V)
      exact h0.congr_of_forall_eq (fun n y => by simp [u, h, positiveGaugeAction_zero P hP]) (fun y => by simp [u', h])
  have hD := (hop.2.1 u u' hsm hsec).1
  rw [hWneg] at hD
  have hDa := hD a
  have hV : ball x0 (min ρ ε / 4) ⊆ ball x0 (min ρ ε) := ball_subset_ball (by linarith)
  refine ⟨ball x0 (min ρ ε / 4), isOpen_ball, mem_ball_self (by positivity), ?_⟩
  refine tendstoSmoothLocally_congr (tendstoSmoothLocally_mono hDa isOpen_ball (hV.trans hb0)) (fun x hx => ?_) (fun y hy => ?_)
  · obtain ⟨δ, hδ, hδV⟩ := Metric.isOpen_iff.1 isOpen_ball x hx
    refine ⟨δ, hδ, ?_⟩
    filter_upwards [hunit0, hev] with n hn hcfg
    intro y hy
    have hyV := hδV hy
    have hy0 := hV hyV
    have heU : ((M (tn n)).frame a).IsSmoothOn (ball x0 (min ρ ε)) :=
      frame_isSmoothOn_mono ((M (tn n)).frame_isSmoothOn a) isOpen_ball (hb0.trans hUa)
    have hAU : ContDiffOn ℝ ∞ ((cn n).potential a) (ball x0 (min ρ ε)) := (hcfg.2.isConnection.smooth a).mono (hb0.trans hUa)
    have hw : ContDiffOn ℝ ∞ (fun z => P.positiveGaugeAction (star (g n a z)) v) (ball x0 (min ρ ε)) :=
      contDiffOn_positiveGaugeAction P hP (contDiffOn_star hn.contDiffOn) contDiffOn_const
    have h1 : (fun _ => v) =ᶠ[𝓝 y] fun z => P.positiveGaugeAction (g n a z) (P.positiveGaugeAction (star (g n a z)) v) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hy0) fun z hz => (positiveGaugeAction_positiveGaugeAction_star P hP (hn.mem_unitary z hz) v).symm
    have h2 : (fun z => P.positiveGaugeAction (star (g n a z)) v) =ᶠ[𝓝 y] u n a :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hyV) fun z hz => by
        simp only [u, if_pos rfl, hβ1 z hz, one_smul]
    show deformationZerothOrderTerm P ((M (tn n)).frame a) (gaugeTransform ((M (tn n)).frame a) (g n a) ((cn n).potential a)) y v =
      P.negativeGaugeAction (g n a y) (P.unperturbedDeformationOperator ((M (tn n)).frame a) ((cn n).potential a) (u n a) y)
    rw [← deformationOperator_const P hP, deformationOperator_congr_of_eventuallyEq P hP _ _ h1 (differentiableAt_const v),
      deformationOperator_gaugeTransform P hP heU hAU hn hy0 (differentiableAt_of_contDiffOn_of_isOpen isOpen_ball hw hy0),
      deformationOperator_congr_of_eventuallyEq P hP _ _ h2 (differentiableAt_of_contDiffOn_of_isOpen isOpen_ball hw hy0)]
  · show deformationZerothOrderTerm P ((M t').frame a) (c'.potential a) y v = P.unperturbedDeformationOperator ((M t').frame a) (c'.potential a) (u' a) y
    have h3 : (fun _ => v) =ᶠ[𝓝 y] u' a :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hy) fun z hz => by
        simp only [u', if_pos rfl, hβ1 z hz, one_smul]
    rw [← deformationOperator_const P hP, deformationOperator_congr_of_eventuallyEq P hP _ _ h3 (differentiableAt_const v)]

theorem tendstoSmoothLocally_adjointDeformationZerothOrderTerm [Fact DeformationOperatorLocalCalculus] [Fact OperatorsTendstoModGauge] [Fact StandardRepresentationsCompatible] [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp]
    (hP : P.IsQuaternionicUnitary) (hM : CompatibleMetric.IsSmoothFamily M) (hR : TendstoModGaugeOffFinite (l : Filter ι) M Bn tn cn B' t' c' S g)
    (hev : ∀ᶠ n in (l : Filter ι), tn n ∈ Icc (-1 : ℝ) 2 ∧ ((Bn n).metric M (tn n)).IsSmoothConfiguration (cn n)) (a : Fin 𝒜.numCharts) :
    TendstoSmoothLocally (l : Filter ι) (𝒜.chartTargetOver (↑S)ᶜ a)
      (fun n => adjointDeformationZerothOrderTerm P ((M (tn n)).frame a) (gaugeTransform ((M (tn n)).frame a) (g n a) ((cn n).potential a)))
      (adjointDeformationZerothOrderTerm P ((M t').frame a) (c'.potential a)) := by
  have hU : IsOpen (𝒜.chartTargetOver (↑S)ᶜ a) := (hR.tendsto_potential a).isOpen
  have hUa : 𝒜.chartTargetOver (↑S)ᶜ a ⊆ 𝒜.chartTarget a := inter_subset_left
  have he' : ((M t').frame a).IsSmoothOn (𝒜.chartTargetOver (↑S)ᶜ a) := frame_isSmoothOn_mono ((M t').frame_isSmoothOn a) hU hUa
  have hA' : ContDiffOn ℝ ∞ (c'.potential a) (𝒜.chartTargetOver (↑S)ᶜ a) := (hR.limit_isConfiguration.isConnection.smooth a).mono hUa
  have hop := (Fact.out : OperatorsTendstoModGauge) r s V X P 𝒜 B M hP hM ι l Bn tn cn B' t' c' S g hR hev
  obtain ⟨-, -, ⟨hWp, hWneg, -⟩, -⟩ := (Fact.out : StandardRepresentationsCompatible) r s V X P 𝒜 B (M t') hP
  refine tendstoSmoothLocally_clm_of_apply hU fun v => ?_
  refine tendstoSmoothLocally_of_local hU ((contDiffOn_zerothOrderTerms P hP he' hA').2.clm_apply contDiffOn_const) fun x0 hx0 => ?_
  obtain ⟨ρ, hρ, hunit⟩ := hR.eventuallyUnitary a x0 hx0
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU x0 hx0
  have hρ0 : 0 < min ρ ε := lt_min hρ hε
  have hb0 : ball x0 (min ρ ε) ⊆ 𝒜.chartTargetOver (↑S)ᶜ a := (ball_subset_ball (min_le_right _ _)).trans hεU
  have hb0' : ball x0 (min ρ ε) ⊆ ball x0 ρ := ball_subset_ball (min_le_left _ _)
  have hunit0 : ∀ᶠ n in (l : Filter ι), IsSmoothUnitaryOn (g n a) (ball x0 (min ρ ε)) :=
    hunit.mono fun n h => ⟨h.contDiffOn.mono hb0', fun y hy => h.mem_unitary y (hb0' hy)⟩
  let β : ContDiffBump x0 := ⟨min ρ ε / 4, min ρ ε / 2, by positivity, by linarith⟩
  have hβs : tsupport β ⊆ ball x0 (min ρ ε) := by
    rw [β.tsupport_eq]; exact closedBall_subset_ball (show min ρ ε / 2 < min ρ ε by linarith)
  have hβ1 : ∀ y ∈ ball x0 (min ρ ε / 4), β y = 1 := fun y hy =>
    β.one_of_mem_closedBall (ball_subset_closedBall hy)
  have hβ0 : ∀ y ∉ ball x0 (min ρ ε), β y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport (fun h => hy (hβs h))
  let u : ι → 𝒜.LocalFamily (DeformationTargetFiber r s V) := fun n a' y => if a' = a then β y • P.negativeGaugeAction (star (g n a y)) v else 0
  let u' : 𝒜.LocalFamily (DeformationTargetFiber r s V) := fun a' y => if a' = a then β y • v else 0
  have hsm : ∀ᶠ n in (l : Filter ι), 𝒜.IsSmooth (u n) := hunit0.mono fun n hn a' => by
    by_cases h : a' = a
    · simp only [u, if_pos h]; subst h
      exact (contDiff_smul_of_tsupport_subset β.contDiff isOpen_ball (contDiffOn_negativeGaugeAction P hP (contDiffOn_star hn.contDiffOn) contDiffOn_const)
        hβs).contDiffOn
    · simp only [u, if_neg h]; exact contDiffOn_const
  have hsec : TendstoSectionsModGauge (l : Filter ι) S g (gaugeAction P.targetFiberTangentAction) u u' := by
    rw [hWneg]; intro a'
    by_cases h : a' = a
    · subst h
      have h0 : TendstoSmoothLocally (l : Filter ι) (𝒜.chartTargetOver (↑S)ᶜ a') (fun _ y => β y • v) (fun y => β y • v) :=
        tendstoSmoothLocally_const hU (β.contDiff.smul contDiff_const).contDiffOn
      refine tendstoSmoothLocally_congr h0 (fun x _ => ⟨1, one_pos, hunit0.mono fun n hn y _ => ?_⟩) (fun y _ => by simp [u'])
      simp only [u, if_pos rfl]
      by_cases hy : y ∈ ball x0 (min ρ ε)
      · rw [negativeGaugeAction_smul P hP, negativeGaugeAction_negativeGaugeAction_star P hP (hn.mem_unitary y hy)]
      · rw [hβ0 y hy, zero_smul, zero_smul, negativeGaugeAction_zero P hP]
    · have h0 := TendstoSmoothLocally.const (l := l) (hR.tendsto_potential a').isOpen (0 : DeformationTargetFiber r s V)
      exact h0.congr_of_forall_eq (fun n y => by simp [u, h, negativeGaugeAction_zero P hP]) (fun y => by simp [u', h])
  have hD := (hop.2.2.1 u u' hsm hsec)
  rw [hWp] at hD
  have hDa := hD a
  have hV : ball x0 (min ρ ε / 4) ⊆ ball x0 (min ρ ε) := ball_subset_ball (by linarith)
  refine ⟨ball x0 (min ρ ε / 4), isOpen_ball, mem_ball_self (by positivity), ?_⟩
  refine tendstoSmoothLocally_congr (tendstoSmoothLocally_mono hDa isOpen_ball (hV.trans hb0)) (fun x hx => ?_) (fun y hy => ?_)
  · obtain ⟨δ, hδ, hδV⟩ := Metric.isOpen_iff.1 isOpen_ball x hx
    refine ⟨δ, hδ, ?_⟩
    filter_upwards [hunit0, hev] with n hn hcfg
    intro y hy
    have hyV := hδV hy
    have hy0 := hV hyV
    have heU : ((M (tn n)).frame a).IsSmoothOn (ball x0 (min ρ ε)) :=
      frame_isSmoothOn_mono ((M (tn n)).frame_isSmoothOn a) isOpen_ball (hb0.trans hUa)
    have hAU : ContDiffOn ℝ ∞ ((cn n).potential a) (ball x0 (min ρ ε)) := (hcfg.2.isConnection.smooth a).mono (hb0.trans hUa)
    have hw : ContDiffOn ℝ ∞ (fun z => P.negativeGaugeAction (star (g n a z)) v) (ball x0 (min ρ ε)) :=
      contDiffOn_negativeGaugeAction P hP (contDiffOn_star hn.contDiffOn) contDiffOn_const
    have h1 : (fun _ => v) =ᶠ[𝓝 y] fun z => P.negativeGaugeAction (g n a z) (P.negativeGaugeAction (star (g n a z)) v) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hy0) fun z hz => (negativeGaugeAction_negativeGaugeAction_star P hP (hn.mem_unitary z hz) v).symm
    have h2 : (fun z => P.negativeGaugeAction (star (g n a z)) v) =ᶠ[𝓝 y] u n a :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hyV) fun z hz => by
        simp only [u, if_pos rfl, hβ1 z hz, one_smul]
    show adjointDeformationZerothOrderTerm P ((M (tn n)).frame a) (gaugeTransform ((M (tn n)).frame a) (g n a) ((cn n).potential a)) y v =
      P.positiveGaugeAction (g n a y) (P.adjointChiralCodiffOperator ((M (tn n)).frame a) ((cn n).potential a) (u n a) y)
    rw [← adjointChiralCodiffOperator_const P hP, adjointChiralCodiffOperator_congr_of_eventuallyEq P hP _ _ h1 (differentiableAt_const v),
      adjointChiralCodiffOperator_gaugeTransform P hP heU hAU hn hy0 (differentiableAt_of_contDiffOn_of_isOpen isOpen_ball hw hy0),
      adjointChiralCodiffOperator_congr_of_eventuallyEq P hP _ _ h2 (differentiableAt_of_contDiffOn_of_isOpen isOpen_ball hw hy0)]
  · show adjointDeformationZerothOrderTerm P ((M t').frame a) (c'.potential a) y v = P.adjointChiralCodiffOperator ((M t').frame a) (c'.potential a) (u' a) y
    have h3 : (fun _ => v) =ᶠ[𝓝 y] u' a :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hy) fun z hz => by
        simp only [u', if_pos rfl, hβ1 z hz, one_smul]
    rw [← adjointChiralCodiffOperator_const P hP, adjointChiralCodiffOperator_congr_of_eventuallyEq P hP _ _ h3 (differentiableAt_const v)]

end ShiftedInverseConvergence
end MonopoleEquations
