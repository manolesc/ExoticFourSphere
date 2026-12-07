import MonopoleEquations.APrioriEstimates.LocalChartLift
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations.QuasiChartPullback
open MonopoleEquations LeftRightQuaternionMul

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}
  {S : ConformalStructureData B} {Ω : Set X} {p : X} {Q : IsometricBallChart S.metric.frameGeometry Ω p}

theorem isOpen_overlap (b b' : Fin 𝒜.numCharts) : IsOpen (𝒜.overlap b b') :=
  (𝒜.chart b).isOpen_inter_preimage_symm (𝒜.chart b').open_source

theorem chart_apply_mem_overlap {b b' : Fin 𝒜.numCharts} {q : X} (hb : q ∈ (𝒜.chart b).source) (hb' : q ∈ (𝒜.chart b').source) :
    𝒜.chart b q ∈ 𝒜.overlap b b' :=
  ⟨(𝒜.chart b).map_source hb, by simp only [mem_preimage, (𝒜.chart b).left_inv hb]; exact hb'⟩

theorem transition_apply_chart {b b' : Fin 𝒜.numCharts} {q : X} (hb : q ∈ (𝒜.chart b).source) :
    𝒜.transition b b' (𝒜.chart b q) = 𝒜.chart b' q := by
  simp only [FiniteAtlas.transition, Function.comp_apply, (𝒜.chart b).left_inv hb]

theorem exists_sign_lift_eq_mul_liftedTransition [Fact LeftRightMulIsDoubleCover] [Fact TransitionGroupoidLaws] (hB : B.HasDiagonalTransitions) (L L' : LocalChartLift Q) {y : RealFourSpace}
    (hy : y ∈ L.domain ∩ L'.domain) : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      (∀ᶠ z in 𝓝 y, L'.lift z = diagonalGaugeElement (ε : ℍ) (ε : ℍ) * (L.lift z * B.liftedTransition L.chartIndex L'.chartIndex ((𝒜.chart L.chartIndex ∘ Q.map) z))) ∧
      (∀ A'' : GaugePotential 2 2, transitionPotential Q.frame (𝒜.chart L.chartIndex ∘ Q.map) L.lift
        (transitionPotential (S.metric.frame L.chartIndex) (𝒜.transition L.chartIndex L'.chartIndex) (B.liftedTransition L.chartIndex L'.chartIndex) A'') y =
        transitionPotential Q.frame (𝒜.transition L.chartIndex L'.chartIndex ∘ (𝒜.chart L.chartIndex ∘ Q.map)) (fun z => L.lift z * B.liftedTransition L.chartIndex L'.chartIndex ((𝒜.chart L.chartIndex ∘ Q.map) z)) A'' y) ∧
      (𝒜.transition L.chartIndex L'.chartIndex ∘ (𝒜.chart L.chartIndex ∘ Q.map)) y = (𝒜.chart L'.chartIndex ∘ Q.map) y := by
  set b := L.chartIndex
  set b' := L'.chartIndex
  set W0 := L.domain ∩ L'.domain
  have hW0 : IsOpen W0 := L.isOpen_domain.inter L'.isOpen_domain
  have src : ∀ z ∈ W0, Q.map z ∈ (𝒜.chart b).source ∧ Q.map z ∈ (𝒜.chart b').source :=
    fun z hz => ⟨(L.domain_subset hz.1).2, (L'.domain_subset hz.2).2⟩
  have T1 : IsTransition Q.frame W0 (S.metric.frame b) (𝒜.overlap b b') (𝒜.chart b ∘ Q.map) L.lift :=
    isTransition_restrict L.isTransition hW0 inter_subset_left (isOpen_overlap b b') inter_subset_left
      fun z hz => chart_apply_mem_overlap (src z hz).1 (src z hz).2
  have TC := (Fact.out : TransitionGroupoidLaws).isTransition_comp_and_potential_comp T1 (S.metric.isTransition b b')
  have T3 : IsTransition Q.frame W0 (S.metric.frame b') (𝒜.chartTarget b') (𝒜.chart b' ∘ Q.map) L'.lift :=
    isTransition_restrict L'.isTransition hW0 inter_subset_right (𝒜.chart b').open_target subset_rfl (L'.isTransition.isLocalIsometry.mapsTo.mono_left inter_subset_right)
  have hψ : ∀ z ∈ W0, (𝒜.transition b b' ∘ (𝒜.chart b ∘ Q.map)) z = (𝒜.chart b' ∘ Q.map) z := fun z hz => by
    simp only [Function.comp_apply]; exact transition_apply_chart (src z hz).1
  set kk : RealFourSpace → SpinGaugeMonoid 2 2 := fun z => L.lift z * B.liftedTransition b b' ((𝒜.chart b ∘ Q.map) z) with hkk
  have kdiag : ∀ z ∈ W0, kk z = diagonalGaugeElement (kk z).1 (kk z).2.1 := fun z hz => by
    have e1 := L.lift_eq_diagonal z hz.1
    have e2 := hB b b' ((𝒜.chart b ∘ Q.map) z) (chart_apply_mem_overlap (src z hz).1 (src z hz).2)
    simp only [hkk]
    rw [e1, e2, diagonalGaugeElement_mul]; rfl
  have sgn : ∀ z ∈ W0, ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ (L'.lift z).1 = (ε : ℍ) * (kk z).1 ∧
      L'.lift z = diagonalGaugeElement (ε : ℍ) (ε : ℍ) * kk z := fun z hz => by
    have hO := frameChange_eq_of_isLocalIsometry TC.1.isLocalIsometry T3.isLocalIsometry hψ hz
    obtain ⟨u1, u2, -⟩ := SelfDualCurrentCovariance.norm_eq_one_and_mem_unitary_of_isTransition TC.1 hz
    obtain ⟨hnorm, hunit, -⟩ := SelfDualCurrentCovariance.norm_eq_one_and_mem_unitary_of_isTransition T3 hz
    have h' := L'.lift_eq_diagonal z hz.2
    rcases eq_or_eq_neg_of_leftRightMulCLM_eq (by rwa [norm_star]) (by rwa [norm_star]) (by rwa [norm_star])
      (by rwa [norm_star]) hO with ⟨a1, a2⟩ | ⟨a1, a2⟩
    · refine ⟨1, Or.inl rfl, ?_, ?_⟩
      · rw [star_injective a1]; simp
      · rw [h', ← star_injective a1, ← star_injective a2]
        conv_rhs => rw [kdiag z hz]
        rw [diagonalGaugeElement_mul]; simp
    · have b1 : (L'.lift z).1 = -(kk z).1 := by
        rw [star_injective (a1.trans (star_neg _).symm), neg_neg]
      have b2 : (L'.lift z).2.1 = -(kk z).2.1 := by
        rw [star_injective (a2.trans (star_neg _).symm), neg_neg]
      refine ⟨-1, Or.inr rfl, by rw [b1]; simp, ?_⟩
      rw [h', b1, b2]
      conv_rhs => rw [kdiag z hz]
      rw [diagonalGaugeElement_mul]; simp
  obtain ⟨ε, hε, h1y, -⟩ := sgn y hy
  have cm : ContinuousAt (fun z => (L'.lift z).1 - (ε : ℍ) * (kk z).1) y := by
    have c1 : ContinuousAt L'.lift y := T3.contDiffOn.continuousOn.continuousAt (hW0.mem_nhds hy)
    have c2 : ContinuousAt kk y := TC.1.contDiffOn.continuousOn.continuousAt (hW0.mem_nhds hy)
    exact (continuous_fst.continuousAt.comp c1).sub
      (continuousAt_const.mul (continuous_fst.continuousAt.comp c2))
  have small : ∀ᶠ z in 𝓝 y, ‖(L'.lift z).1 - (ε : ℍ) * (kk z).1‖ < 1 := by
    have := cm.norm.eventually (gt_mem_nhds (show ‖(L'.lift y).1 - (ε : ℍ) * (kk y).1‖ < 1 by
      rw [h1y, sub_self, norm_zero]; norm_num))
    exact this
  refine ⟨ε, hε, ?_, fun A'' => TC.2 A'' y hy, hψ y hy⟩
  filter_upwards [small, hW0.mem_nhds hy] with z hz hzW
  obtain ⟨ε', hε', h1, h2⟩ := sgn z hzW
  obtain ⟨u1, -, -⟩ := SelfDualCurrentCovariance.norm_eq_one_and_mem_unitary_of_isTransition TC.1 hzW
  have : ε' = ε := by
    by_contra hne
    have hε'' : ε' = -ε := by
      rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl <;> first | rfl | (exfalso; exact hne rfl) | norm_num
    rw [h1, hε'', ← sub_mul] at hz
    have : ‖((-ε : ℝ) : ℍ) - (ε : ℍ)‖ = 2 := by
      rw [show ((-ε : ℝ) : ℍ) - (ε : ℍ) = ((-2 * ε : ℝ) : ℍ) by rw [← Quaternion.coe_sub]; congr 1; ring, Quaternion.norm_coe]
      rcases hε with rfl | rfl <;> norm_num
    rw [norm_mul, this, u1] at hz
    norm_num at hz
  rw [h2, this]

theorem pulledFields_eq_of_mem_inter [Fact LeftRightMulIsDoubleCover] [Fact TransitionGroupoidLaws] (hB : B.HasDiagonalTransitions) {c : Configuration 𝒜 2 2 RepresentationSpace} (hc : S.metric.IsSmoothConfiguration c)
    (L L' : LocalChartLift Q) {y : RealFourSpace} (hy : y ∈ L.domain ∩ L'.domain) : L'.pulledPotential c y = L.pulledPotential c y ∧ L'.pulledMatterField c y = L.pulledMatterField c y := by
  have hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)
  obtain ⟨ε, hε, hev, hcomp, hψy⟩ := exists_sign_lift_eq_mul_liftedTransition hB L L' hy
  have hK := (Fact.out : TransitionGroupoidLaws).transition_eq_of_isIneffectiveCentral (e := Q.frame) hV (isIneffectiveCentral_diagonalGaugeElement_of_sign hε) hev hψy.symm
  have hs1 : Q.map y ∈ (𝒜.chart L.chartIndex).source := (L.domain_subset hy.1).2
  have hs2 : Q.map y ∈ (𝒜.chart L'.chartIndex).source := (L'.domain_subset hy.2).2
  have hov := chart_apply_mem_overlap hs1 hs2
  constructor
  · simp only [LocalChartLift.pulledPotential]
    rw [hK.1, ← hcomp]
    exact (transA_apply_eq_of_apply_eq _ _ _ (hc.isConnection.eq_transitionPotential L.chartIndex L'.chartIndex _ hov)).symm
  · simp only [LocalChartLift.pulledMatterField]
    rw [hK.2.1, (((Fact.out : TransitionGroupoidLaws).action_mul hV).2.2 _ _).1, ContinuousLinearMap.mul_apply]
    congr 1
    rw [hc.isSmoothSection.2 L.chartIndex L'.chartIndex _ hov]
    simp only [LiftedPrincipalBundle.positiveActionCocycle, Function.comp_apply, transition_apply_chart hs1]

end
end MonopoleEquations.QuasiChartPullback
