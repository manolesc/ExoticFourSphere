import MonopoleEquations.ThinTubeGluing.DiagonalLiftExistence
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations.PullbackDiagonalLift
open MonopoleEquations PlanarFieldEquations DeckPeriodicTubeSolutions QuasiChartPullback LeftRightQuaternionMul

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}
  {M : CompatibleMetric B} {Ω : Set X} {L : DeckLattice} {ρ : ℝ} (T : TubeCoveringChart M Ω L ρ)

theorem exists_sign_diagonalLift_eq (hB : B.HasDiagonalTransitions) {a b : Fin 𝒜.numCharts} {W₁ W₂ : Set RealFourSpace} {k₁ k₂ : RealFourSpace → SpinGaugeMonoid 2 2}
    (h₁ : T.DiagonalLift a W₁ k₁) (h₂ : T.DiagonalLift b W₂ k₂) {y : RealFourSpace} (hy : y ∈ W₁ ∩ W₂) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      (∀ᶠ z in 𝓝 y, k₂ z = diagonalGaugeElement (ε : ℍ) (ε : ℍ) * (k₁ z * B.liftedTransition a b ((𝒜.chart a ∘ T.coveringMap) z))) ∧
      (∀ A'' : GaugePotential 2 2, transitionPotential branchedCoverMetric.orthonormalFrame (𝒜.chart a ∘ T.coveringMap) k₁
        (transitionPotential (M.frame a) (𝒜.transition a b) (B.liftedTransition a b) A'') y =
        transitionPotential branchedCoverMetric.orthonormalFrame (𝒜.transition a b ∘ (𝒜.chart a ∘ T.coveringMap)) (fun z => k₁ z * B.liftedTransition a b ((𝒜.chart a ∘ T.coveringMap) z)) A'' y) ∧
      (𝒜.transition a b ∘ (𝒜.chart a ∘ T.coveringMap)) y = (𝒜.chart b ∘ T.coveringMap) y := by
  set W0 := W₁ ∩ W₂
  have hW0 : IsOpen W0 := (isOpen_of_diagonalLift T h₁).inter (isOpen_of_diagonalLift T h₂)
  have src : ∀ z ∈ W0, T.coveringMap z ∈ (𝒜.chart a).source ∧ T.coveringMap z ∈ (𝒜.chart b).source :=
    fun z hz => ⟨(h₁.subset hz.1).2, (h₂.subset hz.2).2⟩
  have T1 : IsTransition branchedCoverMetric.orthonormalFrame W0 (M.frame a) (𝒜.overlap a b) (𝒜.chart a ∘ T.coveringMap) k₁ :=
    isTransition_restrict h₁.transition hW0 inter_subset_left (isOpen_overlap a b) inter_subset_left
      fun z hz => chart_apply_mem_overlap (src z hz).1 (src z hz).2
  have TC := (Fact.out : TransitionGroupoidLaws).isTransition_comp_and_potential_comp T1 (M.isTransition a b)
  have T3 : IsTransition branchedCoverMetric.orthonormalFrame W0 (M.frame b) (𝒜.chartTarget b) (𝒜.chart b ∘ T.coveringMap) k₂ :=
    isTransition_restrict h₂.transition hW0 inter_subset_right (𝒜.chart b).open_target subset_rfl
      (h₂.transition.isLocalIsometry.mapsTo.mono_left inter_subset_right)
  have hψ : ∀ z ∈ W0, (𝒜.transition a b ∘ (𝒜.chart a ∘ T.coveringMap)) z = (𝒜.chart b ∘ T.coveringMap) z := fun z hz => by
    simp only [Function.comp_apply]; exact transition_apply_chart (src z hz).1
  set kk : RealFourSpace → SpinGaugeMonoid 2 2 := fun z => k₁ z * B.liftedTransition a b ((𝒜.chart a ∘ T.coveringMap) z) with hkk
  have kdiag : ∀ z ∈ W0, kk z = diagonalGaugeElement (kk z).1 (kk z).2.1 := fun z hz => by
    have e1 := h₁.diagonal z hz.1
    have e2 := hB a b ((𝒜.chart a ∘ T.coveringMap) z) (chart_apply_mem_overlap (src z hz).1 (src z hz).2)
    simp only [hkk]
    rw [e1, e2, diagonalGaugeElement_mul]; rfl
  have sgn : ∀ z ∈ W0, ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ (k₂ z).1 = (ε : ℍ) * (kk z).1 ∧
      k₂ z = diagonalGaugeElement (ε : ℍ) (ε : ℍ) * kk z := fun z hz => by
    have hO := frameChange_eq_of_isLocalIsometry TC.1.isLocalIsometry T3.isLocalIsometry hψ hz
    obtain ⟨u1, u2, -⟩ := SelfDualCurrentCovariance.norm_eq_one_and_mem_unitary_of_isTransition TC.1 hz
    obtain ⟨hnorm, hunit, -⟩ := SelfDualCurrentCovariance.norm_eq_one_and_mem_unitary_of_isTransition T3 hz
    have h' := h₂.diagonal z hz.2
    rcases eq_or_eq_neg_of_leftRightMulCLM_eq (by rwa [norm_star]) (by rwa [norm_star]) (by rwa [norm_star])
      (by rwa [norm_star]) hO with ⟨a1, a2⟩ | ⟨a1, a2⟩
    · refine ⟨1, Or.inl rfl, ?_, ?_⟩
      · rw [star_injective a1]; simp
      · rw [h', ← star_injective a1, ← star_injective a2]
        conv_rhs => rw [kdiag z hz]
        rw [diagonalGaugeElement_mul]; simp
    · have b1 : (k₂ z).1 = -(kk z).1 := by
        rw [star_injective (a1.trans (star_neg _).symm), neg_neg]
      have b2 : (k₂ z).2.1 = -(kk z).2.1 := by
        rw [star_injective (a2.trans (star_neg _).symm), neg_neg]
      refine ⟨-1, Or.inr rfl, by rw [b1]; simp, ?_⟩
      rw [h', b1, b2]
      conv_rhs => rw [kdiag z hz]
      rw [diagonalGaugeElement_mul]; simp
  obtain ⟨ε, hε, h1y, -⟩ := sgn y hy
  have cm : ContinuousAt (fun z => (k₂ z).1 - (ε : ℍ) * (kk z).1) y := by
    have c1 : ContinuousAt k₂ y := T3.contDiffOn.continuousOn.continuousAt (hW0.mem_nhds hy)
    have c2 : ContinuousAt kk y := TC.1.contDiffOn.continuousOn.continuousAt (hW0.mem_nhds hy)
    exact (continuous_fst.continuousAt.comp c1).sub
      (continuousAt_const.mul (continuous_fst.continuousAt.comp c2))
  have small : ∀ᶠ z in 𝓝 y, ‖(k₂ z).1 - (ε : ℍ) * (kk z).1‖ < 1 := by
    have := cm.norm.eventually (gt_mem_nhds (show ‖(k₂ y).1 - (ε : ℍ) * (kk y).1‖ < 1 by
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

end
end MonopoleEquations.PullbackDiagonalLift
