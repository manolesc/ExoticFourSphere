import MonopoleEquations.RadialAndCylinderGauges.CentralInvolutionFormulas
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Filter
noncomputable section
namespace MonopoleEquations
namespace CentralSignElements
open PlanarFieldEquations

theorem norm_le_one_of_mem_unitary (g : GaugeAmbientAlgebra 2 2) (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) : ‖g‖ ≤ 1 :=
  (CStarRing.norm_of_mem_unitary hg).le

theorem isCompact_unitary : IsCompact (unitary (GaugeAmbientAlgebra 2 2) : Set (GaugeAmbientAlgebra 2 2)) :=
  Metric.isCompact_of_isClosed_isBounded isClosed_unitary
    ((Metric.isBounded_closedBall (x := (0 : GaugeAmbientAlgebra 2 2)) (r := 1)).subset fun g hg => by
      simpa using norm_le_one_of_mem_unitary g hg)

theorem eq_of_mem_actionKernel_of_norm_sub_lt_two (γ γ' : GaugeAmbientAlgebra 2 2) (h : γ ∈ actionKernel) (h' : γ' ∈ actionKernel) (hl : ‖γ - γ'‖ < 2) : γ = γ' := by
  obtain ⟨a, b, ha, hb, rfl⟩ := (mem_actionKernel_iff _).1 h
  obtain ⟨a', b', ha', hb', rfl⟩ := (mem_actionKernel_iff _).1 h'
  exact centralSignElement_eq_of_norm_sub_lt_two ha hb ha' hb' hl

theorem exists_mem_actionKernel_forall_norm_sub_le {X : Type} [TopologicalSpace X] (S : Set X) (s : X → GaugeAmbientAlgebra 2 2) (hS : IsPreconnected S)
    (hs : ContinuousOn s S) (η : ℝ) (hη1 : η < 1) (hη : ∀ x ∈ S, ∃ γ ∈ actionKernel, ‖s x - γ‖ ≤ η)
    (hne : S.Nonempty) : ∃ γ ∈ actionKernel, ∀ x ∈ S, ‖s x - γ‖ ≤ η := by
  classical
  let F : X → GaugeAmbientAlgebra 2 2 := fun x => if h : ∃ γ ∈ actionKernel, ‖s x - γ‖ ≤ η then h.choose else 1
  have hF : ∀ x ∈ S, F x ∈ actionKernel ∧ ‖s x - F x‖ ≤ η := fun x hx => by
    have h := hη x hx
    simp only [F, dif_pos h]
    exact h.choose_spec
  have hloc : ∀ x ∈ S, ∀ y ∈ S, ‖s y - s x‖ < 1 - η → F y = F x := by
    intro x hx y hy hxy
    apply eq_of_mem_actionKernel_of_norm_sub_lt_two _ _ (hF y hy).1 (hF x hx).1
    have e1 : ‖s y - F x‖ < 1 := by
      calc ‖s y - F x‖ = ‖(s y - s x) + (s x - F x)‖ := by congr 1; abel
        _ ≤ ‖s y - s x‖ + ‖s x - F x‖ := norm_add_le _ _
        _ < 1 := by linarith [(hF x hx).2]
    calc ‖F y - F x‖ = ‖(s y - F x) - (s y - F y)‖ := by congr 1; abel
      _ ≤ ‖s y - F x‖ + ‖s y - F y‖ := norm_sub_le _ _
      _ < 2 := by linarith [(hF y hy).2]
  have hcont : ContinuousOn F S := by
    intro x hx
    have hev : ∀ᶠ y in 𝓝[S] x, F x = F y := by
      have h1 : ∀ᶠ y in 𝓝[S] x, s y ∈ Metric.ball (s x) (1 - η) :=
        (hs x hx).eventually (Metric.ball_mem_nhds _ (by linarith))
      filter_upwards [h1, self_mem_nhdsWithin] with y hy hyS
      exact (hloc x hx y hyS (by rwa [Metric.mem_ball, dist_eq_norm] at hy)).symm
    exact tendsto_const_nhds.congr' hev
  obtain ⟨x₀, hx₀⟩ := hne
  refine ⟨F x₀, (hF x₀ hx₀).1, fun x hx => ?_⟩
  have := hS.constant_of_mapsTo actionKernel_finite.isDiscrete hcont (fun x hx => (hF x hx).1) hx hx₀
  rw [← this]
  exact (hF x hx).2

theorem mem_actionKernel_of_groupAction_basePointSpinor_eq [Fact BasePointOrbitFree] (g : GaugeAmbientAlgebra 2 2) (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (h : bifundamentalDoubletFirstRep.groupAction g basePointSpinor = basePointSpinor) : g ∈ actionKernel := by
  obtain ⟨C, hC⟩ := (Fact.out : BasePointOrbitFree)
  obtain ⟨γ, -, hγa, hle⟩ := hC g hg
  rw [h, sub_self, norm_zero, mul_zero] at hle
  have : g = γ := sub_eq_zero.1 (norm_le_zero_iff.1 hle)
  subst this
  exact ⟨hg, hγa⟩

theorem imaginaryUnitGauge_mul_self : imaginaryUnitGauge * imaginaryUnitGauge = centralElement ![-1, -1] ![1, 1] := by
  refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
  · fin_cases a <;> (ext <;> simp [imaginaryUnitGauge, centralElement, imaginaryUnits])
  · fin_cases b <;> simp [imaginaryUnitGauge, centralElement]

theorem imaginaryUnitGauge_mul_self_mul_centralInvolution : imaginaryUnitGauge * imaginaryUnitGauge * centralInvolution = centralSignElement 1 (-1) := by
  rw [imaginaryUnitGauge_mul_self]
  refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
  · fin_cases a <;> simp [centralInvolution, centralElement]
  · fin_cases b <;> simp [centralInvolution, centralElement]

end CentralSignElements
end MonopoleEquations

namespace MonopoleEquations
open PlanarFieldEquations CentralSignElements

theorem actionKernelProperties_of_frameChangeActionProperties [Fact FrameChangeActionProperties] [Fact BasePointOrbitFree] : ActionKernelProperties := by
  have hA : FrameChangeActionProperties := Fact.out
  have epsH : (∀ a, IsSign (![-1, 1] a)) ∧ ∀ b, (![(1 : ℂ), 1] b = 1 ∨ ![(1 : ℂ), 1] b = -1) := by
    refine ⟨fun a => ?_, fun b => ?_⟩
    · fin_cases a
      · exact Or.inr rfl
      · exact Or.inl rfl
    · fin_cases b <;> simp
  have eS : star centralInvolution = centralInvolution := star_centralElement _ _ epsH.2
  have eQ : centralInvolution * centralInvolution = 1 := centralElement_mul_self _ _ epsH.1 epsH.2
  have eAd : InfinitesimalGaugeAlgebra.adjointAction centralInvolution = InfinitesimalGaugeAlgebra.adjointAction 1 := adjointAction_eq_adjointAction_one centralInvolution (centralElement_mul_comm _ _) eS eQ
  refine ⟨⟨Submonoid.one_mem _, bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_one⟩, actionKernel_finite, fun γ hγ => ?_, centralInvolution_mem_unitary, centralElement_mul_comm _ _, eQ,
    by simp [centralInvolution, centralElement], fun v => by rw [groupAction_centralInvolution]; simp, fun v => ?_, fun y => ?_, rotationLift_two_pi_one,
    by rw [imaginaryUnitGauge_mul_self_mul_centralInvolution, mem_actionKernel_iff]; exact ⟨1, -1, Or.inl rfl, Or.inr rfl, rfl⟩,
    by rw [imaginaryUnitGauge_mul_self]; exact centralElement_mul_comm _ _, imaginaryUnitGauge_eq_torusExp, CentralSignElements.mem_actionKernel_of_groupAction_basePointSpinor_eq, norm_le_one_of_mem_unitary, isCompact_unitary,
    fun X _ S s hS hs => ⟨fun hG x hx x' hx' => hS.constant_of_mapsTo actionKernel_finite.isDiscrete hs hG hx hx',
      fun η hη1 hη hne => exists_mem_actionKernel_forall_norm_sub_le S s hS hs η hη1 hη hne⟩⟩
  · have ha1 : bifundamentalDoubletFirstRep.groupAction γ = 1 := hγ.2
    obtain ⟨a, b, ha, hb, rfl⟩ := (mem_actionKernel_iff γ).1 hγ
    have hc := centralElement_mul_comm ![a, b] ![(a : ℂ), (a : ℂ)]
    have hs : star (centralSignElement a b) = centralSignElement a b := star_centralElement _ _ (forall_isSign_and_forall_eq_one_or_neg_one ha hb).2
    have hsq : centralSignElement a b * centralSignElement a b = 1 := centralElement_mul_self _ _ (forall_isSign_and_forall_eq_one_or_neg_one ha hb).1 (forall_isSign_and_forall_eq_one_or_neg_one ha hb).2
    have hAd : InfinitesimalGaugeAlgebra.adjointAction (centralSignElement a b) = InfinitesimalGaugeAlgebra.adjointAction 1 := adjointAction_eq_adjointAction_one _ hc hs hsq
    refine ⟨hc, hsq, hs, fun γ' hγ' => ⟨⟨Submonoid.mul_mem _ hγ.1 hγ'.1, by rw [bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_mul, ha1, hγ'.2, one_mul]⟩,
      fun hl => eq_of_mem_actionKernel_of_norm_sub_lt_two _ _ hγ hγ' hl⟩, fun v => ?_, fun y => ?_, fun ξ => ?_, ?_,
      fun m g c z => gaugeAction_central_mul _ hc hs hsq ha1 m g c z⟩
    · rw [fieldSymmetryAction_central _ hAd ha1]; exact hA.2.1 v
    · rw [equationSymmetryAction_central _ hAd ha1]; exact hA.2.2.1 y
    · rw [hAd, adjointAction_one_apply]
    · rcases hb with rfl | rfl
      · left; simp [centralElement]
      · right; simp [centralElement]
  · have hX : fieldSymmetryAction (-1, -1, 1) = fieldSymmetryAction (1, 1, centralInvolution) := by
      simp only [fieldSymmetryAction, QuaternionicRepresentation.positiveAction, star_neg, star_one, leftRightMulCLM_neg_one, eAd, bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_one, groupAction_centralInvolution, quaternionMul_neg_one,
        bifundamentalDoubletFirstRep_isQuaternionicUnitary.quaternionMul_one, mul_one, one_mul]
    rw [hX]
  · have hY : equationSymmetryAction (-1, -1, 1) = equationSymmetryAction (1, 1, centralInvolution) := by
      simp only [equationSymmetryAction, QuaternionicRepresentation.negativeAction, selfDualTensorMap_neg_one, eAd, bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_one, groupAction_centralInvolution, quaternionMul_neg_one, bifundamentalDoubletFirstRep_isQuaternionicUnitary.quaternionMul_one, mul_one, one_mul]
    rw [hY]

instance instFactActionKernelProperties [Fact FrameChangeActionProperties] [Fact BasePointOrbitFree] : Fact ActionKernelProperties := ⟨actionKernelProperties_of_frameChangeActionProperties⟩

end MonopoleEquations
