import MonopoleEquations.BubblingCompactness.LocalLimitDerivativeBounds
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace LocalConfigurationLimit

section
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem exists_ball_inter_finite_subset_singleton {Z : Set RealFourSpace} (hZ : Z.Finite) {x : RealFourSpace} {ε : ℝ} (hε : 0 < ε) :
    ∃ ε' > 0, ε' ≤ ε ∧ ∀ y ∈ ball x ε', y ∈ Z → y = x := by
  have hc : IsClosed (Z \ {x}) := (hZ.subset diff_subset).isClosed
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 hc.isOpen_compl x (by simp)
  refine ⟨min ε δ, lt_min hε hδ, min_le_left _ _, fun y hy hyZ => ?_⟩
  by_contra hne
  exact hsub (ball_subset_ball (min_le_right _ _) hy) ⟨hyZ, hne⟩

theorem exists_contDiffOn_extension_of_finite_removable {U Z : Set RealFourSpace} (hU : IsOpen U) (hZ : Z.Finite) {f : RealFourSpace → W}
    (hf : ContDiffOn ℝ ∞ f (U \ Z))
    (hloc : ∀ z ∈ Z, ∃ ε > 0, ball z ε ⊆ U ∧ ∃ h : RealFourSpace → W, ContDiffOn ℝ ∞ h (ball z ε) ∧
      EqOn h f (ball z ε \ {z})) :
    ∃ F : RealFourSpace → W, ContDiffOn ℝ ∞ F U ∧ EqOn F f (U \ Z) := by
  classical
  choose ε hε hεU h hh hhf using hloc
  let F : RealFourSpace → W := fun x => if hx : x ∈ Z then h x hx x else f x
  have hFf : EqOn F f (U \ Z) := fun x hx => by simp only [F, dif_neg hx.2]
  refine ⟨F, ?_, hFf⟩
  refine contDiffOn_of_locally_contDiffOn fun x hx => ?_
  by_cases hxZ : x ∈ Z
  · obtain ⟨ε', hε', hle, hsep⟩ := exists_ball_inter_finite_subset_singleton hZ (hε x hxZ)
    refine ⟨ball x ε', isOpen_ball, mem_ball_self hε', ?_⟩
    have hb : ball x ε' ⊆ ball x (ε x hxZ) := ball_subset_ball hle
    refine ((hh x hxZ).mono (inter_subset_right.trans hb)).congr fun y hy => ?_
    by_cases hyx : y = x
    · subst hyx; simp only [F, dif_pos hxZ]
    · have hyZ : y ∉ Z := fun h' => hyx (hsep y hy.2 h')
      simp only [F, dif_neg hyZ]
      exact (hhf x hxZ ⟨hb hy.2, hyx⟩).symm
  · refine ⟨U \ Z, hU.sdiff hZ.isClosed, ⟨hx, hxZ⟩, ?_⟩
    exact (hf.mono inter_subset_right).congr fun y hy => hFf hy.2

end

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}
  {ι : Type} {l : Ultrafilter ι}

theorem limit_eq_transitionAction_of_tendsto (hP : P.IsQuaternionicUnitary) {Gp : GaugeAmbientAlgebra r s → DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V} (hGs : Continuous Gp)
    (hGp : ∀ g u, Gp g u = P.positiveGaugeAction g u) (p q : ℍ) {h' : GaugeAmbientAlgebra r s} (Ga Gb hn : ι → GaugeAmbientAlgebra r s)
    (ua ub : ι → DeformationDomainFiber r s V) {va vb : DeformationDomainFiber r s V}
    (hA : Tendsto (fun i => P.positiveGaugeAction (Ga i) (ua i)) (l : Filter ι) (𝓝 va))
    (hB : Tendsto (fun i => P.positiveGaugeAction (Gb i) (ub i)) (l : Filter ι) (𝓝 vb))
    (hH : Tendsto (fun i => Ga i * hn i * star (Gb i)) (l : Filter ι) (𝓝 h'))
    (hev : ∀ᶠ i in (l : Filter ι), Gb i ∈ unitary (GaugeAmbientAlgebra r s) ∧ ua i = deformationDomainTransition P (p, q, hn i) (ub i)) :
    va = deformationDomainTransition P (p, q, h') vb := by
  have hc : Continuous fun w : GaugeAmbientAlgebra r s × DeformationDomainFiber r s V => deformationDomainTransition P (p, q, 1) (Gp w.1 w.2) :=
    (deformationDomainTransition P (p, q, 1)).continuous.comp ((hGs.comp continuous_fst).clm_apply continuous_snd)
  have hlim := (hc.tendsto (h', vb)).comp (hH.prodMk_nhds hB)
  have heq : (fun i => P.positiveGaugeAction (Ga i) (ua i)) =ᶠ[(l : Filter ι)]
      (fun w : GaugeAmbientAlgebra r s × DeformationDomainFiber r s V => deformationDomainTransition P (p, q, 1) (Gp w.1 w.2)) ∘
        (fun i => (Ga i * hn i * star (Gb i), P.positiveGaugeAction (Gb i) (ub i))) := by
    filter_upwards [hev] with i ⟨hu, hua⟩
    simp only [Function.comp_apply, hGp, hua, positiveGaugeAction_deformationDomainTransition hP]
    rw [← positiveGaugeAction_mul hP, ← deformationDomainTransition_eq_comp_positiveGaugeAction hP, mul_assoc (Ga i * hn i), Unitary.star_mul_self_of_mem hu,
      mul_one]
  have := tendsto_nhds_unique hA (hlim.congr' heq.symm)
  rw [this, hGp, ← deformationDomainTransition_eq_comp_positiveGaugeAction hP]

end

end LocalConfigurationLimit
end MonopoleEquations
