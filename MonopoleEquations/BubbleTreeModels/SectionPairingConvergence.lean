import MonopoleEquations.BubbleTreeModels.RadialGaugeConvergence
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace RescaledLocalModelConvergence

variable {r s k : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ι : Type} {P : QuaternionicRepresentation r s V}

theorem norm_groupAction_of_mem_unitary (hP : P.IsQuaternionicUnitary) {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) (w : V) : ‖P.groupAction g w‖ = ‖w‖ := by
  have : ⟪P.groupAction g w, P.groupAction g w⟫ = ⟪w, w⟫ := by
    rw [hP.inner_groupAction_left, ← mul_apply_eq_comp, ← hP.groupAction_mul, hg.1, hP.groupAction_one]; rfl
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at this
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this

def sampleIntegrand (P : QuaternionicRepresentation r s V) (Λ : ChartPotentialData r s V k) (y : RealFourSpace) (g : GaugeGroup r s) (u : RealFourSpace → V) (v : V) (z : RealFourSpace) : ℝ :=
  1 * Λ.outerCutoff z * ⟪v, P.groupAction (star (Λ.radialGauge y g z)) (u z)⟫

theorem continuous_groupAction_uncurry (hP : P.IsQuaternionicUnitary) : Continuous fun w : GaugeAmbientAlgebra r s × V => P.groupAction w.1 w.2 :=
  (hP.contDiff_groupAction.continuous.comp continuous_fst).clm_apply continuous_snd

namespace AdmissibleDomain
variable {Λ : ChartPotentialData r s V k} {U : Set RealFourSpace} (h : AdmissibleDomain Λ U) [Fact SegmentTransportProperties] (hP : P.IsQuaternionicUnitary)
include h hP
theorem continuous_sampleIntegrand {y : RealFourSpace} (g : GaugeGroup r s) (hy : y ∈ U) {u : RealFourSpace → V} (hu : ContinuousOn u U) (v : V) :
    Continuous (sampleIntegrand P Λ y g u v) := by
  have hr := h.continuous_outerCutoff
  refine ContinuousOn.continuous_of_tsupport_subset (s := U) ?_ h.isOpen ?_
  · refine ContinuousOn.mul (by fun_prop) (ContinuousOn.inner (𝕜 := ℝ) continuousOn_const ?_)
    exact (continuous_groupAction_uncurry hP).comp_continuousOn ((h.continuousOn_radialGauge g hy).star.prodMk hu)
  · refine (closure_mono fun w hw => ?_).trans h.tsupport_outerCutoff_subset
    exact right_ne_zero_of_mul (left_ne_zero_of_mul hw)

theorem abs_sampleIntegrand_le {y : RealFourSpace} (g : GaugeGroup r s) (hy : y ∈ U) {u : RealFourSpace → V} {b : ℝ} (hu : ∀ x ∈ U, ‖u x‖ < b) (v : V)
    (z : RealFourSpace) : |sampleIntegrand P Λ y g u v z| ≤ |Λ.outerCutoff z| * (‖v‖ * |b|) := by
  by_cases h0 : Λ.outerCutoff z = 0
  · simp [sampleIntegrand, h0]
  have h1 := h.mem_of_outerCutoff_ne_zero h0
  rw [sampleIntegrand, one_mul, abs_mul]
  refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans ?_) (abs_nonneg _)
  rw [norm_groupAction_of_mem_unitary hP (Unitary.star_mem (h.radialGauge_mem_unitary g hy h1))]
  exact mul_le_mul_of_nonneg_left ((hu z h1).le.trans (le_abs_self b)) (norm_nonneg _)
end AdmissibleDomain

section
variable [Fact SegmentTransportProperties] [Fact SegmentParallelTransportProperties] [Fact TendstoIntegralOfContinuousConvergence] {l : Ultrafilter ι} {Λ : ι → ChartPotentialData r s V k}
  {Λ₀ : ChartPotentialData r s V k} {U F : Set RealFourSpace} {G : ι → RealFourSpace → GaugeAmbientAlgebra r s} {y : ι → RealFourSpace} {g : ι → GaugeGroup r s} {Y₀ : RealFourSpace} {g₀ : GaugeGroup r s}

theorem tendsto_sectionPairing (hP : P.IsQuaternionicUnitary) (h : LocalModelConvergence l Λ Λ₀ U U F (fun _ x => x) G)
    (b : BasePointConvergence l U U F (fun _ x => x) G y g y Y₀ g₀) {u : ι → RealFourSpace → V} {u₀ : RealFourSpace → V} {c : ℝ}
    (hu : ∀ᶠ n in (l : Filter ι), ContinuousOn (u n) U ∧ ∀ x ∈ U, ‖u n x‖ < c) (hu₀ : ContinuousOn u₀ U)
    (hc : TendstoSmoothLocally l (U \ F) (fun n x => P.groupAction (G n x) (u n x)) u₀) {φ : RealFourSpace → ℝ} (hφ : IsSmoothTestFunction φ) (v : V) :
    Tendsto (fun n => (Λ n).sectionPairing P (y n) (g n) id 1 (u n) φ v) l (𝓝 (Λ₀.sectionPairing P Y₀ g₀ id 1 u₀ φ v)) := by
  obtain ⟨p4, p5⟩ := (((Fact.out : SegmentParallelTransportProperties) r s).2.2.2.2 F h.finite_exceptional).1 Y₀ b.mem_diff_exceptional.2
  refine tendsto_integral_mul_of_continuousConvergence volume l (f := fun n => sampleIntegrand P (Λ n) (y n) (g n) (u n) v)
    (f₀ := sampleIntegrand P Λ₀ Y₀ g₀ u₀ v) (C := ‖v‖ * |c|) hφ.1.continuous hφ.2 p4
    (measure_mono_null (fun _ hx => hx.2) p5) (h.admissibleDomain_limit.continuous_sampleIntegrand hP g₀ b.mem_diff_exceptional.1 hu₀ v).continuousOn ?_ ?_
  · filter_upwards [h.eventually_admissibleDomain, b.eventually_eq_and_mem, hu] with n d e hn
    exact ⟨(d.continuous_sampleIntegrand hP _ e.2 hn.1 v).continuousOn, fun z _ => (d.abs_sampleIntegrand_le hP _ e.2 hn.2 v z).trans
      (mul_le_of_le_one_left (by positivity) (d.abs_outerCutoff_le_one _))⟩
  · intro w w₀ _ hw _ ht
    have hr := h.tendsto_outerCutoff w w₀ ht
    by_cases h0 : Λ₀.outerCutoff w₀ = 0
    · have : sampleIntegrand P Λ₀ Y₀ g₀ u₀ v w₀ = 0 := by simp [sampleIntegrand, h0]
      rw [this]
      have h2 := hr.abs.mul_const (‖v‖ * |c|)
      rw [h0, abs_zero, zero_mul] at h2
      refine squeeze_zero_norm' ?_ h2
      filter_upwards [h.eventually_admissibleDomain, b.eventually_eq_and_mem, hu] with n d e hn
      exact d.abs_sampleIntegrand_le hP _ e.2 hn.2 v _
    have s1 := segment_subset_diff_of_disjoint h.admissibleDomain_limit.convex b.mem_diff_exceptional.1 (h.admissibleDomain_limit.mem_of_outerCutoff_ne_zero h0) hw
    have m1 := s1 (right_mem_segment _ _ _)
    refine (hr.const_mul 1).mul (Tendsto.inner tendsto_const_nhds ?_)
    refine (((continuous_groupAction_uncurry hP).tendsto _).comp
      ((tendsto_radialGauge h b s1 ht).star.prodMk_nhds (tendsto_apply_of_tendstoSmoothLocally hc m1 ht))).congr' ?_
    filter_upwards [eventually_mem_unitary_of_tendsto h.unitNear_gauge m1 ht] with n e1
    simp only [Function.comp_apply]
    rw [← mul_apply_eq_comp, ← hP.groupAction_mul, star_mul, mul_assoc, e1.1, mul_one]

theorem tendsto_integral_star_radialGauge_mul_radialGauge {Λ' : ι → ChartPotentialData r s V k} {Λ₀' : ChartPotentialData r s V k} {U' F' : Set RealFourSpace} {G' : ι → RealFourSpace → GaugeAmbientAlgebra r s}
    {y' : ι → RealFourSpace} {g' : ι → GaugeGroup r s} {Y₀' : RealFourSpace} {g₀' : GaugeGroup r s}
    (h : LocalModelConvergence l Λ Λ₀ U U F (fun _ x => x) G) (b : BasePointConvergence l U U F (fun _ x => x) G y g y Y₀ g₀)
    (h' : LocalModelConvergence l Λ' Λ₀' U' U' F' (fun _ x => x) G') (b' : BasePointConvergence l U' U' F' (fun _ x => x) G' y' g' y' Y₀' g₀')
    {W W' : Set RealFourSpace} {ψ ψ' : RealFourSpace → RealFourSpace} (hW : IsOpen W) (hWU : W ⊆ U) (hψ : ContinuousOn ψ W)
    (hm : MapsTo ψ W U') (hψ' : DifferentiableOn ℝ ψ' W') (hi : ∀ x ∈ W, ψ x ∈ W' ∧ ψ' (ψ x) = x)
    {κ κ₀ : RealFourSpace → GaugeAmbientAlgebra r s} (hκ : ContinuousOn κ W) (hκu : ∀ x ∈ W, κ x ∈ unitary (GaugeAmbientAlgebra r s))
    (hκ₀ : ContinuousOn κ₀ W)
    (hc : TendstoSmoothLocally l (W ∩ (U \ F)) (fun n x => G n x * κ x * star (G' n (ψ x))) κ₀)
    {φ : RealFourSpace → ℝ} (hφ : IsSmoothTestFunction φ) (hs : tsupport φ ⊆ W) (ℓ : GaugeAmbientAlgebra r s →L[ℝ] ℝ) :
    Tendsto (fun n => ∫ u, φ u * ℓ (star ((Λ n).radialGauge (y n) (g n) u) * κ u * (Λ' n).radialGauge (y' n) (g' n) (ψ u))) l
      (𝓝 (∫ u, φ u * ℓ (star (Λ₀.radialGauge Y₀ g₀ u) * κ₀ u * Λ₀'.radialGauge Y₀' g₀' (ψ u)))) := by
  obtain ⟨p4, p5⟩ := (((Fact.out : SegmentParallelTransportProperties) r s).2.2.2.2 F h.finite_exceptional).1 Y₀ b.mem_diff_exceptional.2
  obtain ⟨q4, q5⟩ := (((Fact.out : SegmentParallelTransportProperties) r s).2.2.2.2 F' h'.finite_exceptional).1 Y₀' b'.mem_diff_exceptional.2
  refine tendsto_integral_mul_of_continuousConvergence volume l (C := ‖ℓ‖) hφ.1.continuous hφ.2 (p4.inter (hψ.isOpen_inter_preimage hW q4)) ?_ ?_ ?_ ?_
  · refine measure_mono_null (fun x hx => ?_) (measure_union_null p5 (measure_inter_preimage_eq_zero_of_leftInverse volume hψ' hi q5))
    have := hs hx.1
    have h2 := hx.2
    simp only [mem_compl_iff, mem_inter_iff, mem_union, mem_preimage] at h2 ⊢
    tauto
  · exact (ℓ.continuous.comp_continuousOn ((((h.admissibleDomain_limit.continuousOn_radialGauge g₀ b.mem_diff_exceptional.1).mono hWU).star.mul hκ₀).mul
      ((h'.admissibleDomain_limit.continuousOn_radialGauge g₀' b'.mem_diff_exceptional.1).comp hψ hm))).mono hs
  · filter_upwards [h.eventually_admissibleDomain, b.eventually_eq_and_mem, h'.eventually_admissibleDomain, b'.eventually_eq_and_mem] with n d e d' e'
    refine ⟨(ℓ.continuous.comp_continuousOn ((((d.continuousOn_radialGauge _ e.2).mono hWU).star.mul hκ).mul
      ((d'.continuousOn_radialGauge _ e'.2).comp hψ hm))).mono hs, fun z hz => (ℓ.le_opNorm _).trans ?_⟩
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_le_one_of_mem_unitary (mul_mem (mul_mem
      (Unitary.star_mem (d.radialGauge_mem_unitary _ e.2 (hWU (hs hz)))) (hκu _ (hs hz))) (d'.radialGauge_mem_unitary _ e'.2 (hm (hs hz)))))
  · intro w w₀ hw₀ hw _ ht
    have m0 := hs hw₀
    have ht' := (hψ.continuousAt (hW.mem_nhds m0)).tendsto.comp ht
    have s1 := segment_subset_diff_of_disjoint h.admissibleDomain_limit.convex b.mem_diff_exceptional.1 (hWU m0) hw.1
    have s2 := segment_subset_diff_of_disjoint h'.admissibleDomain_limit.convex b'.mem_diff_exceptional.1 (hm m0) hw.2.2
    have m1 := s1 (right_mem_segment _ _ _)
    have m2 := s2 (right_mem_segment _ _ _)
    refine (ℓ.continuous.tendsto _).comp ?_
    refine (((tendsto_radialGauge h b s1 ht).star.mul (tendsto_apply_of_tendstoSmoothLocally hc ⟨m0, m1⟩ ht)).mul (tendsto_radialGauge h' b' s2 ht')).congr' ?_
    filter_upwards [eventually_mem_unitary_of_tendsto h.unitNear_gauge m1 ht, eventually_mem_unitary_of_tendsto h'.unitNear_gauge m2 ht'] with n e1 e2
    simp only [star_mul, mul_assoc, Function.comp_apply] at e2 ⊢
    rw [← mul_assoc (star (G n (w n))), e1.1, one_mul, ← mul_assoc (star (G' n _)), e2.1, one_mul]
end

end RescaledLocalModelConvergence
end MonopoleEquations
