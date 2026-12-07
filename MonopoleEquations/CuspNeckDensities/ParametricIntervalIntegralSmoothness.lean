import Mathlib
import MonopoleEquations.CuspNeckDensities.ParametrizedBaseCharts
open scoped ContDiff Topology Interval
open MeasureTheory Set Filter
noncomputable section
namespace MonopoleEquations
namespace CompactRegionDiscCharts

section
variable {H A : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]

def partialFderivSnd (F : ℝ × H → A) (p : ℝ × H) : H →L[ℝ] A := fderiv ℝ F p ∘L ContinuousLinearMap.inr ℝ ℝ H

theorem hasFDerivAt_section_partialFderivSnd {F : ℝ × H → A} {O : Set (ℝ × H)} (hO : IsOpen O)
    (hF : ContDiffOn ℝ ∞ F O) {t : ℝ} {x : H} (h : (t, x) ∈ O) :
    HasFDerivAt (fun y => F (t, y)) (partialFderivSnd F (t, x)) x := by
  have hd : DifferentiableAt ℝ F (t, x) :=
    (hF.contDiffAt (hO.mem_nhds h)).differentiableAt (by simp)
  exact hd.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)

theorem contDiffOn_partialFderivSnd {F : ℝ × H → A} {O : Set (ℝ × H)} (hO : IsOpen O)
    (hF : ContDiffOn ℝ ∞ F O) : ContDiffOn ℝ ∞ (partialFderivSnd F) O :=
  (hF.fderiv_of_isOpen hO (m := ∞) (by simp)).clm_comp contDiffOn_const

theorem hasFDerivAt_intervalIntegral_unit {F : ℝ × H → A} {O : Set (ℝ × H)} {U : Set H} (hO : IsOpen O)
    (hF : ContDiffOn ℝ ∞ F O) (hUO : Icc (0:ℝ) 1 ×ˢ U ⊆ O) {x : H} (hx : x ∈ U) :
    HasFDerivAt (fun y => ∫ t in (0:ℝ)..1, F (t, y)) (∫ t in (0:ℝ)..1, partialFderivSnd F (t, x)) x := by
  obtain ⟨u, v, -, hv, hu, hxv, huv⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton hO
    (by rintro ⟨t, y⟩ ⟨ht, hy⟩; rw [mem_singleton_iff] at hy; subst hy; exact hUO ⟨ht, hx⟩)
  obtain ⟨ε, hε, hεv⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hv.mem_nhds (hxv rfl))
  have hK : Icc (0:ℝ) 1 ×ˢ Metric.closedBall x ε ⊆ O := fun p hp => huv ⟨hu hp.1, hεv hp.2⟩
  have hKc : IsCompact (Icc (0:ℝ) 1 ×ˢ Metric.closedBall x ε) :=
    isCompact_Icc.prod (isCompact_closedBall x ε)
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn ((contDiffOn_partialFderivSnd hO hF).continuousOn.mono hK)
  have hcont : ∀ y ∈ Metric.closedBall x ε, ContinuousOn (fun t : ℝ => F (t, y)) (Icc 0 1) :=
    fun y hy => hF.continuousOn.comp (Continuous.continuousOn (by fun_prop))
      (fun t ht => hK ⟨ht, hy⟩)
  have hcont' : ContinuousOn (fun t : ℝ => partialFderivSnd F (t, x)) (Icc 0 1) :=
    (contDiffOn_partialFderivSnd hO hF).continuousOn.comp (Continuous.continuousOn (by fun_prop))
      (fun t ht => hK ⟨ht, Metric.mem_closedBall_self hε.le⟩)
  have hI : Ι (0:ℝ) 1 ⊆ Icc 0 1 := by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y t => F (t, y)) (F' := fun y t => partialFderivSnd F (t, y)) (bound := fun _ => C)
    (Metric.closedBall_mem_nhds x hε) ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards [Metric.closedBall_mem_nhds x hε] with y hy
    exact ((hcont y hy).mono hI).aestronglyMeasurable measurableSet_uIoc
  · exact (hcont x (Metric.mem_closedBall_self hε.le)).intervalIntegrable_of_Icc zero_le_one
  · exact (hcont'.mono hI).aestronglyMeasurable measurableSet_uIoc
  · exact Filter.Eventually.of_forall fun t ht y hy => hC _ ⟨hI ht, hy⟩
  · exact intervalIntegrable_const
  · exact Filter.Eventually.of_forall fun t ht y hy => hasFDerivAt_section_partialFderivSnd hO hF (hK ⟨hI ht, hy⟩)

theorem contDiffOn_nat_intervalIntegral (n : ℕ) : ∀ {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [CompleteSpace A] {F : ℝ × H → A} {O : Set (ℝ × H)} {U : Set H}, IsOpen O → IsOpen U →
    ContDiffOn ℝ ∞ F O → Icc (0:ℝ) 1 ×ˢ U ⊆ O →
    ContDiffOn ℝ n (fun y => ∫ t in (0:ℝ)..1, F (t, y)) U := by
  induction n with
  | zero =>
    intro A _ _ _ F O U hO hU hF hUO
    exact contDiffOn_zero.2 fun x hx =>
      (hasFDerivAt_intervalIntegral_unit hO hF hUO hx).continuousAt.continuousWithinAt
  | succ n ih =>
    intro A _ _ _ F O U hO hU hF hUO
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨fun x hx => (hasFDerivAt_intervalIntegral_unit hO hF hUO hx).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    exact (ih hO hU (contDiffOn_partialFderivSnd hO hF) hUO).congr fun x hx =>
      (hasFDerivAt_intervalIntegral_unit hO hF hUO hx).fderiv

theorem contDiffOn_intervalIntegral {F : ℝ × H → A} {O : Set (ℝ × H)} {U : Set H} (hO : IsOpen O)
    (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F O) (hUO : Icc (0:ℝ) 1 ×ˢ U ⊆ O) :
    ContDiffOn ℝ ∞ (fun y => ∫ t in (0:ℝ)..1, F (t, y)) U :=
  contDiffOn_infty.2 fun n => contDiffOn_nat_intervalIntegral n hO hU hF hUO
end

end CompactRegionDiscCharts
end MonopoleEquations
