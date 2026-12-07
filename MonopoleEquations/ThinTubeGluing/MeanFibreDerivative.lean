import Mathlib
import MonopoleEquations.ThinTubeGluing.AnalyticEstimateStatements
open scoped ContDiff Topology Interval
open MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace NonlinearCompositionEstimate

section
variable {H A : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]

def fderivSnd (F : ℝ × H → A) (p : ℝ × H) : H →L[ℝ] A := fderiv ℝ F p ∘L ContinuousLinearMap.inr ℝ ℝ H

theorem hasFDerivAt_fderivSnd {F : ℝ × H → A} {O : Set (ℝ × H)} (hO : IsOpen O)
    (hF : ContDiffOn ℝ ∞ F O) {t : ℝ} {x : H} (h : (t, x) ∈ O) :
    HasFDerivAt (fun y => F (t, y)) (fderivSnd F (t, x)) x := by
  have hd : DifferentiableAt ℝ F (t, x) :=
    (hF.contDiffAt (hO.mem_nhds h)).differentiableAt (by simp)
  exact hd.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)

theorem contDiffOn_fderivSnd {F : ℝ × H → A} {O : Set (ℝ × H)} (hO : IsOpen O)
    (hF : ContDiffOn ℝ ∞ F O) : ContDiffOn ℝ ∞ (fderivSnd F) O :=
  (hF.fderiv_of_isOpen hO (m := ∞) (by simp)).clm_comp contDiffOn_const

theorem hasFDerivAt_intervalIntegral_param {F : ℝ × H → A} {O : Set (ℝ × H)} {U : Set H} (hO : IsOpen O)
    (hF : ContDiffOn ℝ ∞ F O) (hUO : Icc (0:ℝ) 1 ×ˢ U ⊆ O) {x : H} (hx : x ∈ U) :
    HasFDerivAt (fun y => ∫ t in (0:ℝ)..1, F (t, y)) (∫ t in (0:ℝ)..1, fderivSnd F (t, x)) x := by
  obtain ⟨u, v, -, hv, hu, hxv, huv⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton hO
    (by rintro ⟨t, y⟩ ⟨ht, hy⟩; rw [mem_singleton_iff] at hy; subst hy; exact hUO ⟨ht, hx⟩)
  obtain ⟨ε, hε, hεv⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hv.mem_nhds (hxv rfl))
  have hK : Icc (0:ℝ) 1 ×ˢ Metric.closedBall x ε ⊆ O := fun p hp => huv ⟨hu hp.1, hεv hp.2⟩
  have hKc : IsCompact (Icc (0:ℝ) 1 ×ˢ Metric.closedBall x ε) :=
    isCompact_Icc.prod (isCompact_closedBall x ε)
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn ((contDiffOn_fderivSnd hO hF).continuousOn.mono hK)
  have hcont : ∀ y ∈ Metric.closedBall x ε, ContinuousOn (fun t : ℝ => F (t, y)) (Icc 0 1) :=
    fun y hy => hF.continuousOn.comp (Continuous.continuousOn (by fun_prop))
      (fun t ht => hK ⟨ht, hy⟩)
  have hcont' : ContinuousOn (fun t : ℝ => fderivSnd F (t, x)) (Icc 0 1) :=
    (contDiffOn_fderivSnd hO hF).continuousOn.comp (Continuous.continuousOn (by fun_prop))
      (fun t ht => hK ⟨ht, Metric.mem_closedBall_self hε.le⟩)
  have hI : Ι (0:ℝ) 1 ⊆ Icc 0 1 := by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y t => F (t, y)) (F' := fun y t => fderivSnd F (t, y)) (bound := fun _ => C)
    (Metric.closedBall_mem_nhds x hε) ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards [Metric.closedBall_mem_nhds x hε] with y hy
    exact ((hcont y hy).mono hI).aestronglyMeasurable measurableSet_uIoc
  · exact (hcont x (Metric.mem_closedBall_self hε.le)).intervalIntegrable_of_Icc zero_le_one
  · exact (hcont'.mono hI).aestronglyMeasurable measurableSet_uIoc
  · exact Filter.Eventually.of_forall fun t ht y hy => hC _ ⟨hI ht, hy⟩
  · exact intervalIntegrable_const
  · exact Filter.Eventually.of_forall fun t ht y hy => hasFDerivAt_fderivSnd hO hF (hK ⟨hI ht, hy⟩)

theorem contDiffOn_intervalIntegral_param_nat (n : ℕ) : ∀ {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [CompleteSpace A] {F : ℝ × H → A} {O : Set (ℝ × H)} {U : Set H}, IsOpen O → IsOpen U →
    ContDiffOn ℝ ∞ F O → Icc (0:ℝ) 1 ×ˢ U ⊆ O →
    ContDiffOn ℝ n (fun y => ∫ t in (0:ℝ)..1, F (t, y)) U := by
  induction n with
  | zero =>
    intro A _ _ _ F O U hO hU hF hUO
    exact contDiffOn_zero.2 fun x hx =>
      (hasFDerivAt_intervalIntegral_param hO hF hUO hx).continuousAt.continuousWithinAt
  | succ n ih =>
    intro A _ _ _ F O U hO hU hF hUO
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨fun x hx => (hasFDerivAt_intervalIntegral_param hO hF hUO hx).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    exact (ih hO hU (contDiffOn_fderivSnd hO hF) hUO).congr fun x hx =>
      (hasFDerivAt_intervalIntegral_param hO hF hUO hx).fderiv

theorem contDiffOn_intervalIntegral_param {F : ℝ × H → A} {O : Set (ℝ × H)} {U : Set H} (hO : IsOpen O)
    (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F O) (hUO : Icc (0:ℝ) 1 ×ˢ U ⊆ O) :
    ContDiffOn ℝ ∞ (fun y => ∫ t in (0:ℝ)..1, F (t, y)) U :=
  contDiffOn_infty.2 fun n => contDiffOn_intervalIntegral_param_nat n hO hU hF hUO
end

section
variable {W V : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

def fderivFibre (N : RealFourSpace × W → V) (p : RealFourSpace × W) : W →L[ℝ] V := fderiv ℝ N p ∘L ContinuousLinearMap.inr ℝ RealFourSpace W

def meanFibreDeriv (N : RealFourSpace × W → V) (p : RealFourSpace × W) : W →L[ℝ] V := ∫ t in (0:ℝ)..1, fderivFibre N (p.1, t • p.2)

theorem contDiffOn_fderivFibre {U : Set RealFourSpace} (hU : IsOpen U) {N : RealFourSpace × W → V}
    (hN : ContDiffOn ℝ ∞ N (U ×ˢ univ)) : ContDiffOn ℝ ∞ (fderivFibre N) (U ×ˢ univ) :=
  (hN.fderiv_of_isOpen (hU.prod isOpen_univ) (m := ∞) (by simp)).clm_comp contDiffOn_const

theorem contDiffOn_meanFibreDeriv_and_expansion {U : Set RealFourSpace} (hU : IsOpen U) {N : RealFourSpace × W → V} (hN : ContDiffOn ℝ ∞ N (U ×ˢ univ)) :
    ContDiffOn ℝ ∞ (meanFibreDeriv N) (U ×ˢ univ) ∧ (∀ x ∈ U, ∀ w, N (x, w) = N (x, 0) + meanFibreDeriv N (x, w) w) ∧
    ∀ x ∈ U, meanFibreDeriv N (x, 0) = fderiv ℝ (fun w => N (x, w)) 0 := by
  have hO : IsOpen (U ×ˢ (univ : Set W)) := hU.prod isOpen_univ
  have hpw := contDiffOn_fderivFibre hU hN
  have hdiff : ∀ p ∈ U ×ˢ (univ : Set W), DifferentiableAt ℝ N p := fun p hp =>
    (hN.contDiffAt (hO.mem_nhds hp)).differentiableAt (by simp)
  refine ⟨?_, ?_, ?_⟩
  · have hF : ContDiffOn ℝ ∞ (fun q : ℝ × (RealFourSpace × W) => fderivFibre N (q.2.1, q.1 • q.2.2))
        (univ ×ˢ (U ×ˢ univ)) := by
      refine hpw.comp (ContDiff.contDiffOn (by fun_prop)) ?_
      rintro ⟨t, x, w⟩ ⟨-, hx, -⟩
      exact ⟨hx, mem_univ _⟩
    exact contDiffOn_intervalIntegral_param (isOpen_univ.prod hO) hO hF (fun q hq => ⟨mem_univ _, hq.2⟩)
  · intro x hx w
    have hmem : ∀ t : ℝ, (x, t • w) ∈ U ×ˢ (univ : Set W) := fun t => ⟨hx, mem_univ _⟩
    have hcont : Continuous fun t : ℝ => fderivFibre N (x, t • w) :=
      hpw.continuousOn.comp_continuous (by fun_prop) hmem
    have hderiv : ∀ t : ℝ, HasDerivAt (fun t : ℝ => N (x, t • w)) (fderivFibre N (x, t • w) w) t := by
      intro t
      have h1 : HasDerivAt (fun t : ℝ => (x, t • w)) ((0 : RealFourSpace), (1 : ℝ) • w) t :=
        (hasDerivAt_const t x).prodMk ((hasDerivAt_id t).smul_const w)
      have h2 := (hdiff _ (hmem t)).hasFDerivAt.comp_hasDerivAt t h1
      simpa [fderivFibre, Function.comp_def] using h2
    have hI : IntervalIntegrable (fun t : ℝ => fderivFibre N (x, t • w)) volume 0 1 :=
      hcont.intervalIntegrable 0 1
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
      ((hcont.clm_apply continuous_const).intervalIntegrable 0 1)
    have happ : meanFibreDeriv N (x, w) w = ∫ t in (0:ℝ)..1, fderivFibre N (x, t • w) w :=
      ContinuousLinearMap.intervalIntegral_apply hI w
    rw [happ, hFTC]
    simp
  · intro x hx
    have h0 : meanFibreDeriv N (x, 0) = fderivFibre N (x, 0) := by simp [meanFibreDeriv]
    rw [h0]
    exact ((hdiff _ ⟨hx, mem_univ _⟩).hasFDerivAt.comp (0 : W)
      (hasFDerivAt_prodMk_right x (0 : W))).fderiv.symm

end
end NonlinearCompositionEstimate
end MonopoleEquations
