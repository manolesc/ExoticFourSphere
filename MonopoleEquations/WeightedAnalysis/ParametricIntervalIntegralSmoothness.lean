import Mathlib
open scoped ContDiff Topology Interval
open MeasureTheory Set Filter
noncomputable section
namespace MonopoleEquations
namespace OuterWeightedDecay

section
variable {H A : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]

def partialFDerivSnd (F : ℝ × H → A) (p : ℝ × H) : H →L[ℝ] A := fderiv ℝ F p ∘L ContinuousLinearMap.inr ℝ ℝ H

theorem hasFDerivAt_partialFDerivSnd {F : ℝ × H → A} {O : Set (ℝ × H)} (hO : IsOpen O)
    (hF : ContDiffOn ℝ ∞ F O) {t : ℝ} {x : H} (h : (t, x) ∈ O) :
    HasFDerivAt (fun y => F (t, y)) (partialFDerivSnd F (t, x)) x := by
  have hd : DifferentiableAt ℝ F (t, x) :=
    (hF.contDiffAt (hO.mem_nhds h)).differentiableAt (by simp)
  exact hd.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)

theorem contDiffOn_partialFDerivSnd {F : ℝ × H → A} {O : Set (ℝ × H)} (hO : IsOpen O)
    (hF : ContDiffOn ℝ ∞ F O) : ContDiffOn ℝ ∞ (partialFDerivSnd F) O :=
  (hF.fderiv_of_isOpen hO (m := ∞) (by simp)).clm_comp contDiffOn_const

theorem hasFDerivAt_intervalIntegral_unit {F : ℝ × H → A} {O : Set (ℝ × H)} {U : Set H} (hO : IsOpen O)
    (hF : ContDiffOn ℝ ∞ F O) (hUO : Icc (0:ℝ) 1 ×ˢ U ⊆ O) {x : H} (hx : x ∈ U) :
    HasFDerivAt (fun y => ∫ t in (0:ℝ)..1, F (t, y)) (∫ t in (0:ℝ)..1, partialFDerivSnd F (t, x)) x := by
  obtain ⟨u, v, -, hv, hu, hxv, huv⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton hO
    (by rintro ⟨t, y⟩ ⟨ht, hy⟩; rw [mem_singleton_iff] at hy; subst hy; exact hUO ⟨ht, hx⟩)
  obtain ⟨ε, hε, hεv⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hv.mem_nhds (hxv rfl))
  have hK : Icc (0:ℝ) 1 ×ˢ Metric.closedBall x ε ⊆ O := fun p hp => huv ⟨hu hp.1, hεv hp.2⟩
  have hKc : IsCompact (Icc (0:ℝ) 1 ×ˢ Metric.closedBall x ε) :=
    isCompact_Icc.prod (isCompact_closedBall x ε)
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn ((contDiffOn_partialFDerivSnd hO hF).continuousOn.mono hK)
  have hcont : ∀ y ∈ Metric.closedBall x ε, ContinuousOn (fun t : ℝ => F (t, y)) (Icc 0 1) :=
    fun y hy => hF.continuousOn.comp (Continuous.continuousOn (by fun_prop))
      (fun t ht => hK ⟨ht, hy⟩)
  have hcont' : ContinuousOn (fun t : ℝ => partialFDerivSnd F (t, x)) (Icc 0 1) :=
    (contDiffOn_partialFDerivSnd hO hF).continuousOn.comp (Continuous.continuousOn (by fun_prop))
      (fun t ht => hK ⟨ht, Metric.mem_closedBall_self hε.le⟩)
  have hI : Ι (0:ℝ) 1 ⊆ Icc 0 1 := by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y t => F (t, y)) (F' := fun y t => partialFDerivSnd F (t, y)) (bound := fun _ => C)
    (Metric.closedBall_mem_nhds x hε) ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards [Metric.closedBall_mem_nhds x hε] with y hy
    exact ((hcont y hy).mono hI).aestronglyMeasurable measurableSet_uIoc
  · exact (hcont x (Metric.mem_closedBall_self hε.le)).intervalIntegrable_of_Icc zero_le_one
  · exact (hcont'.mono hI).aestronglyMeasurable measurableSet_uIoc
  · exact Filter.Eventually.of_forall fun t ht y hy => hC _ ⟨hI ht, hy⟩
  · exact intervalIntegrable_const
  · exact Filter.Eventually.of_forall fun t ht y hy => hasFDerivAt_partialFDerivSnd hO hF (hK ⟨hI ht, hy⟩)

theorem contDiffOn_intervalIntegral_natCast (n : ℕ) : ∀ {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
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
    exact (ih hO hU (contDiffOn_partialFDerivSnd hO hF) hUO).congr fun x hx =>
      (hasFDerivAt_intervalIntegral_unit hO hF hUO hx).fderiv

theorem contDiffOn_intervalIntegral {F : ℝ × H → A} {O : Set (ℝ × H)} {U : Set H} (hO : IsOpen O)
    (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F O) (hUO : Icc (0:ℝ) 1 ×ˢ U ⊆ O) :
    ContDiffOn ℝ ∞ (fun y => ∫ t in (0:ℝ)..1, F (t, y)) U :=
  contDiffOn_infty.2 fun n => contDiffOn_intervalIntegral_natCast n hO hU hF hUO
end

theorem exists_contDiff_sub_eq_apply_sub {A X : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {T : A → X} (hT : ContDiff ℝ ∞ T) (b : A) :
    ∃ Φ : A → A →L[ℝ] X, ContDiff ℝ ∞ Φ ∧ ∀ a, T a - T b = Φ a (a - b) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ T) := hT.fderiv_right (m := ∞) (by simp)
  let γ : ℝ × A → A := fun p => b + p.1 • (p.2 - b)
  have hγ : ContDiff ℝ ∞ γ := contDiff_const.add (contDiff_fst.smul (contDiff_snd.sub contDiff_const))
  let F : ℝ × A → A →L[ℝ] X := fun p => fderiv ℝ T (γ p)
  have hF : ContDiff ℝ ∞ F := hd.comp hγ
  refine ⟨fun a => ∫ t in (0:ℝ)..1, F (t, a),
    contDiffOn_univ.1 (contDiffOn_intervalIntegral isOpen_univ isOpen_univ hF.contDiffOn (subset_univ _)), fun a => ?_⟩
  have hder : ∀ t : ℝ, HasDerivAt (fun t : ℝ => T (γ (t, a))) (F (t, a) (a - b)) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => γ (t, a)) ((1 : ℝ) • (a - b)) t :=
      ((hasDerivAt_id t).smul_const (a - b)).const_add b
    have h2 := (hT.differentiable (by simp) (γ (t, a))).hasFDerivAt.comp_hasDerivAt t h1
    simpa [F, Function.comp_def] using h2
  have hFc : Continuous fun t : ℝ => F (t, a) := hF.continuous.comp (continuous_id.prodMk continuous_const)
  have hI : IntervalIntegrable (fun t : ℝ => F (t, a) (a - b)) volume 0 1 :=
    (hFc.clm_apply continuous_const).intervalIntegrable 0 1
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t) hI
  rw [ContinuousLinearMap.intervalIntegral_apply (hFc.intervalIntegrable 0 1), this]
  simp [γ]

end OuterWeightedDecay
end MonopoleEquations
