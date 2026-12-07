import MonopoleEquations.RadialAndCylinderGauges.ExteriorIteratedDerivativeNorms
open scoped ContDiff Topology
open MeasureTheory Filter Metric Set
noncomputable section
namespace MonopoleEquations
namespace ExteriorWeightedDerivBounds
open PlanarFieldEquations

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

abbrev halfNormExterior : Set ℂ := {z : ℂ | (1 : ℝ) / 2 ≤ ‖z‖}

lemma continuous_coshWeight : Continuous coshWeight := by unfold coshWeight; fun_prop

lemma one_le_coshWeight (z : ℂ) : 1 ≤ coshWeight z := by
  unfold coshWeight; exact one_le_mul_of_one_le_of_one_le (Real.one_le_cosh _) (Real.one_le_cosh _)

lemma sq_div_eight_le_cosh (x : ℝ) : x ^ 2 / 8 ≤ Real.cosh x := by
  have h1 : Real.exp |x| / 2 ≤ Real.cosh x := by
    rw [← Real.cosh_abs, Real.cosh_eq]; have := Real.exp_pos (-|x|); linarith
  have h2 := Real.quadratic_le_exp_of_nonneg (abs_nonneg x)
  have h3 : |x| ^ 2 = x ^ 2 := sq_abs x
  nlinarith [abs_nonneg x]

lemma norm_sq_div_sixteen_le_coshWeight (z : ℂ) : ‖z‖ ^ 2 / 16 ≤ coshWeight z := by
  have hz : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have a := sq_div_eight_le_cosh z.re
  have b := sq_div_eight_le_cosh z.im
  have a1 := Real.one_le_cosh z.re
  have b1 := Real.one_le_cosh z.im
  have c1 : Real.cosh z.re ≤ Real.cosh z.re * Real.cosh z.im := le_mul_of_one_le_right (by linarith) b1
  have c2 : Real.cosh z.im ≤ Real.cosh z.re * Real.cosh z.im := le_mul_of_one_le_left (by linarith) a1
  unfold coshWeight
  linarith

lemma measurableSet_le_norm (R : ℝ) : MeasurableSet {z : ℂ | R ≤ ‖z‖} := measurableSet_le measurable_const measurable_norm

lemma isCompact_annulus (a b : ℝ) : IsCompact {z : ℂ | a ≤ ‖z‖ ∧ ‖z‖ ≤ b} := by
  apply Metric.isCompact_of_isClosed_isBounded
  · exact (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
  · exact (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := b)).subset fun z hz => by simpa using hz.2

lemma exists_bound_annulus_of_continuousOn {u : ℂ → ℝ} (hu : ContinuousOn u puncturedPlane) (a b : ℝ) (ha : 0 < a) :
    ∃ C, ∀ z : ℂ, a ≤ ‖z‖ → ‖z‖ ≤ b → u z ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_annulus a b).exists_bound_of_continuousOn (hu.mono fun z hz => mem_puncturedPlane_of_le_norm ha hz.1)
  exact ⟨C, fun z h1 h2 => (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hC z ⟨h1, h2⟩)⟩

lemma weightedL2BoundAwayFromOrigin_zero_iff {f : ℂ → A} {j : ℕ} {C : ℝ} : WeightedL2BoundAwayFromOrigin 0 j C f ↔
    IntegrableOn (fun z => coshWeight z * iteratedFDerivNorm j f z ^ 2) halfNormExterior ∧ ∫ z in halfNormExterior, coshWeight z * iteratedFDerivNorm j f z ^ 2 ≤ C := by
  simp only [WeightedL2BoundAwayFromOrigin, zero_mul, Real.exp_zero, mul_one]

lemma exists_weightedL2BoundAwayFromOrigin_zero_of_integrableOn {f : ℂ → A} {j : ℕ} (h : IntegrableOn (fun z => coshWeight z * iteratedFDerivNorm j f z ^ 2) halfNormExterior) :
    ∃ C, WeightedL2BoundAwayFromOrigin 0 j C f := ⟨_, weightedL2BoundAwayFromOrigin_zero_iff.2 ⟨h, le_rfl⟩⟩

lemma allDerivsWeightedL2AwayFromOrigin_iff {f : ℂ → A} : AllDerivsWeightedL2AwayFromOrigin f ↔ ∀ j, IntegrableOn (fun z => coshWeight z * iteratedFDerivNorm j f z ^ 2) halfNormExterior := by
  constructor
  · intro h j; obtain ⟨C, hC⟩ := h j; exact (weightedL2BoundAwayFromOrigin_zero_iff.1 hC).1
  · intro h j; exact exists_weightedL2BoundAwayFromOrigin_zero_of_integrableOn (h j)

lemma integrableOn_halfNormExterior_of_le_of_integrableOn_tail {u v : ℂ → ℝ} (hu : ContinuousOn u puncturedPlane) {M : ℝ} (hM : 0 < M)
    (hv : IntegrableOn v {z | M ≤ ‖z‖}) (h : ∀ z : ℂ, M ≤ ‖z‖ → ‖u z‖ ≤ v z) : IntegrableOn u halfNormExterior := by
  have hT : IntegrableOn u {z : ℂ | M ≤ ‖z‖} := by
    refine hv.mono' ((hu.mono fun z hz => mem_puncturedPlane_of_le_norm hM hz).aestronglyMeasurable (measurableSet_le_norm M)) ?_
    exact (ae_restrict_iff' (measurableSet_le_norm M)).2 (Eventually.of_forall h)
  have hK : IntegrableOn u {z : ℂ | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ M} :=
    ContinuousOn.integrableOn_compact (isCompact_annulus _ _)
      (hu.mono fun z hz => mem_puncturedPlane_of_le_norm (by norm_num : (0 : ℝ) < 1 / 2) hz.1)
  refine (hK.union hT).mono_set fun z hz => ?_
  by_cases h : ‖z‖ ≤ M
  · exact Or.inl ⟨hz, h⟩
  · exact Or.inr (le_of_not_ge h)

lemma integrableOn_halfNormExterior_of_le {u v : ℂ → ℝ} (hu : ContinuousOn u puncturedPlane) (hv : IntegrableOn v halfNormExterior)
    (h : ∀ z : ℂ, 1 / 2 ≤ ‖z‖ → ‖u z‖ ≤ v z) : IntegrableOn u halfNormExterior :=
  integrableOn_halfNormExterior_of_le_of_integrableOn_tail hu (by norm_num) hv h

lemma continuousOn_coshWeight_mul_iteratedFDerivNorm_sq {f : ℂ → A} (hf : ContDiffOn ℝ ∞ f puncturedPlane) (j : ℕ) :
    ContinuousOn (fun z => coshWeight z * iteratedFDerivNorm j f z ^ 2) puncturedPlane :=
  continuous_coshWeight.continuousOn.mul ((continuousOn_iteratedFDerivNorm isOpen_puncturedPlane hf j).pow 2)

lemma tendsto_setIntegral_norm_ge_zero {H : ℂ → ℝ} (hi : Integrable H) :
    Tendsto (fun R : ℝ => ∫ z in {z : ℂ | R ≤ ‖z‖}, H z) atTop (𝓝 0) := by
  have e : ∀ R : ℝ, ∫ z in {z : ℂ | R ≤ ‖z‖}, H z = ∫ z, Set.indicator {z : ℂ | R ≤ ‖z‖} H z :=
    fun R => (integral_indicator (measurableSet_le_norm R)).symm
  refine (tendsto_congr e).2 ?_
  have := tendsto_integral_filter_of_dominated_convergence (μ := volume) (l := atTop)
    (F := fun (R : ℝ) z => Set.indicator {z : ℂ | R ≤ ‖z‖} H z) (f := fun _ => (0 : ℝ)) (fun z => ‖H z‖)
    (Eventually.of_forall fun R => hi.aestronglyMeasurable.indicator (measurableSet_le_norm R))
    (Eventually.of_forall fun R => Eventually.of_forall fun z => norm_indicator_le_norm_self _ _)
    hi.norm
    (Eventually.of_forall fun z => by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop ‖z‖] with R hR
      rw [Set.indicator_of_notMem (by simp; linarith)])
  simpa using this

end ExteriorWeightedDerivBounds
end MonopoleEquations
