import MonopoleEquations.BubbleTreeModels.RescaledSumDistBound
open scoped ContDiff Topology RealInnerProductSpace NNReal
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.WeightDistControl

variable {A Θ : Type} [PseudoMetricSpace A] {U : Set A} {G : A → Θ → Prop}

theorem norm_iteratedFDeriv_zero_sub {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W]
    [NormedSpace ℝ W] (f g : E → W) (u : E) :
    ‖iteratedFDeriv ℝ 0 f u - iteratedFDeriv ℝ 0 g u‖ = ‖f u - g u‖ := by
  rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp]
  simp only [Function.comp_apply, ← map_sub, LinearIsometryEquiv.norm_map]

theorem norm_iteratedFDeriv_one_sub {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W]
    [NormedSpace ℝ W] (f g : E → W) (u : E) :
    ‖iteratedFDeriv ℝ 1 f u - iteratedFDeriv ℝ 1 g u‖ = ‖fderiv ℝ f u - fderiv ℝ g u‖ := by
  have e : ∀ h : E → W, iteratedFDeriv ℝ 1 h u = (continuousMultilinearCurryFin1 ℝ E W).symm (fderiv ℝ h u) :=
    fun h => by ext m; simp
  rw [e, e, ← map_sub, LinearIsometryEquiv.norm_map]

theorem boundedWithLinearDistBoundWhere_and_fderiv_of_isCompact {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {D : Set A} {O : Set RealFourSpace}
    {f : A → RealFourSpace → W} (h : IteratedFDerivTwoDistBoundedOnCompacts D O f) (hO : IsOpen O) {Q : Set RealFourSpace} (hQ : IsCompact Q) (hQO : Q ⊆ O)
    {x₀ : A} (hx₀ : x₀ ∈ D) (hc : ContDiffOn ℝ ∞ (f x₀) O) (hU : U ⊆ D ∩ ball x₀ 1) :
    BoundedWithLinearDistBoundWhere U (fun _ u => u ∈ Q) f ∧ BoundedWithLinearDistBoundWhere U (fun _ u => u ∈ Q) (fun x u => fderiv ℝ (f x) u) := by
  obtain ⟨C, hC⟩ := h Q hQO hQ
  have hd : ContinuousOn (fun u => fderiv ℝ (f x₀) u) O :=
    (hc.continuousOn_fderiv_of_isOpen hO (by simp))
  obtain ⟨M0, hM0⟩ := hQ.exists_bound_of_continuousOn (hc.continuousOn.mono hQO)
  obtain ⟨M1, hM1⟩ := hQ.exists_bound_of_continuousOn (hd.mono hQO)
  have dx : ∀ x ∈ U, dist x x₀ ≤ 1 := fun x hx => (mem_ball.1 (hU hx).2).le
  constructor
  · refine BoundedWithLinearDistBoundWhere.mk (M0 + |C|) C (fun u x hx hu => ?_) fun u x hx x' hx' hu _ => ?_
    · have := hC x (hU hx).1 x₀ hx₀ u hu 0 (by norm_num)
      rw [norm_iteratedFDeriv_zero_sub] at this
      have h2 : ‖f x u‖ ≤ ‖f x u - f x₀ u‖ + ‖f x₀ u‖ := norm_le_norm_sub_add _ _
      have h3 : C * dist x x₀ ≤ |C| := (mul_le_mul_of_nonneg_right (le_abs_self C) dist_nonneg).trans
        (mul_le_of_le_one_right (abs_nonneg C) (dx x hx))
      linarith [hM0 u hu]
    · have := hC x (hU hx).1 x' (hU hx').1 u hu 0 (by norm_num)
      rwa [norm_iteratedFDeriv_zero_sub] at this
  · refine BoundedWithLinearDistBoundWhere.mk (M1 + |C|) C (fun u x hx hu => ?_) fun u x hx x' hx' hu _ => ?_
    · have := hC x (hU hx).1 x₀ hx₀ u hu 1 (by norm_num)
      rw [norm_iteratedFDeriv_one_sub] at this
      have h2 : ‖fderiv ℝ (f x) u‖ ≤ ‖fderiv ℝ (f x) u - fderiv ℝ (f x₀) u‖ + ‖fderiv ℝ (f x₀) u‖ :=
        norm_le_norm_sub_add _ _
      have h3 : C * dist x x₀ ≤ |C| := (mul_le_mul_of_nonneg_right (le_abs_self C) dist_nonneg).trans
        (mul_le_of_le_one_right (abs_nonneg C) (dx x hx))
      linarith [hM1 u hu]
    · have := hC x (hU hx).1 x' (hU hx').1 u hu 1 (by norm_num)
      rwa [norm_iteratedFDeriv_one_sub] at this

theorem norm_toLp_le_sum_norm {ι W : Type} [Fintype ι] [NormedAddCommGroup W] (v : ι → W) :
    ‖(WithLp.toLp 2 v : PiLp 2 fun _ : ι => W)‖ ≤ ∑ i, ‖v i‖ := by
  rw [PiLp.norm_eq_of_L2]
  refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun i _ => norm_nonneg _, ?_⟩
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => norm_nonneg _

theorem BoundedWithLinearDistBoundWhere.toLp {ι W : Type} [Fintype ι] [NormedAddCommGroup W] {f : ι → A → Θ → W}
    (h : ∀ i, BoundedWithLinearDistBoundWhere U G (f i)) : BoundedWithLinearDistBoundWhere U G (fun x θ => (WithLp.toLp 2 (fun i => f i x θ) : PiLp 2 fun _ : ι => W)) := by
  choose M L hM hL h using h
  refine BoundedWithLinearDistBoundWhere.mk (∑ i, M i) (∑ i, L i) (fun θ x hx q => ?_) fun θ x hx x' hx' q q' => ?_
  · exact (norm_toLp_le_sum_norm _).trans (Finset.sum_le_sum fun i _ => (h i θ x hx x hx q q).1)
  · rw [← WithLp.toLp_sub, Finset.sum_mul]
    exact (norm_toLp_le_sum_norm _).trans (Finset.sum_le_sum fun i _ => by
      simpa using (h i θ x hx x' hx' q q').2)

theorem BoundedWithLinearDistBoundWhere.continuousLinearMap_comp {W W' : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W']
    [NormedSpace ℝ W'] (T : W →L[ℝ] W') {f : A → Θ → W} (h : BoundedWithLinearDistBoundWhere U G f) : BoundedWithLinearDistBoundWhere U G (fun x θ => T (f x θ)) :=
  BoundedWithLinearDistBoundWhere.comp_of_linearDistBound h T.lipschitz

theorem BoundedWithLinearDistBoundWhere.norm {W : Type} [NormedAddCommGroup W] {f : A → Θ → W} (h : BoundedWithLinearDistBoundWhere U G f) :
    BoundedWithLinearDistBoundWhere U G (fun x θ => ‖f x θ‖) :=
  BoundedWithLinearDistBoundWhere.comp_of_linearDistBound h lipschitzWith_one_norm

end MonopoleEquations.WeightDistControl
