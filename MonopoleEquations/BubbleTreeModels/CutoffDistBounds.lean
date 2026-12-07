import MonopoleEquations.BubbleTreeModels.WeightDistBoundAlgebra
import MonopoleEquations.BubbleTreeModels.BoundedContinuousTestFunctions
open scoped ContDiff Topology RealInnerProductSpace NNReal
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.WeightDistControl

variable {A Θ : Type} [PseudoMetricSpace A] {U : Set A} {G : A → Θ → Prop}
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem BoundedWithLinearDistBoundWhere.smul_of_right_where_ne_zero {a : A → Θ → ℝ} {v : A → Θ → W} (ha : BoundedWithLinearDistBoundWhere U G a)
    (hv : BoundedWithLinearDistBoundWhere U (fun x θ => G x θ ∧ a x θ ≠ 0) v) : BoundedWithLinearDistBoundWhere U G (fun x θ => a x θ • v x θ) := by
  obtain ⟨Ma, La, hMa, hLa, ha⟩ := ha
  obtain ⟨Mv, Lv, hMv, hLv, hv⟩ := hv
  refine BoundedWithLinearDistBoundWhere.mk (Ma * Mv) (2 * max Ma Mv * max La Lv) (fun θ x hx q => ?_) fun θ x hx x' hx' q q' => ?_
  · rw [norm_smul]
    by_cases h0 : a x θ = 0
    · rw [h0, norm_zero, zero_mul]; positivity
    · exact mul_le_mul (ha θ x hx x hx q q).1 (hv θ x hx x hx ⟨q, h0⟩ ⟨q, h0⟩).1 (norm_nonneg _) hMa
  · refine (MonopoleEquations.MomentDistControlledDependence.norm_smul_sub_smul_le_of_ne_zero (L := max La Lv) (M := max Ma Mv) (le_max_of_le_left hLa) dist_nonneg ?_ ?_ ?_ ?_ ?_).trans (le_of_eq (by ring))
    · exact (ha θ x hx x' hx' q q').2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
    · exact ((ha θ x' hx' x' hx' q' q').1.trans (le_max_left _ _))
    · exact fun h => (hv θ x hx x hx ⟨q, h⟩ ⟨q, h⟩).1.trans (le_max_right _ _)
    · exact fun h => (hv θ x' hx' x' hx' ⟨q', h⟩ ⟨q', h⟩).1.trans (le_max_right _ _)
    · exact fun h h' => (hv θ x hx x' hx' ⟨q, h⟩ ⟨q', h'⟩).2.trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)

theorem BoundedWithLinearDistBoundWhere.integral {E : Type} [MeasurableSpace E] {μ : Measure E} {F : A → Θ × E → W} {Q : Set E}
    (hF : BoundedWithLinearDistBoundWhere U (fun x p => G x p.1 ∧ p.2 ∈ Q) F) (hQ : MeasurableSet Q) (hQf : μ Q < ⊤)
    (hi : ∀ θ, ∀ x ∈ U, G x θ → Integrable (fun u => F x (θ, u)) μ)
    (h0 : ∀ θ, ∀ x ∈ U, G x θ → ∀ u, u ∉ Q → F x (θ, u) = 0) :
    BoundedWithLinearDistBoundWhere U G (fun x θ => ∫ u, F x (θ, u) ∂μ) := by
  obtain ⟨M, L, hM, hL, hF⟩ := hF
  refine BoundedWithLinearDistBoundWhere.mk (M * μ.real Q) (L * μ.real Q) (fun θ x hx q => ?_) fun θ x hx x' hx' q q' => ?_
  · have hi' : Integrable (Q.indicator fun _ => M) μ :=
      (integrableOn_const (C := M) (hs := hQf.ne)).integrable_indicator hQ
    refine (norm_integral_le_of_norm_le hi' (Eventually.of_forall fun u => ?_)).trans ?_
    · by_cases hu : u ∈ Q
      · simp only [indicator_of_mem hu]; exact (hF (θ, u) x hx x hx ⟨q, hu⟩ ⟨q, hu⟩).1
      · simp [indicator_of_notMem hu, h0 θ x hx q u hu]
    · rw [integral_indicator hQ, setIntegral_const, smul_eq_mul, mul_comm]
  · have := MonopoleEquations.MomentDistControlledDependence.dist_integral_le_mul_measure_of_support (A := {x // x ∈ U ∧ G x θ}) μ (fun x u => F x.1 (θ, u)) univ Q hQ hQf L
      (fun x _ => hi θ x.1 x.2.1 x.2.2) (fun x _ => Eventually.of_forall fun u hu => h0 θ x.1 x.2.1 x.2.2 u hu)
      (fun x _ x' _ u hu => (hF (θ, u) x.1 x.2.1 x'.1 x'.2.1 ⟨x.2.2, hu⟩ ⟨x'.2.2, hu⟩).2)
      ⟨x, hx, q⟩ trivial ⟨x', hx', q'⟩ trivial
    rw [dist_eq_norm] at this
    refine this.trans (le_of_eq ?_)
    rw [Subtype.dist_eq]

theorem exists_linearDistBound_smoothTransition : ∃ K, LipschitzWith K Real.smoothTransition := by
  obtain ⟨K, hK⟩ := (Real.smoothTransition.contDiff (n := 1)).contDiffOn.exists_lipschitzOnWith
    (s := Icc 0 1) one_ne_zero (convex_Icc 0 1) isCompact_Icc
  refine ⟨K, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  set c : ℝ → ℝ := fun x => (projIcc (0 : ℝ) 1 zero_le_one x : ℝ)
  have hc : ∀ x, Real.smoothTransition x = Real.smoothTransition (c x) := fun x => by
    simp only [c]
    rcases le_total x 0 with h | h
    · rw [projIcc_of_le_left _ h, Real.smoothTransition.zero_of_nonpos h, Real.smoothTransition.zero]
    rcases le_total x 1 with h' | h'
    · rw [projIcc_of_mem _ ⟨h, h'⟩]
    · rw [projIcc_of_right_le _ h', Real.smoothTransition.one_of_one_le h', Real.smoothTransition.one]
  have hm : ∀ x, c x ∈ Icc (0 : ℝ) 1 := fun x => (projIcc (0 : ℝ) 1 zero_le_one x).2
  have hcl : ∀ x y, dist (c x) (c y) ≤ dist x y := fun x y => by
    simp only [c, Real.dist_eq]
    exact abs_projIcc_sub_projIcc _
  rw [hc x, hc y]
  exact (hK.dist_le_mul _ (hm x) _ (hm y)).trans (mul_le_mul_of_nonneg_left (hcl x y) K.2)

theorem exists_linearDistBound_smoothStepDown (a b : ℝ) : ∃ K, LipschitzWith K (smoothStepDown a b) := by
  obtain ⟨K, hK⟩ := exists_linearDistBound_smoothTransition
  have : LipschitzWith (‖(b - a)⁻¹‖₊) (fun x : ℝ => (b - x) / (b - a)) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, Real.dist_eq, ← sub_div, show b - x - (b - y) = y - x by ring, div_eq_mul_inv, abs_mul,
      abs_sub_comm y x, coe_nnnorm, Real.norm_eq_abs, mul_comm]
  exact ⟨_, hK.comp this⟩

theorem norm_smoothStepDown_le_one (a b x : ℝ) : ‖smoothStepDown a b x‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (BubbleTreeContinuity.smoothStepDown_nonneg _ _ _)]; exact BubbleTreeContinuity.smoothStepDown_le_one _ _ _

theorem BoundedWithLinearDistBoundWhere.smoothStepDown_comp {f : A → Θ → ℝ} (hf : BoundedWithLinearDistBoundWhere U G f) (a b : ℝ) : BoundedWithLinearDistBoundWhere U G (fun x θ => smoothStepDown a b (f x θ)) := by
  obtain ⟨K, hK⟩ := exists_linearDistBound_smoothStepDown a b
  exact BoundedWithLinearDistBoundWhere.comp_of_linearDistBound_on hf (S := univ) (hK.lipschitzOnWith) (Mφ := 1) (fun w _ => norm_smoothStepDown_le_one a b w)
    fun _ _ _ _ => mem_univ _

theorem contDiff_unitBallBump : ContDiff ℝ ∞ unitBallBump := by
  unfold unitBallBump smoothStepDown
  exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _)

theorem unitBallBump_eq_zero_of_two_le_norm {w : RealFourSpace} (h : 2 ≤ ‖w‖) : unitBallBump w = 0 := by
  by_contra h'
  have := BubbleTreeContinuity.norm_lt_two_of_unitBallBump_ne_zero h'
  linarith

theorem hasCompactSupport_unitBallBump : HasCompactSupport unitBallBump := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : RealFourSpace) 2) fun w hw => unitBallBump_eq_zero_of_two_le_norm ?_
  simp only [mem_closedBall, dist_zero_right, not_le] at hw
  exact hw.le

theorem exists_linearDistBound_unitBallBump_mul {ψ : RealFourSpace → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    ∃ K : ℝ≥0, ∃ M₁ : ℝ, LipschitzWith K (fun w => unitBallBump w * ψ w) ∧ (∀ w, ‖unitBallBump w * ψ w‖ ≤ M₁) ∧
      ∀ w, 2 ≤ ‖w‖ → unitBallBump w * ψ w = 0 := by
  have hc : HasCompactSupport (fun w => unitBallBump w * ψ w) := hasCompactSupport_unitBallBump.mul_right
  have hd : ContDiff ℝ ∞ (fun w => unitBallBump w * ψ w) := contDiff_unitBallBump.mul hψ
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hd (by simp)
  obtain ⟨M₁, hM₁⟩ := hc.exists_bound_of_continuous hd.continuous
  exact ⟨K, M₁, hK, hM₁, fun w hw => by simp [unitBallBump_eq_zero_of_two_le_norm hw]⟩

end MonopoleEquations.WeightDistControl
