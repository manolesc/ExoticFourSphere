import MonopoleEquations.BubbleTreeModels.BubbleTreeConvergence
import MonopoleEquations.ConnectionsAndCurvature.SelfDualDecompositionIdentities
import MonopoleEquations.BubbleTreeModels.RescaledTreeDescendantSubtreeMass
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.RescaledTreeConvergence

theorem smoothStepDown_nonneg (a b x : ℝ) : 0 ≤ smoothStepDown a b x := Real.smoothTransition.nonneg _
theorem smoothStepDown_le_one (a b x : ℝ) : smoothStepDown a b x ≤ 1 := Real.smoothTransition.le_one _
theorem continuous_smoothStepDown (a b : ℝ) : Continuous (smoothStepDown a b) :=
  Real.smoothTransition.continuous.comp ((continuous_const.sub continuous_id).div_const _)
theorem smoothStepDown_eq_zero_of_le {a b x : ℝ} (h : a < b) (hx : b ≤ x) : smoothStepDown a b x = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
theorem unitBallBump_nonneg (w : RealFourSpace) : 0 ≤ unitBallBump w := smoothStepDown_nonneg _ _ _
theorem unitBallBump_le_one (w : RealFourSpace) : unitBallBump w ≤ 1 := smoothStepDown_le_one _ _ _
theorem continuous_unitBallBump : Continuous unitBallBump := (continuous_smoothStepDown 1 4).comp (continuous_norm.pow 2)
theorem unitBallBump_eq_zero_of_two_le_norm {w : RealFourSpace} (h : 2 ≤ ‖w‖) : unitBallBump w = 0 := smoothStepDown_eq_zero_of_le (by norm_num) (by nlinarith)
theorem unitBallBump_zero : unitBallBump 0 = 1 := by
  unfold unitBallBump smoothStepDown
  exact Real.smoothTransition.one_of_one_le (by norm_num)
theorem hasCompactSupport_unitBallBump : HasCompactSupport unitBallBump :=
  HasCompactSupport.intro (isCompact_closedBall (0 : RealFourSpace) 2) fun x hx =>
    unitBallBump_eq_zero_of_two_le_norm (by simp at hx; exact hx.le)
theorem isContinuousTestFunction_unitBallBump : IsContinuousTestFunction unitBallBump := ⟨continuous_unitBallBump, hasCompactSupport_unitBallBump⟩
theorem isContinuousTestFunction_unitBallBump_mul {f : RealFourSpace → ℝ} (hf : Continuous f) : IsContinuousTestFunction fun w => unitBallBump w * f w :=
  ⟨continuous_unitBallBump.mul hf, hasCompactSupport_unitBallBump.mul_right⟩

theorem norm_eq_one_of_star_mul_self_eq_one {p : ℍ} (h : star p * p = 1) : ‖p‖ = 1 := by
  have := congrArg norm h
  rw [norm_mul, Quaternion.norm_star, norm_one] at this
  nlinarith [norm_nonneg p]
theorem star_mul_self_and_mul_star_eq_one_of_norm {p : ℍ} (h : ‖p‖ = 1) : star p * p = 1 ∧ p * star p = 1 := by
  rw [Quaternion.star_mul_self, Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, h]
  simp
theorem norm_gaugeGroup_component_eq_one (h : GaugeGroup 1 0) : ‖h.1.1 0‖ = 1 :=
  norm_eq_one_of_star_mul_self_eq_one (congrArg (fun a : GaugeAmbientAlgebra 1 0 => a.1 0) h.2.1)
theorem norm_spinComponents_eq_one_of_mem_unitary {r s : ℕ} {k : SpinGaugeMonoid r s} (hk : k ∈ unitary (SpinGaugeMonoid r s)) : ‖k.1‖ = 1 ∧ ‖k.2.1‖ = 1 :=
  ⟨norm_eq_one_of_star_mul_self_eq_one (congrArg (fun a : SpinGaugeMonoid r s => a.1) hk.1), norm_eq_one_of_star_mul_self_eq_one (congrArg (fun a : SpinGaugeMonoid r s => a.2.1) hk.1)⟩

theorem continuous_quaternionCoords_apply (m : Fin 4) : Continuous fun p => quaternionCoords p m := by
  fin_cases m
  exacts [Quaternion.continuous_re, Quaternion.continuous_imI, Quaternion.continuous_imJ,
    Quaternion.continuous_imK]
theorem continuous_leftRightMulCLM_star_one_apply : Continuous fun w : ℍ × RealFourSpace => leftRightMulCLM (star w.1) 1 w.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (f := fun w : ℍ × RealFourSpace => fun m => leftRightMulCLM (star w.1) 1 w.2 m)
    (continuous_pi fun m => ?_)
  have e : (fun w : ℍ × RealFourSpace => leftRightMulCLM (star w.1) 1 w.2 m) =
      fun w => ∑ n, quaternionCoords (star w.1 * quaternionBasis n * star 1) m * w.2 n := by
    funext w; simp [leftRightMulCLM, leftRightMulMatrix]
  rw [e]
  refine continuous_finsetSum _ fun n _ => Continuous.mul ?_ (by fun_prop)
  exact (continuous_quaternionCoords_apply m).comp (by fun_prop)

section
variable [hA : Fact LeftRightMulIsDoubleCover]
theorem leftRightMulCLM_comp_star_eq_id {p q : ℍ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    leftRightMulCLM p q ∘L leftRightMulCLM (star p) (star q) = .id ℝ RealFourSpace ∧ leftRightMulCLM (star p) (star q) ∘L leftRightMulCLM p q = .id ℝ RealFourSpace := by
  obtain ⟨hm, h1, -⟩ := hA.out
  constructor
  · change leftRightMulCLM p q * _ = 1
    rw [← hm, (star_mul_self_and_mul_star_eq_one_of_norm hp).2, (star_mul_self_and_mul_star_eq_one_of_norm hq).2, h1]
  · change leftRightMulCLM _ _ * leftRightMulCLM p q = 1
    rw [← hm, (star_mul_self_and_mul_star_eq_one_of_norm hp).1, (star_mul_self_and_mul_star_eq_one_of_norm hq).1, h1]
theorem inverse_leftRightMulCLM {p q : ℍ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    (leftRightMulCLM p q).inverse = leftRightMulCLM (star p) (star q) :=
  ContinuousLinearMap.inverse_eq (leftRightMulCLM_comp_star_eq_id hp hq).1 (leftRightMulCLM_comp_star_eq_id hp hq).2
theorem isInvertible_leftRightMulCLM {p q : ℍ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) : (leftRightMulCLM p q).IsInvertible :=
  ⟨ContinuousLinearEquiv.equivOfInverse' _ _ (leftRightMulCLM_comp_star_eq_id hp hq).1 (leftRightMulCLM_comp_star_eq_id hp hq).2, rfl⟩
theorem norm_leftRightMulCLM_apply {p q : ℍ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (v : RealFourSpace) : ‖leftRightMulCLM p q v‖ = ‖v‖ :=
  (hA.out.2.2.1 p q hp hq).1 v
theorem det_leftRightMulCLM {p q : ℍ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) : (leftRightMulCLM p q).det = 1 :=
  (hA.out.2.2.1 p q hp hq).2.1

theorem inverse_linearPart_apply {r s k : ℕ} {V : Type} (Λ : ChartPotentialData r s V k) (ξ : BubbleParameters r s) (h0 : ξ.2.1 ≠ 0)
    (hi : (Λ.frame ξ.1).IsInvertible) (u : RealFourSpace) :
    (Λ.linearPart ξ).inverse u = ξ.2.1⁻¹ • leftRightMulCLM (star (ξ.2.2.1.1.1 0)) 1 ((Λ.frame ξ.1).inverse u) := by
  have hn := norm_gaugeGroup_component_eq_one ξ.2.2.1
  have hc := leftRightMulCLM_comp_star_eq_id hn (norm_one (α := ℍ))
  rw [star_one] at hc
  obtain ⟨E, hE⟩ := hi
  have : (Λ.linearPart ξ).inverse =
      ξ.2.1⁻¹ • (leftRightMulCLM (star (ξ.2.2.1.1.1 0)) 1 ∘L (Λ.frame ξ.1).inverse) := by
    apply ContinuousLinearMap.inverse_eq
    · ext1 v
      have := congrArg (fun L : RealFourSpace →L[ℝ] RealFourSpace => L (E.symm v)) hc.1
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at this
      simp [ChartPotentialData.linearPart, ← hE, this, smul_smul, h0]
    · ext1 v
      have := congrArg (fun L : RealFourSpace →L[ℝ] RealFourSpace => L v) hc.2
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at this
      simp [ChartPotentialData.linearPart, ← hE, this, smul_smul, h0]
  rw [this]; rfl
end

theorem tendsto_inverse_of_isInvertible {ι : Type} {l : Filter ι} {L : ι → RealFourSpace →L[ℝ] RealFourSpace} {L0 : RealFourSpace →L[ℝ] RealFourSpace}
    (h : Tendsto L l (𝓝 L0)) (hi : L0.IsInvertible) :
    Tendsto (fun n => (L n).inverse) l (𝓝 L0.inverse) :=
  ((hi.contDiffAt_map_inverse (n := 0)).continuousAt.tendsto).comp h
theorem tendsto_clm_apply {ι : Type} {l : Filter ι} {L : ι → RealFourSpace →L[ℝ] RealFourSpace} {L0 : RealFourSpace →L[ℝ] RealFourSpace} {v : ι → RealFourSpace} {v₀}
    (h : Tendsto L l (𝓝 L0)) (hv : Tendsto v l (𝓝 v₀)) :
    Tendsto (fun n => L n (v n)) l (𝓝 (L0 v₀)) :=
  ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := RealFourSpace) (F := RealFourSpace)).continuous.tendsto (L0, v₀)).comp
    (h.prodMk_nhds hv)

theorem tendsto_mul_prod_mul_zero {ι I : Type} [Fintype I] {l : Filter ι} {R : ι → ℝ} {R0 : ℝ} {F G : I → ι → ℝ}
    {F0 : I → ℝ} (hR : Tendsto R l (𝓝 R0)) (hF : ∀ i, Tendsto (F i) l (𝓝 (F0 i)))
    (hG : ∀ i n, 0 ≤ G i n ∧ G i n ≤ 1) (h : ∃ i, F0 i = 0 ∨ ∀ᶠ n in l, G i n = 0) :
    Tendsto (fun n => R n * ∏ i, F i n * G i n) l (𝓝 0) := by
  obtain ⟨i, h | h⟩ := h
  · have h1 : Tendsto (fun n => R n * ∏ i, F i n) l (𝓝 0) := by
      have := hR.mul (tendsto_finsetProd Finset.univ fun i _ => hF i)
      rwa [Finset.prod_eq_zero (Finset.mem_univ i) h, mul_zero] at this
    refine squeeze_zero_norm (fun n => ?_) (tendsto_norm_zero.comp h1)
    rw [Finset.prod_mul_distrib, ← mul_assoc, norm_mul]
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun i _ => (hG i n).1)]
    exact Finset.prod_le_one (fun i _ => (hG i n).1) fun i _ => (hG i n).2
  · refine tendsto_const_nhds.congr' (h.mono fun n hn => ?_)
    have : ∏ i, F i n * G i n = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hn, mul_zero])
    simp only [this, mul_zero]

theorem integrable_energyDensity (hV : TwoChartConnectionProperties) {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary) {v : TwoChartConnection r s} (hv : v.IsSmoothAntiSelfDual) :
    Integrable v.energyDensity := by
  obtain ⟨⟨C, hC⟩, hc, -⟩ := hV r s V P (fun _ => 1) hP v hv
  have hi := (integrable_rpow_neg_one_add_norm_sq (E := RealFourSpace) (μ := volume) (r := 8)
    (by simp; norm_num)).const_mul C
  refine hi.mono' hc.aestronglyMeasurable (.of_forall fun y => ?_)
  have h0 : 0 ≤ v.energyDensity y := sq_nonneg _
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  refine (hC y).trans (le_of_eq ?_)
  rw [show (-(8 : ℝ) / 2) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
    Real.rpow_natCast, inv_pow]

end MonopoleEquations.RescaledTreeConvergence
