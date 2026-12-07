import MonopoleEquations.LinearizationLimits.WordSpanProjectorThickening
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace WeightedDensityMaxBound
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}

theorem inner_weightOperator_left {E : BlockWeightedExtension V} (hE : E.IsAdmissible P) (n : Fin E.numBlocks → ℝ) (v w : V) :
    ⟪E.weightOperator n v, w⟫ = ⟪v, E.weightOperator n w⟫ := by
  simp only [BlockWeightedExtension.weightOperator, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, sum_inner,
    inner_sum, inner_smul_left, inner_smul_right]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [(hE.blocks.isEquivariantProjection β).2.1]; simp

theorem weightOperator_apply_comm_of_commute {E : BlockWeightedExtension V} (n : Fin E.numBlocks → ℝ) (L : V →L[ℝ] V) (h : ∀ β, E.blockProjection β * L = L * E.blockProjection β) (v : V) :
    E.weightOperator n (L v) = L (E.weightOperator n v) := by
  simp only [BlockWeightedExtension.weightOperator, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, map_sum, map_smul]
  refine Finset.sum_congr rfl fun β _ => ?_
  have := congrArg (fun T : V →L[ℝ] V => T v) (h β)
  simp only [ContinuousLinearMap.mul_apply] at this
  rw [this]

theorem blockProjection_mul_positiveAction_comm {E : BlockWeightedExtension V} (hE : E.IsAdmissible P) (k : SpinGaugeMonoid r s) (β : Fin E.numBlocks) :
    E.blockProjection β * P.positiveAction k = P.positiveAction k * E.blockProjection β := by
  have h := hE.blocks.isEquivariantProjection β
  simp only [QuaternionicRepresentation.positiveAction]
  rw [← mul_assoc, h.2.2.1, mul_assoc, h.2.2.2, mul_assoc]

theorem couplingScale_apply (τ : GaugeFactor r s → ℝ) (ξ : InfinitesimalGaugeAlgebra r s) (α : GaugeAlgebraBasisIndex r s) : InfinitesimalGaugeAlgebra.couplingScale τ ξ α = τ α.factor * ξ α := rfl

theorem couplingScale_one (ξ : InfinitesimalGaugeAlgebra r s) : InfinitesimalGaugeAlgebra.couplingScale (1 : GaugeFactor r s → ℝ) ξ = ξ := by
  ext α; simp [couplingScale_apply]

theorem scaledMomentMap_apply (τ : GaugeFactor r s → ℝ) (v w : V) (a : Fin 3) :
    P.scaledMomentMap τ v w a = InfinitesimalGaugeAlgebra.couplingScale τ (P.polarizedMomentMap a v w) := rfl

theorem mul_sq_norm_le_inner_couplingScale {m : ℝ} {τ : GaugeFactor r s → ℝ} (hτ : ∀ f, m ≤ τ f) (ξ : InfinitesimalGaugeAlgebra r s) :
    m * ‖ξ‖ ^ 2 ≤ ⟪InfinitesimalGaugeAlgebra.couplingScale τ ξ, ξ⟫ := by
  rw [EuclideanSpace.norm_sq_eq, PiLp.inner_apply, Finset.mul_sum]
  refine Finset.sum_le_sum fun α _ => ?_
  simp only [couplingScale_apply, Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial]
  nlinarith [hτ α.factor, sq_nonneg (ξ α)]

theorem sq_norm_couplingScale_le {T : ℝ} {τ : GaugeFactor r s → ℝ} (hτ : ∀ f, |τ f| ≤ T) (ξ : InfinitesimalGaugeAlgebra r s) :
    ‖InfinitesimalGaugeAlgebra.couplingScale τ ξ‖ ^ 2 ≤ T ^ 2 * ‖ξ‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun α _ => ?_
  simp only [couplingScale_apply, Real.norm_eq_abs, sq_abs]
  have h1 := hτ α.factor
  have h2 : (τ α.factor) ^ 2 ≤ T ^ 2 := by
    have := abs_nonneg (τ α.factor); nlinarith [sq_abs (τ α.factor)]
  nlinarith [sq_nonneg (ξ α), mul_pow (τ α.factor) (ξ α) 2]

theorem mul_sq_norm_le_inner_scaledMomentMap {m : ℝ} {τ : GaugeFactor r s → ℝ} (hτ : ∀ f, m ≤ τ f) (v w : V) :
    m * ‖P.scaledMomentMap 1 v w‖ ^ 2 ≤ ⟪P.scaledMomentMap τ v w, P.scaledMomentMap 1 v w⟫ := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.inner_apply, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  simp only [scaledMomentMap_apply, couplingScale_one]
  exact mul_sq_norm_le_inner_couplingScale hτ _

theorem norm_scaledMomentMap_le {T : ℝ} (hT : 0 ≤ T) {τ : GaugeFactor r s → ℝ} (hτ : ∀ f, |τ f| ≤ T) (v w : V) :
    ‖P.scaledMomentMap τ v w‖ ≤ T * ‖P.scaledMomentMap 1 v w‖ := by
  have h : ‖P.scaledMomentMap τ v w‖ ^ 2 ≤ (T * ‖P.scaledMomentMap 1 v w‖) ^ 2 := by
    rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    simp only [scaledMomentMap_apply, couplingScale_one]
    exact sq_norm_couplingScale_le hτ _
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hT (norm_nonneg _)) two_ne_zero).1 h

theorem exists_norm_scaledMomentMap_one_le : ∃ K, 0 ≤ K ∧ ∀ v w : V, ‖P.scaledMomentMap 1 v w‖ ≤ K * (‖v‖ * ‖w‖) := by
  refine ⟨2 * ∑ a, ‖P.polarizedMomentMap a‖, by positivity, fun v w => ?_⟩
  set K := ∑ a, ‖P.polarizedMomentMap a‖
  have hK : 0 ≤ K := by positivity
  have hv : 0 ≤ ‖v‖ * ‖w‖ := by positivity
  have hc : ∀ a, ‖P.scaledMomentMap 1 v w a‖ ≤ K * (‖v‖ * ‖w‖) := fun a => by
    rw [scaledMomentMap_apply, couplingScale_one]
    calc ‖P.polarizedMomentMap a v w‖ ≤ ‖P.polarizedMomentMap a v‖ * ‖w‖ := (P.polarizedMomentMap a v).le_opNorm w
      _ ≤ ‖P.polarizedMomentMap a‖ * ‖v‖ * ‖w‖ := by gcongr; exact (P.polarizedMomentMap a).le_opNorm v
      _ ≤ K * (‖v‖ * ‖w‖) := by
        rw [mul_assoc]; gcongr
        exact Finset.single_le_sum (f := fun a => ‖P.polarizedMomentMap a‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ a)
  have h : ‖P.scaledMomentMap 1 v w‖ ^ 2 ≤ (2 * K * (‖v‖ * ‖w‖)) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    have h0 := hc 0; have h1 := hc 1; have h2 := hc 2
    have n0 := norm_nonneg (P.scaledMomentMap 1 v w 0); have n1 := norm_nonneg (P.scaledMomentMap 1 v w 1)
    have n2 := norm_nonneg (P.scaledMomentMap 1 v w 2)
    have hKv := mul_nonneg hK hv
    nlinarith [mul_le_mul h0 h0 n0 hKv, mul_le_mul h1 h1 n1 hKv, mul_le_mul h2 h2 n2 hKv]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h

theorem le_max_of_mul_sq_le_mul_add_one {k L f : ℝ} (hk : 0 < k) (hL : 0 ≤ L) (hf : 0 ≤ f) (h : k * f ^ 2 ≤ L * f + 1) :
    f ≤ max 1 ((L + 1) / k) := by
  rcases le_or_gt f 1 with h1 | h1
  · exact le_max_of_le_left h1
  · refine le_max_of_le_right ?_
    rw [le_div_iff₀ hk]
    nlinarith

theorem one_div_one_add_mul_le_one_add_of_sq_le {A x f : ℝ} (hA : 0 ≤ A) (hx : 0 ≤ x) (hf : 0 ≤ f) (h : x ^ 2 ≤ A * f) :
    1 / (1 + A) * x ≤ 1 + f := by
  set y := 1 / (1 + A) * x
  have hy : 0 ≤ y := by positivity
  have hθ : (1 / (1 + A)) ^ 2 * A ≤ 1 := by
    rw [div_pow, one_pow, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]; nlinarith
  have hy2 : y ^ 2 ≤ f := by
    calc y ^ 2 = (1 / (1 + A)) ^ 2 * x ^ 2 := by ring
      _ ≤ (1 / (1 + A)) ^ 2 * (A * f) := by gcongr
      _ = ((1 / (1 + A)) ^ 2 * A) * f := by ring
      _ ≤ 1 * f := by gcongr
      _ = f := one_mul f
  rcases le_or_gt y 1 with h1 | h1
  · linarith
  · nlinarith

end WeightedDensityMaxBound
end MonopoleEquations
