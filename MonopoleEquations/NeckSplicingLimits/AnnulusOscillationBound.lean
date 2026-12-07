import MonopoleEquations.NeckSplicingLimits.AffinePullbackNeckGauges
open scoped ContDiff Topology RealInnerProductSpace
open Metric Set
noncomputable section
namespace MonopoleEquations.AnnulusOscillationBound
open MonopoleEquations

theorem mem_annulus {z x : RealFourSpace} {a b : ℝ} : x ∈ annulus z a b ↔ a < ‖x - z‖ ∧ ‖x - z‖ < b := by
  simp only [annulus, mem_sdiff, mem_ball, mem_closedBall, dist_eq_norm, not_le]; tauto

theorem one_lt_rank : 1 < Module.rank ℝ RealFourSpace := by
  rw [← Module.finrank_eq_rank]; simp

theorem opNorm_le_sum_norm_apply_single {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (L : RealFourSpace →L[ℝ] W) :
    ‖L‖ ≤ ∑ i, ‖L (EuclideanSpace.single i 1)‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun i _ => norm_nonneg _) fun v => ?_
  have hv : v = ∑ i, v i • EuclideanSpace.single i (1 : ℝ) := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v]
    simp [EuclideanSpace.basisFun_apply]
  calc ‖L v‖ = ‖∑ i, v i • L (EuclideanSpace.single i 1)‖ := by
        conv_lhs => rw [hv]
        simp [map_sum, map_smul]
    _ ≤ ∑ i, ‖v i • L (EuclideanSpace.single i 1)‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖v‖ * ‖L (EuclideanSpace.single i 1)‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le v i) (norm_nonneg _)
    _ = (∑ i, ‖L (EuclideanSpace.single i 1)‖) * ‖v‖ := by rw [← Finset.mul_sum, mul_comm]

theorem flat_smoothOn {U : Set RealFourSpace} (hU : IsOpen U) : Frame.flat.IsSmoothOn U :=
  ⟨hU, contDiffOn_const, fun _ _ => ⟨ContinuousLinearEquiv.refl ℝ RealFourSpace, rfl⟩⟩

theorem norm_fderiv_le_norm_add_norm_gaugeTransform (hG : CurvatureGaugeCovariant) (hN : FactorwiseNormalizeIsSmoothRetraction) {r s : ℕ} (A : GaugePotential r s) (h : RealFourSpace → GaugeAmbientAlgebra r s)
    (U : Set RealFourSpace) (hU : IsOpen U) (hA : ContDiffOn ℝ ∞ A U) (hh : IsSmoothUnitaryOn h U) (x : RealFourSpace) (hx : x ∈ U) :
    ‖fderiv ℝ h x‖ ≤ 4 * ‖(InfinitesimalGaugeAlgebra.toGaugeAlgebra : InfinitesimalGaugeAlgebra r s →L[ℝ] GaugeAmbientAlgebra r s)‖ *
      (‖A x‖ + ‖gaugeTransform Frame.flat h A x‖) := by
  obtain ⟨-, -, h3, -⟩ := hG r s Frame.flat U A h (flat_smoothOn hU) hA hh
  have hu := (hN r s).2.1 (h x) (hh.mem_unitary x hx)
  refine (opNorm_le_sum_norm_apply_single _).trans ?_
  have : ∀ i, ‖fderiv ℝ h x (EuclideanSpace.single i 1)‖ ≤ ‖(InfinitesimalGaugeAlgebra.toGaugeAlgebra : InfinitesimalGaugeAlgebra r s →L[ℝ] GaugeAmbientAlgebra r s)‖ *
      (‖A x‖ + ‖gaugeTransform Frame.flat h A x‖) := by
    intro i
    have e := h3 x hx i
    simp only [Frame.directionalDeriv, Frame.basisVector, Frame.flat, ContinuousLinearMap.id_apply] at e
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [hu.2.2 _ |>.1, hu.2.2 _ |>.2, mul_add]
    exact add_le_add
      ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le _ _) (norm_nonneg _)))
      ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le _ _) (norm_nonneg _)))
  calc ∑ i, ‖fderiv ℝ h x (EuclideanSpace.single i 1)‖
      ≤ ∑ _i : Fin 4, ‖(InfinitesimalGaugeAlgebra.toGaugeAlgebra : InfinitesimalGaugeAlgebra r s →L[ℝ] GaugeAmbientAlgebra r s)‖ * (‖A x‖ + ‖gaugeTransform Frame.flat h A x‖) :=
        Finset.sum_le_sum fun i _ => this i
    _ = _ := by simp; ring

theorem isOpen_annulus (z : RealFourSpace) (a b : ℝ) : IsOpen (annulus z a b) := isOpen_ball.sdiff isClosed_closedBall

theorem norm_sub_radial_le_of_norm_fderiv_le {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (f : RealFourSpace → W) {z x : RealFourSpace}
    {α β ρ B : ℝ} (h0 : 0 ≤ α) (hx : x ∈ annulus z α β) (hρ : α < ρ ∧ ρ < β)
    (hd : ∀ p ∈ annulus z α β, DifferentiableAt ℝ f p) (hB : ∀ p ∈ annulus z α β, ‖fderiv ℝ f p‖ ≤ B) :
    ‖f x - f (z + (ρ / ‖x - z‖) • (x - z))‖ ≤ B * β := by
  have hx' := mem_annulus.1 hx
  have hn : 0 < ‖x - z‖ := lt_of_le_of_lt h0 hx'.1
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB x hx)
  set x' := z + (ρ / ‖x - z‖) • (x - z)
  have hseg : segment ℝ x x' ⊆ annulus z α β := by
    rintro p ⟨a, b, ha, hb, hab, rfl⟩
    obtain rfl : b = 1 - a := by linarith
    have e : a • x + (1 - a) • x' - z = (a + (1 - a) * (ρ / ‖x - z‖)) • (x - z) := by
      simp only [x']; module
    have hc : (ρ / ‖x - z‖) * ‖x - z‖ = ρ := div_mul_cancel₀ _ hn.ne'
    have hnn : 0 ≤ a + (1 - a) * (ρ / ‖x - z‖) :=
      add_nonneg ha (mul_nonneg hb (div_nonneg (by linarith) hn.le))
    have en : ‖a • x + (1 - a) • x' - z‖ = a * ‖x - z‖ + (1 - a) * ρ := by
      rw [e, norm_smul, Real.norm_of_nonneg hnn, add_mul, mul_assoc, hc]
    rw [mem_annulus, en]
    constructor
    · rcases eq_or_lt_of_le ha with h | h
      · subst h; nlinarith
      · nlinarith
    · rcases eq_or_lt_of_le ha with h | h
      · subst h; nlinarith
      · nlinarith
  have hmv := (convex_segment x x').norm_image_sub_le_of_norm_fderiv_le
    (fun p hp => hd p (hseg hp)) (fun p hp => hB p (hseg hp)) (left_mem_segment ℝ x x')
    (right_mem_segment ℝ x x')
  have hdist : ‖x' - x‖ ≤ β := by
    have e : x' - x = (ρ / ‖x - z‖ - 1) • (x - z) := by simp only [x']; module
    rw [e, norm_smul, Real.norm_eq_abs, ← abs_of_pos hn, ← abs_mul, abs_of_pos hn, sub_mul,
      div_mul_cancel₀ _ hn.ne', one_mul, abs_le]
    constructor <;> linarith
  rw [norm_sub_rev]
  exact hmv.trans (mul_le_mul_of_nonneg_left hdist hB0)

end MonopoleEquations.AnnulusOscillationBound
