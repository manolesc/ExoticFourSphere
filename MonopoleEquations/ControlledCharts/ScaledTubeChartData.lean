import MonopoleEquations.ControlledCharts.AdjointConjugationDeterminant
open scoped ContDiff Topology Real RealInnerProductSpace Nat
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.TubeChartEstimates
open MonopoleEquations MonopoleEquations.BubbleGluing

structure ScaledTubeChartData (c : ConstantChoice) (L : ℝ) (D : TubeFace) (p : ComplexTwoSpace) (α β : ℝ) (G PhE : RealFourSpace → RealFourSpace) (εG CM : ℝ) : Prop where
  alpha_pos : 0 < α
  beta_pos : 0 < β
  basePoint_fst_ne_zero : p.1 ≠ 0
  correction_apply_zero : G 0 = 0
  isSmoothWithDerivBound_correction_sub_id : IsSmoothWithDerivBound 17 (ball 0 1) (fun y => G y - y) εG
  correctionBound_nonneg : 0 ≤ εG
  correctionBound_le_one : εG ≤ 1
  correction_mem_ball : ∀ y ∈ ball (0 : RealFourSpace) 1, G y ∈ ball (0 : RealFourSpace) (3 / 2)
  inverse_correction_apply : ∀ y ∈ ball (0 : RealFourSpace) 1, PhE (G y) = y
  faceChart_comp_scaledExpChart_eq_tubeChart : ∀ y ∈ ball (0 : RealFourSpace) 1, (faceChart D ∘ scaledExpChart (tubeCoordChange c.parameters D p) α β) (realFourSpaceToComplexPair y) = tubeChart c.parameters D (scaledExpChart p α β (realFourSpaceToComplexPair (G y)))
  isHolomorphicWithSignAt_faceChart_comp : ∀ y ∈ ball (0 : RealFourSpace) 1, IsHolomorphicWithSignAt (faceChart D ∘ scaledExpChart (tubeCoordChange c.parameters D p) α β) 1 (realFourSpaceToComplexPair y)
  one_le_bound : 1 ≤ CM
  isSmoothWithDerivBound_pullbackPotential : IsSmoothWithDerivBound 18 (ball 0 2) (volumeFormPullback (c.tubeModelPotential (scaleParameter c L) D) (scaledExpChart p α β) ∘ realFourSpaceToComplexPair) CM
  isSmoothWithDerivBound_log_tubeLogWeight : IsSmoothWithDerivBound 13 (ball 0 2) (fun x => Real.log (c.lengthOffset + tubeLogWeight c.initialDepth D (scaledExpChart p α β (realFourSpaceToComplexPair x))) -
    Real.log (c.lengthOffset + tubeLogWeight c.initialDepth D p)) CM
  isSmoothWithDerivBound_log_neighbourDepth : ∀ j, IsSmoothWithDerivBound 13 (ball 0 2) (fun x => Real.log (c.lengthOffset + c.neighbourDepth D j (scaledExpChart p α β (realFourSpaceToComplexPair x)).2)) CM
  complexSecondDeriv_coercive_and_mem_deepLocus : ∀ x ∈ ball (0 : RealFourSpace) 2, (∀ v, CM⁻¹ * ‖v‖ ^ 2 ≤ ⟪complexSecondDeriv (volumeFormPullback (c.tubeModelPotential (scaleParameter c L) D) (scaledExpChart p α β) ∘ realFourSpaceToComplexPair) x v, v⟫) ∧
    scaledExpChart p α β (realFourSpaceToComplexPair x) ∈ c.deepLocus D ∧ tubeChart c.parameters D (scaledExpChart p α β (realFourSpaceToComplexPair x)) ∈ c.enlargedRegion (scaleParameter c L) ∧
    c.terminalDepth + 1 ≤ tubeLogWeight c.initialDepth D (scaledExpChart p α β (realFourSpaceToComplexPair x)) ∧
    ‖fderiv ℝ (fun x => Real.log (c.lengthOffset + tubeLogWeight c.initialDepth D (scaledExpChart p α β (realFourSpaceToComplexPair x)))) x‖ ≤ 1 / (2 * 10 ^ 5) ∧
    ∀ j, ‖fderiv ℝ (fun x => Real.log (c.lengthOffset + c.neighbourDepth D j (scaledExpChart p α β (realFourSpaceToComplexPair x)).2)) x‖ ≤ 1 / (2 * 10 ^ 5)
  pullbackPotential_tubeChart_eq_tubeModelPotential : ∀ q ∈ c.deepLocus D, c.terminalDepth + 1 ≤ tubeLogWeight c.initialDepth D q → volumeFormPullback (c.potential (scaleParameter c L)) (tubeChart c.parameters D) q = c.tubeModelPotential (scaleParameter c L) D q
  depth_tubeChart : ∀ q ∈ c.deepLocus D, c.depth D (tubeChart c.parameters D q) = tubeLogWeight c.initialDepth D q ∧
    (∀ j, c.depth (neighborFace D j) (tubeChart c.parameters D q) = c.neighbourDepth D j q.2) ∧
    ∀ E, E ≠ D → (∀ j, E ≠ neighborFace D j) → c.depth E (tubeChart c.parameters D q) = 0
  mem_tubeDomain_of_mem_deepLocus : ∀ q ∈ c.deepLocus D, q ∈ tubeDomain c.parameters D
  injOn_tubeChart : InjOn (tubeChart c.parameters D) (tubeDomain c.parameters D)
  isSmoothLocalDiffeomorphAt_tubeChart : ∀ q ∈ tubeDomain c.parameters D, IsSmoothLocalDiffeomorphAt (tubeChart c.parameters D) q
  isSmoothNear_potential : ∀ z ∈ c.enlargedRegion (scaleParameter c L), IsSmoothNear (c.potential (scaleParameter c L)) z
  isSmoothNear_tubeModelPotential_of_mem_regularSet : ∀ q ∈ c.deepLocus D, tubeChart c.parameters D q ∈ c.enlargedRegion (scaleParameter c L) → IsSmoothNear (c.tubeModelPotential (scaleParameter c L) D) q
  one_le_lengthOffset : 1 ≤ c.lengthOffset
  neighbourDepth_nonneg : ∀ j w, 0 ≤ c.neighbourDepth D j w
  exp_bound_le_two_mul_errorZoneDepth : Real.exp CM ≤ 2 * errorZoneDepth L
  alpha_le_lengthOffset_add_tubeLogWeight : α ≤ c.lengthOffset + tubeLogWeight c.initialDepth D p
  terminalDepth_nonneg : 0 ≤ c.terminalDepth

namespace ScaledTubeChartData
variable {c : ConstantChoice} {L : ℝ} {D : TubeFace} {p : ComplexTwoSpace} {α β : ℝ} {G PhE : RealFourSpace → RealFourSpace} {εG CM : ℝ}

lemma apply_mem_ball_two (h : ScaledTubeChartData c L D p α β G PhE εG CM) {y : RealFourSpace} (hy : y ∈ ball (0 : RealFourSpace) 1) :
    G y ∈ ball (0 : RealFourSpace) 2 := by
  have := h.correction_mem_ball y hy; simp only [mem_ball, dist_zero_right] at this ⊢; linarith

lemma scaledExpChart_mem_deepLocus (h : ScaledTubeChartData c L D p α β G PhE εG CM) {y : RealFourSpace} (hy : y ∈ ball (0 : RealFourSpace) 1) :
    scaledExpChart p α β (realFourSpaceToComplexPair (G y)) ∈ c.deepLocus D := (h.complexSecondDeriv_coercive_and_mem_deepLocus _ (h.apply_mem_ball_two hy)).2.1

lemma contDiffAt_correction (h : ScaledTubeChartData c L D p α β G PhE εG CM) {y : RealFourSpace} (hy : y ∈ ball (0 : RealFourSpace) 1) :
    ContDiffAt ℝ ∞ G y := by
  have h1 : ContDiffAt ℝ ∞ (fun y => G y - y) y := (h.isSmoothWithDerivBound_correction_sub_id y hy).1.self_of_nhds
  have : G = fun y => (G y - y) + y := by funext z; abel
  rw [this]; exact h1.add contDiffAt_id

lemma norm_iteratedFDeriv_succ_id_le_one (i : ℕ) (x : RealFourSpace) : ‖iteratedFDeriv ℝ (i + 1) (fun y : RealFourSpace => y) x‖ ≤ 1 := by
  have hf : (fderiv ℝ fun y : RealFourSpace => y) = fun _ => ContinuousLinearMap.id ℝ RealFourSpace := by
    funext z; exact fderiv_id'
  rw [← norm_iteratedFDeriv_fderiv, hf]
  rcases i with _ | i
  · rw [norm_iteratedFDeriv_zero]; exact ContinuousLinearMap.norm_id_le
  · rw [iteratedFDeriv_const_of_ne (by omega)]; simp

lemma norm_iteratedFDeriv_correction_le (h : ScaledTubeChartData c L D p α β G PhE εG CM) {y : RealFourSpace} (hy : y ∈ ball (0 : RealFourSpace) 1) (i : ℕ)
    (hi1 : 1 ≤ i) (hi : i ≤ 17) : ‖iteratedFDeriv ℝ i G y‖ ≤ 2 ^ i := by
  have h1 : ContDiffAt ℝ ∞ (fun y => G y - y) y := (h.isSmoothWithDerivBound_correction_sub_id y hy).1.self_of_nhds
  have hG : G = fun y => (G y - y) + y := by funext z; abel
  have e : iteratedFDeriv ℝ i G y = iteratedFDeriv ℝ i (fun y => G y - y) y + iteratedFDeriv ℝ i (fun y : RealFourSpace => y) y := by
    conv_lhs => rw [hG]
    exact iteratedFDeriv_add_apply (h1.of_le (by exact_mod_cast le_top)) (contDiffAt_id.of_le (by exact_mod_cast le_top))
  rw [e]
  have h2 := (h.isSmoothWithDerivBound_correction_sub_id y hy).2 i hi
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have h3 := norm_iteratedFDeriv_succ_id_le_one j y
  have h4 : (2 : ℝ) ≤ 2 ^ (j + 1) := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (j + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  calc _ ≤ ‖iteratedFDeriv ℝ (j + 1) (fun y => G y - y) y‖ + ‖iteratedFDeriv ℝ (j + 1) (fun y : RealFourSpace => y) y‖ :=
        norm_add_le _ _
    _ ≤ εG + 1 := add_le_add h2 h3
    _ ≤ 2 ^ (j + 1) := by linarith [h.correctionBound_le_one]

lemma norm_fderiv_correction_le_two (h : ScaledTubeChartData c L D p α β G PhE εG CM) {y : RealFourSpace} (hy : y ∈ ball (0 : RealFourSpace) 1) :
    ‖fderiv ℝ G y‖ ≤ 2 := by
  have := h.norm_iteratedFDeriv_correction_le hy 1 le_rfl (by norm_num)
  rwa [← norm_iteratedFDeriv_one, pow_one] at *

end ScaledTubeChartData

end MonopoleEquations.TubeChartEstimates
