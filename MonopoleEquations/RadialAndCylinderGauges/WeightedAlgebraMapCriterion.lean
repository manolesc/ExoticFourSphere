import MonopoleEquations.RadialAndCylinderGauges.ScaledDerivativeBigOCalculus
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace WeightedDerivativeClosure
open PlanarFieldEquations

theorem commutatorTorusVector_sub_one (y : Fin 4 → ℝ) (x : GaugeAmbientAlgebra 2 2) : commutatorTorusVector y (x - 1) = commutatorTorusVector y x := by
  rw [commutatorTorusVector_apply, commutatorTorusVector_apply, mul_sub, sub_mul, mul_one, one_mul]; abel

theorem exists_common_scaledDerivBound_const {y : Fin 4 → ℝ} {f : ℂ → GaugeAmbientAlgebra 2 2} (h1 : ∀ j, ∃ C, ScaledDerivBoundNearOrigin (1 / 10) j C (scaledCovariantDeriv y f))
    (h2 : ∀ j, ∃ C, ScaledDerivBoundNearOrigin 0 j C f) : ∀ j, ∃ C, ScaledDerivBoundNearOrigin (1 / 10) j C (scaledCovariantDeriv y f) ∧ ScaledDerivBoundNearOrigin 0 j C f := fun j => by
  obtain ⟨C1, hC1⟩ := h1 j
  obtain ⟨C2, hC2⟩ := h2 j
  exact ⟨max C1 C2, scaledDerivBoundNearOrigin_mono_const hC1 (le_max_left _ _), scaledDerivBoundNearOrigin_mono_const hC2 (le_max_right _ _)⟩

section
variable [Fact ScaledDerivBigOCalculus] {ρ : ℝ}

theorem scaledDerivBigONearOrigin_norm (hρ : 0 < ρ) : ScaledDerivBigONearOrigin 1 ρ fun z : ℂ => ‖z‖ :=
  scaledDerivBigONearOrigin_congr_of_pos hρ (scaledDerivBigONearOrigin_fun_norm_rpow hρ 1) fun z _ => by simp only [Real.rpow_one]

theorem scaledDerivBigONearOrigin_im_div_norm (hρ : 0 < ρ) : ScaledDerivBigONearOrigin 0 ρ fun z : ℂ => z.im / ‖z‖ :=
  scaledDerivBigONearOrigin_congr_of_pos hρ (scaledDerivBigONearOrigin_of_exponent_eq (scaledDerivBigONearOrigin_bilin_add hρ (ContinuousLinearMap.mul ℝ ℝ) (scaledDerivBigONearOrigin_im hρ) (scaledDerivBigONearOrigin_fun_norm_rpow hρ (-1))) (by norm_num))
    fun z _ => by simp [Real.rpow_neg_one, div_eq_mul_inv]

theorem scaledDerivBigONearOrigin_re_div_norm (hρ : 0 < ρ) : ScaledDerivBigONearOrigin 0 ρ fun z : ℂ => z.re / ‖z‖ :=
  scaledDerivBigONearOrigin_congr_of_pos hρ (scaledDerivBigONearOrigin_of_exponent_eq (scaledDerivBigONearOrigin_bilin_add hρ (ContinuousLinearMap.mul ℝ ℝ) (scaledDerivBigONearOrigin_re hρ) (scaledDerivBigONearOrigin_fun_norm_rpow hρ (-1))) (by norm_num))
    fun z _ => by simp [Real.rpow_neg_one, div_eq_mul_inv]

theorem scaledDerivBigO_scaledCovariantDeriv_of_sub_one (y : Fin 4 → ℝ) (hρ : 0 < ρ) {f : ℂ → GaugeAmbientAlgebra 2 2}
    (h1 : ScaledDerivBigONearOrigin (1 / 10) ρ fun z => f z - 1) : ScaledDerivBigONearOrigin (1 / 10) ρ (scaledCovariantDeriv y f) := by
  have hc : ScaledDerivBigONearOrigin (1 / 10) ρ fun z => commutatorTorusVector y (f z - 1) := scaledDerivBigONearOrigin_clm_apply hρ (commutatorTorusVector y) h1
  have t1 : ScaledDerivBigONearOrigin (1 / 10) ρ fun z => (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] GaugeAmbientAlgebra 2 2 →L[ℝ] GaugeAmbientAlgebra 2 2) ‖z‖
      (derivAlongReal (fun z => f z - 1) z) :=
    scaledDerivBigONearOrigin_of_exponent_eq (scaledDerivBigONearOrigin_bilin_add hρ _ (scaledDerivBigONearOrigin_norm hρ) (scaledDerivBigONearOrigin_derivAlongReal_of_pos hρ h1)) (by norm_num)
  have t2 : ScaledDerivBigONearOrigin (1 / 10) ρ fun z => (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] GaugeAmbientAlgebra 2 2 →L[ℝ] GaugeAmbientAlgebra 2 2)
      (z.im / ‖z‖) (commutatorTorusVector y (f z - 1)) :=
    scaledDerivBigONearOrigin_of_exponent_eq (scaledDerivBigONearOrigin_bilin_add hρ _ (scaledDerivBigONearOrigin_im_div_norm hρ) hc) (by norm_num)
  have t3 : ScaledDerivBigONearOrigin (1 / 10) ρ fun z => (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] GaugeAmbientAlgebra 2 2 →L[ℝ] GaugeAmbientAlgebra 2 2) ‖z‖
      (derivAlongImag (fun z => f z - 1) z) :=
    scaledDerivBigONearOrigin_of_exponent_eq (scaledDerivBigONearOrigin_bilin_add hρ _ (scaledDerivBigONearOrigin_norm hρ) (scaledDerivBigONearOrigin_derivAlongImag_of_pos hρ h1)) (by norm_num)
  have hsmul : ScaledDerivBigONearOrigin (1 / 10) ρ fun z => (-(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] GaugeAmbientAlgebra 2 2 →L[ℝ] GaugeAmbientAlgebra 2 2))
      (z.re / ‖z‖) (commutatorTorusVector y (f z - 1)) :=
    scaledDerivBigONearOrigin_of_exponent_eq (scaledDerivBigONearOrigin_bilin_add hρ _ (scaledDerivBigONearOrigin_re_div_norm hρ) hc) (by norm_num)
  refine scaledDerivBigONearOrigin_congr_of_pos hρ (scaledDerivBigONearOrigin_prodMk hρ (scaledDerivBigONearOrigin_add_of_pos hρ t1 t2) (scaledDerivBigONearOrigin_add_of_pos hρ t3 hsmul)) fun z _ => ?_
  rw [scaledCovariantDeriv_eq]
  simp only [derivAlongReal, derivAlongImag, fderiv_sub_const, ContinuousLinearMap.lsmul_apply, neg_apply,
    commutatorTorusVector_sub_one]
  refine Prod.ext ?_ ?_ <;> simp [commutatorTorusVector_apply, sub_eq_add_neg]

theorem scaledDerivBigO_zero_of_sub_one (hρ : 0 < ρ) {f : ℂ → GaugeAmbientAlgebra 2 2} (h1 : ScaledDerivBigONearOrigin (1 / 10) ρ fun z => f z - 1) : ScaledDerivBigONearOrigin 0 ρ f :=
  scaledDerivBigONearOrigin_congr_of_pos hρ (scaledDerivBigONearOrigin_add_of_pos hρ (scaledDerivBigONearOrigin_mono_exponent_of_pos hρ h1 (by norm_num)) (scaledDerivBigONearOrigin_const hρ 1)) fun z _ => sub_add_cancel (f z) 1

theorem weightedAlgebraMap_of_smooth_of_bigO_of_weightedL2 (y : Fin 4 → ℝ) (l : GaugeAmbientAlgebra 2 2) (f : ℂ → GaugeAmbientAlgebra 2 2) (hs : ContDiffOn ℝ ∞ f puncturedPlane) (he : IsNegationEquivariant f)
    (ht : ∃ ρ > 0, ScaledDerivBigONearOrigin (1 / 10) ρ fun z => f z - 1) (hfar : AllDerivsWeightedL2AwayFromOrigin fun z => f z - l) : WeightedAlgebraMap y l f := by
  obtain ⟨ρ, hρ, h1⟩ := ht
  exact ⟨hs, he, exists_common_scaledDerivBound_const (exists_scaledDerivBound_of_scaledDerivBigO hρ (scaledDerivBigO_scaledCovariantDeriv_of_sub_one y hρ h1) (contDiffOn_scaledCovariantDeriv y f hs)) (exists_scaledDerivBound_of_scaledDerivBigO hρ (scaledDerivBigO_zero_of_sub_one hρ h1) hs),
    hfar⟩

theorem weightedL2BoundAwayFromOrigin_one_sub_one (j : ℕ) : WeightedL2BoundAwayFromOrigin 0 j 0 (fun _ : ℂ => (1 : GaugeAmbientAlgebra 2 2) - 1) := by
  have h : ∀ z : ℂ, iteratedFDerivNorm j (fun _ : ℂ => (1 : GaugeAmbientAlgebra 2 2) - 1) z = 0 := fun z => by
    simp [iteratedFDerivNorm, sub_self]
  simp only [WeightedL2BoundAwayFromOrigin, h]
  simp

theorem weightedAlgebraMap_const_one (y : Fin 4 → ℝ) : WeightedAlgebraMap y 1 (fun _ => 1) := by
  refine weightedAlgebraMap_of_smooth_of_bigO_of_weightedL2 y 1 (fun _ => 1) contDiffOn_const (fun z _ => by simp) ⟨1, one_pos, ?_⟩ fun j => ⟨0, weightedL2BoundAwayFromOrigin_one_sub_one j⟩
  exact scaledDerivBigONearOrigin_congr_of_pos one_pos (scaledDerivBigONearOrigin_clm_apply one_pos (0 : ℝ →L[ℝ] GaugeAmbientAlgebra 2 2) (scaledDerivBigONearOrigin_fun_norm_rpow one_pos (1 / 10))) fun z _ => by simp

end

end WeightedDerivativeClosure
end MonopoleEquations
