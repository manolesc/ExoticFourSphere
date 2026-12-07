import MonopoleEquations.WeightedAnalysis.CoordinateBallProducts
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Metric
noncomputable section
namespace MonopoleEquations
namespace PlanarSymbolProductCoordinates
open WeightedPuncturedPlane

theorem firstComplexCoord_single_zero : firstComplexCoord (EuclideanSpace.single 0 1) = 1 := by apply Complex.ext <;> simp [firstComplexCoord_re, firstComplexCoord_im]
theorem firstComplexCoord_single_one : firstComplexCoord (EuclideanSpace.single 1 1) = Complex.I := by
  apply Complex.ext <;> simp [firstComplexCoord_re, firstComplexCoord_im]
theorem firstComplexCoord_single_two : firstComplexCoord (EuclideanSpace.single 2 1) = 0 := by apply Complex.ext <;> simp [firstComplexCoord_re, firstComplexCoord_im]
theorem firstComplexCoord_single_three : firstComplexCoord (EuclideanSpace.single 3 1) = 0 := by apply Complex.ext <;> simp [firstComplexCoord_re, firstComplexCoord_im]

theorem top_add_one_le_top : (∞ : WithTop ℕ∞) + 1 ≤ ∞ := by simp

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
  [InnerProductSpace ℝ W']

def fourDimSymbol (γ : Fin 2 → W →L[ℝ] W') : Fin 4 → Fin 4 → W →L[ℝ] W' :=
  ![![γ 0, 0, 0, 0], ![γ 1, 0, 0, 0], ![0, 0, γ 0, 0], ![0, 0, 0, γ 0]]
def fourDimSymbolTensor (γ : Fin 2 → W →L[ℝ] W') (i : Fin 4) : W →L[ℝ] CotangentTensor W' := piLpCLM fun j => fourDimSymbol γ i j

theorem inner_fourDimSymbolTensor_add_inner_swap {γ : Fin 2 → W →L[ℝ] W'} (hγ : IsOrthonormalAnticommuting γ) :
    ∀ i j v w, ⟪fourDimSymbolTensor γ i v, fourDimSymbolTensor γ j w⟫ + ⟪fourDimSymbolTensor γ j v, fourDimSymbolTensor γ i w⟫ = if i = j then 2 * ⟪v, w⟫ else 0 := by
  intro i j v w
  have h00 := hγ 0 0 v w
  have h01 := hγ 0 1 v w
  have h11 := hγ 1 1 v w
  simp only [PiLp.inner_apply, fourDimSymbolTensor, piLpCLM_apply, Fin.sum_univ_four]
  simp only [if_true, if_false, Fin.isValue] at h00 h11
  have h01' : ⟪(γ 0) v, (γ 1) w⟫ + ⟪(γ 1) v, (γ 0) w⟫ = 0 := by simpa using h01
  fin_cases i <;> fin_cases j <;> simp [fourDimSymbol] <;> linarith

def inclFirstSlot : W' →L[ℝ] CotangentTensor W' := piLpCLM fun j => (![ContinuousLinearMap.id ℝ W', 0, 0, 0] : Fin 4 → W' →L[ℝ] W') j

theorem norm_inclFirstSlot_apply (v : W') : ‖(inclFirstSlot : W' →L[ℝ] CotangentTensor W') v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2]
  simp [inclFirstSlot, Fin.sum_univ_four]

theorem norm_inclFirstSlot_le_one : ‖(inclFirstSlot : W' →L[ℝ] CotangentTensor W')‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp [norm_inclFirstSlot_apply]

def planarSymbolOp (γ : Fin 2 → W →L[ℝ] W') (f : ℂ → W) (w : ℂ) : W' := ∑ i, γ i (fderiv ℝ f w (coordDirection i))

theorem contDiff_planarSymbolOp (γ : Fin 2 → W →L[ℝ] W') {f : ℂ → W} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (planarSymbolOp γ f) := by
  unfold planarSymbolOp
  refine ContDiff.sum fun i _ => (γ i).contDiff.comp ?_
  exact (hf.fderiv_right top_add_one_le_top).clm_apply contDiff_const

theorem contDiff_comp_affine_firstComplexCoord {f : ℂ → W} (hf : ContDiff ℝ ∞ f) (z : ℂ) (c : ℝ) :
    ContDiff ℝ ∞ (fun x : RealFourSpace => f (z + c • firstComplexCoord x)) :=
  hf.comp (contDiff_const.add ((c • firstComplexCoord).contDiff))

theorem sum_fourDimSymbolTensor_directionalDeriv_eq (γ : Fin 2 → W →L[ℝ] W') {f : ℂ → W} (hf : ContDiff ℝ ∞ f) (z : ℂ) (c : ℝ) (x : RealFourSpace) :
    ∑ i, fourDimSymbolTensor γ i (Frame.flat.directionalDeriv i (fun x => f (z + c • firstComplexCoord x)) x) +
      (0 : RealFourSpace → W →L[ℝ] CotangentTensor W') x (f (z + c • firstComplexCoord x)) = (c • inclFirstSlot) (planarSymbolOp γ f (z + c • firstComplexCoord x)) := by
  have h1 : HasFDerivAt (fun x : RealFourSpace => z + (c • firstComplexCoord) x) (c • firstComplexCoord) x := (c • firstComplexCoord).hasFDerivAt.const_add z
  have hd : HasFDerivAt (fun x => f (z + c • firstComplexCoord x)) ((fderiv ℝ f (z + c • firstComplexCoord x)).comp (c • firstComplexCoord)) x :=
    ((hf.differentiable (by simp)).differentiableAt.hasFDerivAt).comp x h1
  simp only [Frame.directionalDeriv, Frame.basisVector, Frame.flat, hd.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, Pi.zero_apply, ContinuousLinearMap.zero_apply, add_zero,
    Fin.sum_univ_four, ContinuousLinearMap.smul_apply, firstComplexCoord_single_zero, firstComplexCoord_single_one, firstComplexCoord_single_two, firstComplexCoord_single_three,
    ContinuousLinearMap.map_smul, smul_zero, map_zero]
  ext j
  fin_cases j <;> simp [fourDimSymbolTensor, fourDimSymbol, inclFirstSlot, planarSymbolOp, coordDirection, Fin.sum_univ_two, smul_add]
end


section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']

theorem volume_real_closedBall_pos (R : ℝ) (hR : 0 < R) : 0 < volume.real (closedBall (0 : RealTwoSpace) R) := by
  rw [measureReal_def]
  exact ENNReal.toReal_pos (measure_closedBall_pos _ _ hR).ne' measure_closedBall_lt_top.ne

theorem setIntegral_closedBall_nonneg {g : ℂ → ℝ} (hg : ∀ w, 0 ≤ g w) (z : ℂ) (r : ℝ) : 0 ≤ ∫ w in closedBall z r, g w :=
  setIntegral_nonneg measurableSet_closedBall fun w _ => hg w

theorem exists_integral_scaledJetSqNorm_succ_le (γ : Fin 2 → W →L[ℝ] W') (hγ : IsOrthonormalAnticommuting γ) (k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ f : ℂ → W, ContDiff ℝ ∞ f → ∀ (z : ℂ) (c : ℝ), 0 < c →
      ∫ w in closedBall z (c * (1 / 16)), scaledJetSqNorm c (k + 1) f w ≤
        C * ((∫ w in closedBall z (c * (1 / 10)), scaledJetSqNorm c k (fun w => (c • inclFirstSlot) (planarSymbolOp γ f w)) w) +
          ∫ w in closedBall z (c * (1 / 10)), scaledJetSqNorm c k f w) := by
  obtain ⟨C, hC⟩ := (Fact.out : InteriorEllipticEstimate) W (CotangentTensor W') smallCoordBallProduct largeCoordBallProduct Set.univ k Frame.flat (fourDimSymbolTensor γ) 0 compactNesting_smallCoordBallProduct flat_isSmoothOn_univ
    contDiffOn_const (inner_fourDimSymbolTensor_add_inner_swap hγ)
  have hv1 := volume_real_closedBall_pos 1 one_pos
  have hv2 : 0 ≤ volume.real (closedBall (0 : RealTwoSpace) 2) := measureReal_nonneg
  refine ⟨max C 0 * volume.real (closedBall (0 : RealTwoSpace) 2) / volume.real (closedBall (0 : RealTwoSpace) 1),
    by positivity, fun f hf z c hc => ?_⟩
  have h := hC _ (contDiff_comp_affine_firstComplexCoord hf z c).contDiffOn
  have hH : ContDiff ℝ ∞ (fun w => (c • (inclFirstSlot : W' →L[ℝ] CotangentTensor W')) (planarSymbolOp γ f w)) :=
    (c • (inclFirstSlot : W' →L[ℝ] CotangentTensor W')).contDiff.comp (contDiff_planarSymbolOp γ hf)
  have L1 : integralJetNormSq smallCoordBallProduct (k + 1) (fun x => f (z + c • firstComplexCoord x)) = volume.real (closedBall (0 : RealTwoSpace) 1) *
      ((c ^ 2)⁻¹ * ∫ w in closedBall z (c * (1 / 16)), scaledJetSqNorm c (k + 1) f w) := by
    unfold integralJetNormSq
    simp_rw [jetNormSq_comp_affine_firstComplexCoord hf z hc]
    exact setIntegral_coordBallProduct_comp_affine _ z hc (by norm_num) 1
  have L2 : integralJetNormSq largeCoordBallProduct k (fun x => ∑ i, fourDimSymbolTensor γ i (Frame.flat.directionalDeriv i (fun x => f (z + c • firstComplexCoord x)) x) +
      (0 : RealFourSpace → W →L[ℝ] CotangentTensor W') x (f (z + c • firstComplexCoord x))) = volume.real (closedBall (0 : RealTwoSpace) 2) *
      ((c ^ 2)⁻¹ * ∫ w in closedBall z (c * (1 / 10)), scaledJetSqNorm c k (fun w => (c • inclFirstSlot) (planarSymbolOp γ f w)) w) := by
    unfold integralJetNormSq
    simp_rw [sum_fourDimSymbolTensor_directionalDeriv_eq γ hf z c]
    have := jetNormSq_comp_affine_firstComplexCoord hH z hc k
    simp_rw [this]
    exact setIntegral_coordBallProduct_comp_affine _ z hc (by norm_num) 2
  have L3 : integralJetNormSq largeCoordBallProduct k (fun x => f (z + c • firstComplexCoord x)) = volume.real (closedBall (0 : RealTwoSpace) 2) *
      ((c ^ 2)⁻¹ * ∫ w in closedBall z (c * (1 / 10)), scaledJetSqNorm c k f w) := by
    unfold integralJetNormSq
    simp_rw [jetNormSq_comp_affine_firstComplexCoord hf z hc]
    exact setIntegral_coordBallProduct_comp_affine _ z hc (by norm_num) 2
  rw [L1, L2, L3] at h
  set A := ∫ w in closedBall z (c * (1 / 16)), scaledJetSqNorm c (k + 1) f w
  set B1 := ∫ w in closedBall z (c * (1 / 10)), scaledJetSqNorm c k (fun w => (c • inclFirstSlot) (planarSymbolOp γ f w)) w
  set B2 := ∫ w in closedBall z (c * (1 / 10)), scaledJetSqNorm c k f w
  set volB₁ := volume.real (closedBall (0 : RealTwoSpace) 1)
  set volB₂ := volume.real (closedBall (0 : RealTwoSpace) 2)
  have hB1 : 0 ≤ B1 := setIntegral_closedBall_nonneg (fun w => scaledJetSqNorm_nonneg _ _ _ w) _ _
  have hB2 : 0 ≤ B2 := setIntegral_closedBall_nonneg (fun w => scaledJetSqNorm_nonneg _ _ _ w) _ _
  have hc2 : 0 < c ^ 2 := by positivity
  have hX : C * (volB₂ * ((c ^ 2)⁻¹ * B1) + volB₂ * ((c ^ 2)⁻¹ * B2)) ≤
      max C 0 * (volB₂ * ((c ^ 2)⁻¹ * B1) + volB₂ * ((c ^ 2)⁻¹ * B2)) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have key : volB₁ * A ≤ max C 0 * volB₂ * (B1 + B2) := by
    have h2 := h.trans hX
    have e1 : volB₁ * ((c ^ 2)⁻¹ * A) = (volB₁ * A) / c ^ 2 := by field_simp
    have e2 : max C 0 * (volB₂ * ((c ^ 2)⁻¹ * B1) + volB₂ * ((c ^ 2)⁻¹ * B2)) =
        (max C 0 * volB₂ * (B1 + B2)) / c ^ 2 := by field_simp
    rw [e1, e2] at h2
    exact (div_le_div_iff_of_pos_right hc2).mp h2
  rw [div_mul_eq_mul_div, le_div_iff₀ hv1]
  linarith
end

end PlanarSymbolProductCoordinates
end MonopoleEquations
