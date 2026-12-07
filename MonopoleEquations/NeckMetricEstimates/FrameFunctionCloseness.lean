import MonopoleEquations.NeckMetricEstimates.UniformDerivBoundsClosePairs
open scoped Quaternion ContDiff Topology
open Set Filter
noncomputable section
namespace MonopoleEquations
namespace FrameFunctionCloseness

section
variable {ι : Type} (x : ι → RealFourSpace) (w : ι → ℝ) (e e' : ι → Frame) (f f' : ι → RealFourSpace → ℝ)

abbrev IsCloseBoundedFunctional (k : ℕ) {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (G : Frame → (RealFourSpace → ℝ) → RealFourSpace → A) : Prop :=
  IsCloseBoundedPair k (fun i => ({x i} : Set RealFourSpace)) w (fun i => G (e i) (f i)) (fun i => G (e' i) (f' i))

structure FrameFunctionCloseness : Prop where
  weight_nonneg : ∀ i, 0 ≤ w i
  frame_close : IsCloseBoundedFunctional x w e e' f f' 2 (fun e _ => e)
  function_close : IsCloseBoundedFunctional x w e e' f f' 2 (fun _ f => f)
  coframe_close : IsCloseBoundedFunctional x w e e' f f' 2 (fun e _ => e.coframe)

variable {x w e e' f f'} [Fact UniformDerivBoundsClosedUnderAlgebra]

abbrev evalCLM : RealFourSpace →L[ℝ] (RealFourSpace →L[ℝ] RealFourSpace) →L[ℝ] RealFourSpace := ContinuousLinearMap.apply ℝ RealFourSpace

def imIComponentCLM : ℍ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (QuaternionAlgebra.imIₗ (-1 : ℝ) 0 (-1))

@[simp] theorem imIComponentCLM_apply (q : ℍ) : imIComponentCLM q = q.imI := rfl

theorem isCloseBoundedFunctional_basisVector (H : FrameFunctionCloseness x w e e' f f') (a : Fin 4) :
    IsCloseBoundedFunctional x w e e' f f' 2 (fun e _ => e.basisVector a) :=
  isCloseBoundedPair_clm_apply (ContinuousLinearMap.apply ℝ RealFourSpace (EuclideanSpace.single a (1 : ℝ))) H.frame_close

theorem isCloseBoundedFunctional_vectorFieldBracket_basisVector (H : FrameFunctionCloseness x w e e' f f') (a b : Fin 4) :
    IsCloseBoundedFunctional x w e e' f f' 1 (fun e _ y => VectorField.lieBracket ℝ (e.basisVector a) (e.basisVector b) y) :=
  isCloseBoundedPair_sub (isCloseBoundedPair_bilinear_apply evalCLM (isCloseBoundedPair_mono (isCloseBoundedFunctional_basisVector H a) (by norm_num)) (isCloseBoundedPair_fderiv (isCloseBoundedFunctional_basisVector H b)))
    (isCloseBoundedPair_bilinear_apply evalCLM (isCloseBoundedPair_mono (isCloseBoundedFunctional_basisVector H b) (by norm_num)) (isCloseBoundedPair_fderiv (isCloseBoundedFunctional_basisVector H a)))

theorem isCloseBoundedFunctional_structureCoeff (H : FrameFunctionCloseness x w e e' f f') (a b m : Fin 4) :
    IsCloseBoundedFunctional x w e e' f f' 1 (fun e _ y => e.structureCoeff a b m y) :=
  isCloseBoundedPair_clm_apply (EuclideanSpace.proj m) (isCloseBoundedPair_bilinear_apply evalCLM (isCloseBoundedFunctional_vectorFieldBracket_basisVector H a b) (isCloseBoundedPair_mono H.coframe_close (by norm_num)))

theorem isCloseBoundedFunctional_connectionCoeff (H : FrameFunctionCloseness x w e e' f f') (a b m : Fin 4) :
    IsCloseBoundedFunctional x w e e' f f' 1 (fun e _ y => e.connectionCoeff a b m y) :=
  isCloseBoundedPair_congr (isCloseBoundedPair_clm_apply ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
      (isCloseBoundedPair_sub (isCloseBoundedPair_sub (isCloseBoundedFunctional_structureCoeff H a b m) (isCloseBoundedFunctional_structureCoeff H a m b)) (isCloseBoundedFunctional_structureCoeff H b m a)))
    (fun _ _ => by simp [Frame.connectionCoeff]; ring) (fun _ _ => by simp [Frame.connectionCoeff]; ring)

theorem isCloseBoundedFunctional_selfDualConnectionForm (H : FrameFunctionCloseness x w e e' f f') (a : Fin 4) :
    IsCloseBoundedFunctional x w e e' f f' 1 (fun e _ y => e.selfDualConnectionForm y a) :=
  isCloseBoundedPair_sum H.weight_nonneg _ _ (fun j => isCloseBoundedPair_sum H.weight_nonneg _ _ (fun m =>
    isCloseBoundedPair_congr (isCloseBoundedPair_clm_apply ((ContinuousLinearMap.id ℝ ℝ).smulRight ((1 / 4 : ℝ) • (quaternionBasis m * star (quaternionBasis j))))
      (isCloseBoundedFunctional_connectionCoeff H a j m))
      (fun _ _ => by simp [smul_smul]; ring_nf) (fun _ _ => by simp [smul_smul]; ring_nf)))

theorem isCloseBoundedFunctional_connectionFormICoeff (H : FrameFunctionCloseness x w e e' f f') : IsCloseBoundedFunctional x w e e' f f' 1 (fun e _ y => e.connectionFormICoeff y) :=
  isCloseBoundedPair_toLp H.weight_nonneg _ _ (fun a => isCloseBoundedPair_clm_apply imIComponentCLM (isCloseBoundedFunctional_selfDualConnectionForm H a))

theorem isCloseBoundedFunctional_connectionFormJKPart (H : FrameFunctionCloseness x w e e' f f') : IsCloseBoundedFunctional x w e e' f f' 1 (fun e _ y => e.connectionFormJKPart y) :=
  isCloseBoundedPair_toLp H.weight_nonneg _ _ (fun a => isCloseBoundedPair_sub (isCloseBoundedFunctional_selfDualConnectionForm H a)
    (isCloseBoundedPair_clm_apply ((ContinuousLinearMap.id ℝ ℝ).smulRight (imaginaryUnits 0)) (isCloseBoundedPair_clm_apply imIComponentCLM (isCloseBoundedFunctional_selfDualConnectionForm H a))))

theorem isCloseBoundedFunctional_toLp (H : FrameFunctionCloseness x w e e' f f') {k n : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (G : Fin n → Frame → (RealFourSpace → ℝ) → RealFourSpace → W) (h : ∀ a, IsCloseBoundedFunctional x w e e' f f' k (G a)) :
    IsCloseBoundedFunctional x w e e' f f' k
      (fun e f y => (WithLp.toLp 2 (fun a => G a e f y) : PiLp 2 (fun _ : Fin n => W))) :=
  isCloseBoundedPair_toLp H.weight_nonneg _ _ h

theorem isCloseBoundedFunctional_sum (H : FrameFunctionCloseness x w e e' f f') {k n : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (G : Fin n → Frame → (RealFourSpace → ℝ) → RealFourSpace → W) (h : ∀ a, IsCloseBoundedFunctional x w e e' f f' k (G a)) :
    IsCloseBoundedFunctional x w e e' f f' k (fun e f y => ∑ a, G a e f y) :=
  isCloseBoundedPair_sum H.weight_nonneg _ _ h

theorem isCloseBoundedFunctional_sub {k : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (G G' : Frame → (RealFourSpace → ℝ) → RealFourSpace → W) (h : IsCloseBoundedFunctional x w e e' f f' k G) (h' : IsCloseBoundedFunctional x w e e' f f' k G') :
    IsCloseBoundedFunctional x w e e' f f' k (fun e f y => G e f y - G' e f y) :=
  isCloseBoundedPair_sub h h'

theorem isCloseBoundedFunctional_fderiv (H : FrameFunctionCloseness x w e e' f f') : IsCloseBoundedFunctional x w e e' f f' 1 (fun _ f => fderiv ℝ f) :=
  isCloseBoundedPair_fderiv H.function_close

theorem isCloseBoundedFunctional_fderiv_basisVector (H : FrameFunctionCloseness x w e e' f f') (a : Fin 4) :
    IsCloseBoundedFunctional x w e e' f f' 1 (fun e f y => fderiv ℝ f y (e.basisVector a y)) :=
  have h := isCloseBoundedPair_bilinear_apply (ContinuousLinearMap.apply ℝ ℝ : RealFourSpace →L[ℝ] (RealFourSpace →L[ℝ] ℝ) →L[ℝ] ℝ) (isCloseBoundedPair_mono (k' := 1) (isCloseBoundedFunctional_basisVector H a) (by norm_num)) (isCloseBoundedFunctional_fderiv H)
  isCloseBoundedPair_congr h (fun _ _ => rfl) (fun _ _ => rfl)

theorem isCloseBoundedFunctional_covariantDeriv_zero (H : FrameFunctionCloseness x w e e' f f') :
    IsCloseBoundedFunctional x w e e' f f' 1 (fun e f y => covariantDeriv e (0 : Connection ℝ) f y) :=
  isCloseBoundedPair_congr (isCloseBoundedFunctional_toLp H _ (isCloseBoundedFunctional_fderiv_basisVector H))
    (fun _ _ => by ext a; simp [covariantDeriv, covariantDerivAlong, Frame.directionalDeriv]) (fun _ _ => by ext a; simp [covariantDeriv, covariantDerivAlong, Frame.directionalDeriv])

theorem isCloseBoundedFunctional_scaledComplexGradient (H : FrameFunctionCloseness x w e e' f f') :
    IsCloseBoundedFunctional x w e e' f f' 1 (fun e f y => e.scaledComplexGradient (1 / 4) f y) :=
  isCloseBoundedPair_congr (isCloseBoundedPair_clm_apply ((-(1 / 4 : ℝ)) • leftRightMulCLM (imaginaryUnits 0) 1) (isCloseBoundedFunctional_covariantDeriv_zero H))
    (fun _ _ => by simp [Frame.scaledComplexGradient, complexStructure]) (fun _ _ => by simp [Frame.scaledComplexGradient, complexStructure])

theorem covariantDeriv_cotangentTensor_eq_sum_connectionCoeff (e : Frame) (u : RealFourSpace → RealFourSpace) (y : RealFourSpace) :
    covariantDeriv e (Connection.cotangentTensor 0 e) u y = WithLp.toLp 2 (fun a => (WithLp.toLp 2 (fun b =>
      fderiv ℝ u y (e.basisVector a y) b - ∑ m, e.connectionCoeff a b m y * u y m) : RealFourSpace)) := by
  ext a b
  simp [covariantDeriv, covariantDerivAlong, Frame.directionalDeriv, Connection.cotangentTensor, sub_eq_add_neg]

theorem isCloseBoundedFunctional_covariantDeriv_cotangentTensor (H : FrameFunctionCloseness x w e e' f f') (U : Frame → (RealFourSpace → ℝ) → RealFourSpace → RealFourSpace)
    (hU : IsCloseBoundedFunctional x w e e' f f' 1 U) :
    IsCloseBoundedFunctional x w e e' f f' 0 (fun e f y => covariantDeriv e (Connection.cotangentTensor 0 e) (U e f) y) := by
  have h1 : ∀ a b : Fin 4, IsCloseBoundedFunctional x w e e' f f' 0 (fun e f y => fderiv ℝ (U e f) y (e.basisVector a y) b) :=
    fun a b => isCloseBoundedPair_clm_apply (EuclideanSpace.proj b) (isCloseBoundedPair_bilinear_apply evalCLM (isCloseBoundedPair_mono (k' := 0) (isCloseBoundedFunctional_basisVector H a)
      (by norm_num)) (isCloseBoundedPair_fderiv hU))
  have h2 : ∀ a b m : Fin 4, IsCloseBoundedFunctional x w e e' f f' 0 (fun e f y => e.connectionCoeff a b m y * U e f y m) :=
    fun a b m => isCloseBoundedPair_bilinear_apply (ContinuousLinearMap.mul ℝ ℝ) (isCloseBoundedPair_mono (k' := 0) (isCloseBoundedFunctional_connectionCoeff H a b m)
      (by norm_num)) (isCloseBoundedPair_clm_apply (EuclideanSpace.proj m) (isCloseBoundedPair_mono (k' := 0) hU (by norm_num)))
  have h3 := isCloseBoundedFunctional_toLp H _ (fun a => isCloseBoundedFunctional_toLp H _ (fun b => isCloseBoundedFunctional_sub _ _ (h1 a b) (isCloseBoundedFunctional_sum H _ (h2 a b))))
  exact isCloseBoundedPair_congr h3 (fun _ _ => covariantDeriv_cotangentTensor_eq_sum_connectionCoeff _ _ _) (fun _ _ => covariantDeriv_cotangentTensor_eq_sum_connectionCoeff _ _ _)

theorem isCloseBoundedFunctional_connectionFormICoeff_add (H : FrameFunctionCloseness x w e e' f f') :
    IsCloseBoundedFunctional x w e e' f f' 1 (fun e f y => e.connectionFormICoeff y + e.scaledComplexGradient (1 / 4) f y) :=
  isCloseBoundedPair_add (isCloseBoundedFunctional_connectionFormICoeff H) (isCloseBoundedFunctional_scaledComplexGradient H)

theorem isCloseBoundedFunctional_twistSelfDualCurvature (H : FrameFunctionCloseness x w e e' f f') :
    IsCloseBoundedFunctional x w e e' f f' 0 (fun e f y => e.twistSelfDualCurvature (e.scaledComplexGradient (1 / 4) f) y) :=
  isCloseBoundedPair_congr (isCloseBoundedPair_clm_apply (selfDualComponents ℝ ∘L antisymmetrize ℝ) (isCloseBoundedFunctional_covariantDeriv_cotangentTensor H _ (isCloseBoundedFunctional_connectionFormICoeff_add H))) (fun _ _ => rfl) (fun _ _ => rfl)

theorem isCloseBoundedFunctional_twistAntiSelfDualCurvature (H : FrameFunctionCloseness x w e e' f f') :
    IsCloseBoundedFunctional x w e e' f f' 0 (fun e f y => e.twistAntiSelfDualCurvature (e.scaledComplexGradient (1 / 4) f) y) :=
  isCloseBoundedPair_congr (isCloseBoundedPair_clm_apply (antiSelfDualComponents ℝ ∘L antisymmetrize ℝ) (isCloseBoundedFunctional_covariantDeriv_cotangentTensor H _ (isCloseBoundedFunctional_connectionFormICoeff_add H))) (fun _ _ => rfl) (fun _ _ => rfl)

end
end FrameFunctionCloseness
end MonopoleEquations
