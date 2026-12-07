import MonopoleEquations.BubblingCompactness.RadialGaugeCorrection
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace RadialGaugeCorrection
variable {r s : ℕ}

section
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem fderiv_component_apply {b : RealFourSpace → CotangentTensor W} {x : RealFourSpace} (hb : DifferentiableAt ℝ b x) (j : Fin 4) (v : RealFourSpace) :
    fderiv ℝ (fun y => b y j) x v = fderiv ℝ b x v j := by
  have : fderiv ℝ (fun y => b y j) x = (piLpProj W j).comp (fderiv ℝ b x) :=
    ((piLpProj W j).hasFDerivAt.comp x hb.hasFDerivAt).fderiv
  rw [this]; rfl

theorem covariantDeriv_cotangentTensor_flat_apply (Γ : Connection W) {b : RealFourSpace → CotangentTensor W} {x : RealFourSpace} (hb : DifferentiableAt ℝ b x) (i j : Fin 4) :
    covariantDeriv Frame.flat (Γ.cotangentTensor Frame.flat) b x i j = covariantDerivAlong Frame.flat Γ i (fun y => b y j) x := by
  simp [covariantDeriv, covariantDerivAlong_flat, Connection.cotangentTensor, fderiv_component_apply hb]
  all_goals first
    | (simp [Frame.connectionCoeff, Frame.structureCoeff, VectorField.lieBracket, Frame.flat]; done)
    | (simp [Frame.connectionCoeff, Frame.structureCoeff, VectorField.lieBracket, Frame.flat, fderiv_const]; done)
    | (have hv : ∀ a, Frame.flat.vec a = fun _ => EuclideanSpace.single a 1 := fun _ => rfl
       simp [Frame.connectionCoeff, Frame.structureCoeff, VectorField.lieBracket, hv]; done)
    | (unfold Frame.connectionCoeff Frame.structureCoeff; simp [VectorField.lieBracket, Frame.flat]; done)
    | (simp [Frame.connectionCoeff, Frame.structureCoeff, VectorField.lieBracket, Frame.flat, Frame.basisVector]; done)
    | (simp [Frame.connectionCoeff, Frame.structureCoeff, VectorField.lieBracket, Frame.flat, Frame.basisVector, fderiv_const]; done)
    | (unfold Frame.connectionCoeff Frame.structureCoeff; simp [VectorField.lieBracket, Frame.flat, fderiv_const]; rfl)

def antisymmetricCovariantDeriv (Γ : Connection W) (b : RealFourSpace → CotangentTensor W) (x : RealFourSpace) : CotangentTensor (CotangentTensor W) :=
  WithLp.toLp 2 fun i => WithLp.toLp 2 fun j =>
    covariantDerivAlong Frame.flat Γ i (fun y => b y j) x - covariantDerivAlong Frame.flat Γ j (fun y => b y i) x

theorem antisymmetricCovariantDeriv_apply (Γ : Connection W) (b : RealFourSpace → CotangentTensor W) (x : RealFourSpace) (i j : Fin 4) :
    antisymmetricCovariantDeriv Γ b x i j = covariantDerivAlong Frame.flat Γ i (fun y => b y j) x - covariantDerivAlong Frame.flat Γ j (fun y => b y i) x := rfl

theorem antisymmetrize_covariantDeriv_flat (Γ : Connection W) {b : RealFourSpace → CotangentTensor W} {x : RealFourSpace} (hb : DifferentiableAt ℝ b x) :
    antisymmetrize W (covariantDeriv Frame.flat (Γ.cotangentTensor Frame.flat) b x) = antisymmetricCovariantDeriv Γ b x := by
  refine PiLp.ext fun i => PiLp.ext fun j => ?_
  have h1 := covariantDeriv_cotangentTensor_flat_apply Γ hb i j
  have h2 := covariantDeriv_cotangentTensor_flat_apply Γ hb j i
  simp only [covariantDeriv, PiLp.toLp_apply] at h1 h2
  simp [antisymmetrize, cotangentTensorEntry, antisymmetricCovariantDeriv_apply, h1, h2]

theorem antisymmetricCovariantDeriv_swap (Γ : Connection W) (b : RealFourSpace → CotangentTensor W) (x : RealFourSpace) (i j : Fin 4) :
    antisymmetricCovariantDeriv Γ b x j i = -antisymmetricCovariantDeriv Γ b x i j := by
  simp [antisymmetricCovariantDeriv_apply]

theorem selfDualPart_map {W' : Type} [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] (L : W →L[ℝ] W')
    (F : CotangentTensor (CotangentTensor W)) (F' : CotangentTensor (CotangentTensor W')) (hF : ∀ i j, F' i j = L (F i j)) (a : Fin 3) :
    selfDualComponents W' F' a = L (selfDualComponents W F a) := by
  fin_cases a <;> simp [selfDualComponents, cotangentTensorEntry, hF]

theorem antiSelfDualInclusion_apply (β : SelfDualTensor W) (i m : Fin 4) :
    antiSelfDualInclusion W β i m = ∑ a, (imCoords (star (quaternionBasis i) * quaternionBasis m) a / 2) • β a := by
  simp [antiSelfDualInclusion]

end

theorem sum_smul_imCoords_eq_leftRightMulMatrix (v : RealFourSpace) (m : Fin 4) (a : Fin 3) :
    ∑ i, v i * (imCoords (star (quaternionBasis i) * quaternionBasis m) a / 2) = leftRightMulMatrix (toQuaternion v) 1 m a.succ / 2 := by
  fin_cases m <;> fin_cases a <;>
    simp [imCoords, quaternionCoords, quaternionBasis, imaginaryUnits, leftRightMulMatrix, toQuaternion, Fin.sum_univ_four, Quaternion.re_mul, Quaternion.imI_mul,
      Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring

theorem sum_smul_antiSelfDualInclusion_eq {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (v : RealFourSpace) (β : SelfDualTensor W)
    (m : Fin 4) : ∑ i, v i • antiSelfDualInclusion W β i m = ∑ a, (leftRightMulMatrix (toQuaternion v) 1 m a.succ / 2) • β a := by
  simp only [antiSelfDualInclusion_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_smul, sum_smul_imCoords_eq_leftRightMulMatrix]

end RadialGaugeCorrection
end MonopoleEquations
