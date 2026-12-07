import MonopoleEquations.GaugeRepresentations.UnitChargeBlocks
noncomputable section
namespace MonopoleEquations
namespace PhaseRotationLinearMaps

def complexMulLeft (w : ℂ) : ℂ →ₗ[ℝ] ℂ := LinearMap.mulLeft ℝ w

def complexMulLeftConj (w : ℂ) : ℂ →ₗ[ℝ] ℂ := LinearMap.mulLeft ℝ w ∘ₗ Complex.conjAe.toLinearMap

def smulProdMulLeft (c : ℝ) (w : ℂ) : RealFourComplexThree →ₗ[ℝ] RealFourComplexThree :=
  LinearMap.prodMap (c • LinearMap.id) (LinearMap.pi fun k => complexMulLeft w ∘ₗ LinearMap.proj k)

def smulProdMulLeftConj (c : ℝ) (w : ℂ) : RealFourComplexThree →ₗ[ℝ] RealFourComplexThree :=
  LinearMap.prodMap (c • LinearMap.id) (LinearMap.pi fun k => complexMulLeftConj w ∘ₗ LinearMap.proj k)

def prodNegSnd : MatrixThreeProdReal →ₗ[ℝ] MatrixThreeProdReal := LinearMap.prodMap LinearMap.id (-LinearMap.id)

theorem smulProdMulLeft_apply (c : ℝ) (w : ℂ) (q : RealFourComplexThree) :
    smulProdMulLeft c w q = (fun m => c * q.1 m, fun k => w * q.2 k) := rfl

theorem smulProdMulLeftConj_apply (c : ℝ) (w : ℂ) (q : RealFourComplexThree) :
    smulProdMulLeftConj c w q = (fun m => c * q.1 m, fun k => w * star (q.2 k)) := rfl

theorem prodNegSnd_apply (y : MatrixThreeProdReal) : prodNegSnd y = (y.1, -y.2) := rfl

end PhaseRotationLinearMaps
end MonopoleEquations
