import MonopoleEquations.GaugeRepresentations.ComplexCoordsRepresentationAction
import MonopoleEquations.GaugeRepresentations.ComplexCoordinateMatrices
import MonopoleEquations.GaugeRepresentations.QuaternionCoordinates
import MonopoleEquations.GaugeRepresentations.ComplexCoordsRightMultiplication
open scoped Quaternion RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
open ComplexCoordsAction

theorem complexCoordsEquivarianceIdentities_holds : ComplexCoordsEquivarianceIdentities :=
  ⟨complexCoords_mul_star, rightMulStarMatrix_mul, fun g => ⟨rightMulStarMatrix_star g, det_rightMulStarMatrix g⟩, fun c => ⟨complexCoords_imaginaryUnits_zero_mul c, complexCoords_imaginaryUnits_one_mul c⟩, complexSymmetricMoment_mulVec_rightMulStarMatrix, dotProduct_complexSymmetricMoment, exists_eq_complexSymmetricMoment_of_dotProduct_self_eq_zero, trifundamentalTensor_rightMatrixAction,
    fun g₁ g₂ z R a k => ⟨bifundamentalPositiveCharge_rightMatrixAction g₁ g₂ z R a k, bifundamentalNegativeCharge_rightMatrixAction g₁ g₂ z R a k⟩⟩

instance instFactComplexCoordsEquivarianceIdentities : Fact ComplexCoordsEquivarianceIdentities := ⟨complexCoordsEquivarianceIdentities_holds⟩

end MonopoleEquations
