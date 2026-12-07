import FourManifoldQuotient.TubeShearCutoffs.FaceRetraction

noncomputable section
namespace FourManifoldQuotient
namespace FaceRetraction

section
variable {k : Parameters} {D : TubeFace}

lemma faceListRetraction_nil (x : ℝ × ComplexTwoSpace) : faceListRetraction k [] x = x.2 := rfl
lemma faceListRetraction_cons (L : List TubeFace) (x : ℝ × ComplexTwoSpace) : faceListRetraction k (D :: L) x = faceRetraction k D (x.1, faceListRetraction k L x) := rfl

end

end FaceRetraction
end FourManifoldQuotient
