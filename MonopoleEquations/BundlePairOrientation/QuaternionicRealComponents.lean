import MonopoleEquations.BundlePairOrientation.OrientationSignProperties
import MonopoleEquations.GaugeRepresentations.QuaternionCoordinates
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
namespace QuaternionicVectorRealSplitting

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem leftMul_apply (p : ℍ) (v : QuaternionInnerProductSpace ι) (i : ι) : QuaternionInnerProductSpace.leftMul p v i = p * v i := rfl
theorem realMatrixAction_apply (L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) (v : QuaternionInnerProductSpace ι) (i : ι) :
    QuaternionInnerProductSpace.realMatrixAction L v i = ∑ j, v j * (L (EuclideanSpace.single j 1) i : ℍ) := rfl

theorem apply_eq_sum_mul_apply_single (L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) (w : EuclideanSpace ℝ ι) (l : ι) :
    L w l = ∑ j, w j * L (EuclideanSpace.single j 1) l := by
  conv_lhs => rw [← (EuclideanSpace.basisFun ι ℝ).sum_repr w]
  simp [map_sum]

theorem quaternion_re_sum {α : Type} (s : Finset α) (f : α → ℍ) : (∑ x ∈ s, f x).re = ∑ x ∈ s, (f x).re := by
  induction s using Finset.cons_induction <;> simp [*]
theorem quaternion_imI_sum {α : Type} (s : Finset α) (f : α → ℍ) : (∑ x ∈ s, f x).imI = ∑ x ∈ s, (f x).imI := by
  induction s using Finset.cons_induction <;> simp [*]
theorem quaternion_imJ_sum {α : Type} (s : Finset α) (f : α → ℍ) : (∑ x ∈ s, f x).imJ = ∑ x ∈ s, (f x).imJ := by
  induction s using Finset.cons_induction <;> simp [*]
theorem quaternion_imK_sum {α : Type} (s : Finset α) (f : α → ℍ) : (∑ x ∈ s, f x).imK = ∑ x ∈ s, (f x).imK := by
  induction s using Finset.cons_induction <;> simp [*]

theorem realMatrixAction_apply_re (L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) (v : QuaternionInnerProductSpace ι) (i : ι) :
    (QuaternionInnerProductSpace.realMatrixAction L v i).re = ∑ j, (v j).re * L (EuclideanSpace.single j 1) i := by
  simp [realMatrixAction_apply, quaternion_re_sum]

theorem imCoords_realMatrixAction_apply (L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) (v : QuaternionInnerProductSpace ι) (i : ι) (a : Fin 3) :
    imCoords (QuaternionInnerProductSpace.realMatrixAction L v i) a = ∑ j, imCoords (v j) a * L (EuclideanSpace.single j 1) i := by
  fin_cases a <;> simp [realMatrixAction_apply, imCoords, quaternion_imI_sum, quaternion_imJ_sum, quaternion_imK_sum]

theorem quaternionCoords_star_realMatrixAction_apply (L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) (v : QuaternionInnerProductSpace ι) (i : ι) (m : Fin 4) :
    quaternionCoords (star (QuaternionInnerProductSpace.realMatrixAction L v i)) m = ∑ j, quaternionCoords (star (v j)) m * L (EuclideanSpace.single j 1) i := by
  simp only [realMatrixAction_apply, star_sum]
  fin_cases m <;> simp [quaternionCoords, quaternion_re_sum, quaternion_imI_sum, quaternion_imJ_sum, quaternion_imK_sum, mul_comm]

theorem re_mul_mul_star_of_mul_star_eq_one (p w : ℍ) (hp : p * star p = 1) : (p * w * star p).re = w.re := by
  have h := congrArg (fun q : ℍ => q.re) hp
  simp at h
  simp
  ring_nf
  ring_nf at h
  linear_combination w.re * h

theorem imCoords_mul_mul_star (p w : ℍ) (a : Fin 3) : imCoords (p * w * star p) a = ∑ b, conjImMatrix p a b * imCoords w b := by
  fin_cases a <;> simp [conjImMatrix, imCoords, imaginaryUnits, Fin.sum_univ_three] <;> ring

theorem quaternionCoords_mul_mul_star (p q y : ℍ) (m : Fin 4) : quaternionCoords (p * y * star q) m = ∑ j, leftRightMulMatrix (star p) (star q) j m * quaternionCoords y j := by
  fin_cases m <;> simp [leftRightMulMatrix, quaternionCoords, quaternionBasis, Fin.sum_univ_four] <;> ring_nf

theorem neg_quaternionCoords_star_mul_quaternionBasis (v : ℍ) (m j : Fin 4) : -quaternionCoords (star v * quaternionBasis m) j =
    -(if m = j then v.re else 0) + ∑ a, quaternionCoords (imaginaryUnits a * quaternionBasis m) j * imCoords v a := by
  fin_cases m <;> fin_cases j <;> simp [quaternionCoords, quaternionBasis, imaginaryUnits, imCoords, Fin.sum_univ_three]

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W'] [InnerProductSpace ℝ W']
@[simp] theorem orthogonalSumFst_apply (w : OrthogonalSum W W') : orthogonalSumFst W W' w = w.fst := rfl
@[simp] theorem orthogonalSumSnd_apply (w : OrthogonalSum W W') : orthogonalSumSnd W W' w = w.snd := rfl
theorem orthogonalSum_ext {x y : OrthogonalSum W W'} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y := by
  rw [WithLp.ext_iff]; exact Prod.ext h1 h2
end

section
variable (ι)
def realImagComponents : QuaternionInnerProductSpace ι →L[ℝ] OrthogonalSum (EuclideanSpace ℝ ι) (SelfDualTensor (EuclideanSpace ℝ ι)) :=
  orthogonalSumProd (piLpCLM fun i => innerSL ℝ (quaternionBasis 0) ∘L piLpProj ℍ i) (piLpCLM fun a => piLpCLM fun i => innerSL ℝ (imaginaryUnits a) ∘L piLpProj ℍ i)
def negStarComponents : QuaternionInnerProductSpace ι →L[ℝ] CotangentTensor (EuclideanSpace ℝ ι) :=
  piLpCLM fun m => piLpCLM fun l => -(innerSL ℝ (star (quaternionBasis m)) ∘L piLpProj ℍ l)
def ofRealImagComponents : OrthogonalSum (EuclideanSpace ℝ ι) (SelfDualTensor (EuclideanSpace ℝ ι)) →L[ℝ] QuaternionInnerProductSpace ι :=
  piLpCLM fun i => (piLpProj ℝ i ∘L orthogonalSumFst _ _).smulRight (1 : ℍ) +
    ∑ a, (piLpProj ℝ i ∘L piLpProj _ a ∘L orthogonalSumSnd _ _).smulRight (imaginaryUnits a)
def ofNegStarComponents : CotangentTensor (EuclideanSpace ℝ ι) →L[ℝ] QuaternionInnerProductSpace ι :=
  piLpCLM fun l => -∑ m, (piLpProj ℝ l ∘L piLpProj _ m).smulRight (star (quaternionBasis m))
end

theorem realImagComponents_fst (v : QuaternionInnerProductSpace ι) (i : ι) : (realImagComponents ι v).fst i = (v i).re := by
  simp [realImagComponents, orthogonalSumProd, quaternion_inner_eq_coords, quaternionBasis]
theorem realImagComponents_snd (v : QuaternionInnerProductSpace ι) (a : Fin 3) (i : ι) : (realImagComponents ι v).snd a i = imCoords (v i) a := by
  fin_cases a <;> simp [realImagComponents, orthogonalSumProd, quaternion_inner_eq_coords, imaginaryUnits, imCoords]
theorem negStarComponents_apply (v : QuaternionInnerProductSpace ι) (m : Fin 4) (l : ι) : negStarComponents ι v m l = -quaternionCoords (star (v l)) m := by
  fin_cases m <;> simp [negStarComponents, quaternion_inner_eq_coords, quaternionBasis, quaternionCoords]
theorem ofRealImagComponents_apply (b : OrthogonalSum (EuclideanSpace ℝ ι) (SelfDualTensor (EuclideanSpace ℝ ι))) (i : ι) :
    ofRealImagComponents ι b i = b.fst i • (1 : ℍ) + ∑ a, b.snd a i • imaginaryUnits a := by
  simp [ofRealImagComponents]
theorem ofNegStarComponents_apply (w : CotangentTensor (EuclideanSpace ℝ ι)) (l : ι) :
    ofNegStarComponents ι w l = -∑ m, w m l • star (quaternionBasis m) := by
  simp [ofNegStarComponents]

theorem ofRealImagComponents_realImagComponents (v : QuaternionInnerProductSpace ι) : ofRealImagComponents ι (realImagComponents ι v) = v := by
  ext1 i
  rw [ofRealImagComponents_apply]
  simp only [realImagComponents_fst, realImagComponents_snd]
  ext <;> simp [imCoords, imaginaryUnits, Fin.sum_univ_three]
theorem realImagComponents_ofRealImagComponents (b : OrthogonalSum (EuclideanSpace ℝ ι) (SelfDualTensor (EuclideanSpace ℝ ι))) : realImagComponents ι (ofRealImagComponents ι b) = b := by
  have h1 : (realImagComponents ι (ofRealImagComponents ι b)).fst = b.fst := by
    ext i; rw [realImagComponents_fst, ofRealImagComponents_apply]; simp [imaginaryUnits, Fin.sum_univ_three]
  have h2 : (realImagComponents ι (ofRealImagComponents ι b)).snd = b.snd := by
    ext a i; rw [realImagComponents_snd, ofRealImagComponents_apply]; fin_cases a <;> simp [imCoords, imaginaryUnits, Fin.sum_univ_three]
  exact orthogonalSum_ext h1 h2
theorem ofNegStarComponents_negStarComponents (v : QuaternionInnerProductSpace ι) : ofNegStarComponents ι (negStarComponents ι v) = v := by
  ext1 l
  rw [ofNegStarComponents_apply]
  simp only [negStarComponents_apply]
  ext <;> simp [quaternionCoords, quaternionBasis, Fin.sum_univ_four]
theorem negStarComponents_ofNegStarComponents (w : CotangentTensor (EuclideanSpace ℝ ι)) : negStarComponents ι (ofNegStarComponents ι w) = w := by
  ext m l
  rw [negStarComponents_apply, ofNegStarComponents_apply]
  fin_cases m <;> simp [quaternionCoords, quaternionBasis, Fin.sum_univ_four]

end QuaternionicVectorRealSplitting
end MonopoleEquations
