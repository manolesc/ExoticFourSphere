import MonopoleEquations.ThickenedFiniteIndexSystems.FiniteRankLimitClosure
noncomputable section
namespace MonopoleEquations
namespace OrientationActionSign

variable {m n k : ℕ} {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

def prodProdEquivProdAdd (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (m k : ℕ) :
    ((E × RealCoordinateSpace m) × RealCoordinateSpace k) ≃L[ℝ] (E × RealCoordinateSpace (m + k)) :=
  (ContinuousLinearEquiv.prodAssoc ℝ E (RealCoordinateSpace m) (RealCoordinateSpace k)).trans
    ((ContinuousLinearEquiv.refl ℝ E).prodCongr EuclideanSpace.finAddEquivProd.symm)

lemma prodAssoc_symm_apply (A B C : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
    [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C] (x : A) (y : B) (z : C) :
    (ContinuousLinearEquiv.prodAssoc ℝ A B C).symm (x, (y, z)) = ((x, y), z) := rfl

lemma finAddEquivProd_symm_zero (n k : ℕ) :
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := k)).symm (0, 0) = 0 := by
  rw [Prod.mk_zero_zero]; exact map_zero _

lemma prodProdEquivProdAdd_apply (p : (E × RealCoordinateSpace m) × RealCoordinateSpace k) :
    prodProdEquivProdAdd E m k p = (p.1.1, EuclideanSpace.finAddEquivProd.symm (p.1.2, p.2)) := rfl

lemma prodProdEquivProdAdd_symm_apply (p : E × RealCoordinateSpace (m + k)) :
    (prodProdEquivProdAdd E m k).symm p = ((p.1, (EuclideanSpace.finAddEquivProd p.2).1),
      (EuclideanSpace.finAddEquivProd p.2).2) := rfl

def relativeSignConjugateProdRefl (a : E ≃L[ℝ] E) (b : F ≃L[ℝ] F) {m n : ℕ} (T : (E × RealCoordinateSpace m) →L[ℝ] (F × RealCoordinateSpace n)) : ℤ :=
  relativeSign T (conjugate (a.prodCongr (.refl ℝ _)) (b.prodCongr (.refl ℝ _)) T)

lemma conjugate_prodProdEquivProdAdd_stabilization (B : E →L[ℝ] F) (m n k : ℕ) :
    conjugate (prodProdEquivProdAdd E m k) (prodProdEquivProdAdd F n k) ((stabilization B m n).prodMap (0 : RealCoordinateSpace k →L[ℝ] RealCoordinateSpace k)) =
      stabilization B (m + k) (n + k) := by
  refine ContinuousLinearMap.ext fun p => ?_
  simp only [conjugate, stabilization, ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe,
    Function.comp_apply, prodProdEquivProdAdd_symm_apply, prodProdEquivProdAdd_apply]
  exact Prod.ext rfl ((finAddEquivProd_symm_zero n k).trans rfl)

lemma prodMap_one_sub_prodMap_zero (T S : (E × RealCoordinateSpace m) →L[ℝ] (F × RealCoordinateSpace n)) (k : ℕ) :
    T.prodMap (1 : RealCoordinateSpace k →L[ℝ] RealCoordinateSpace k) - S.prodMap (0 : RealCoordinateSpace k →L[ℝ] RealCoordinateSpace k) =
      (T - S).prodMap (0 : RealCoordinateSpace k →L[ℝ] RealCoordinateSpace k) +
        (0 : (E × RealCoordinateSpace m) →L[ℝ] (F × RealCoordinateSpace n)).prodMap (1 : RealCoordinateSpace k →L[ℝ] RealCoordinateSpace k) := by
  ext x <;> simp

lemma conjugate_prodCongr_conjugate_prodProdEquivProdAdd (a : E ≃L[ℝ] E) (b : F ≃L[ℝ] F) (T : (E × RealCoordinateSpace m) →L[ℝ] (F × RealCoordinateSpace n)) (k : ℕ) :
    conjugate (a.prodCongr (.refl ℝ (RealCoordinateSpace (m + k)))) (b.prodCongr (.refl ℝ (RealCoordinateSpace (n + k))))
      (conjugate (prodProdEquivProdAdd E m k) (prodProdEquivProdAdd F n k) (T.prodMap (1 : RealCoordinateSpace k →L[ℝ] RealCoordinateSpace k))) =
    conjugate (prodProdEquivProdAdd E m k) (prodProdEquivProdAdd F n k)
      ((conjugate (a.prodCongr (.refl ℝ (RealCoordinateSpace m))) (b.prodCongr (.refl ℝ (RealCoordinateSpace n))) T).prodMap
        (1 : RealCoordinateSpace k →L[ℝ] RealCoordinateSpace k)) := by
  refine ContinuousLinearMap.ext fun p => ?_
  simp [conjugate, prodProdEquivProdAdd_symm_apply, prodProdEquivProdAdd_apply]

end OrientationActionSign
end MonopoleEquations
