import MonopoleEquations.BundlePairOrientation.OrientationSignProperties
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
namespace GaugeMultiplicationIsomorphism
variable {r s : ℕ}

abbrev GaugeAlgebraWithRealParts (r s : ℕ) : Type := OrthogonalSum (InfinitesimalGaugeAlgebra r s) (EuclideanSpace ℝ (GaugeFactor r s))

theorem orthogonalSum_ext {W W₁ : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁] {v w : OrthogonalSum W W₁}
    (h1 : v.fst = w.fst) (h2 : v.snd = w.snd) : v = w := by
  rw [WithLp.ext_iff]; exact Prod.ext h1 h2

def realPartsEmbedding : EuclideanSpace ℝ (GaugeFactor r s) →L[ℝ] GaugeAmbientAlgebra r s := LinearMap.toContinuousLinearMap
  { toFun := fun c => (fun a => ((c (Sum.inl a) : ℝ) : ℍ), fun b => ((c (Sum.inr b) : ℝ) : ℂ))
    map_add' := fun x y => Prod.ext (funext fun a => by ext <;> simp)
      (funext fun b => by apply Complex.ext <;> simp)
    map_smul' := fun c x => Prod.ext (funext fun a => by ext <;> simp)
      (funext fun b => by apply Complex.ext <;> simp) }

theorem realPartsEmbedding_fst (c : EuclideanSpace ℝ (GaugeFactor r s)) (a : Fin r) :
    (realPartsEmbedding c).1 a = ((c (Sum.inl a) : ℝ) : ℍ) := rfl
theorem realPartsEmbedding_snd (c : EuclideanSpace ℝ (GaugeFactor r s)) (b : Fin s) :
    (realPartsEmbedding c).2 b = ((c (Sum.inr b) : ℝ) : ℂ) := rfl

def realPartsProjection : GaugeAmbientAlgebra r s →L[ℝ] EuclideanSpace ℝ (GaugeFactor r s) := LinearMap.toContinuousLinearMap
  { toFun := fun g => WithLp.toLp 2 (Sum.elim (fun a => (g.1 a).re) fun b => (g.2 b).re)
    map_add' := fun x y => by ext (a | b) <;> simp
    map_smul' := fun c x => by ext (a | b) <;> simp }

theorem realPartsProjection_inl (g : GaugeAmbientAlgebra r s) (a : Fin r) : realPartsProjection g (Sum.inl a) = (g.1 a).re := rfl
theorem realPartsProjection_inr (g : GaugeAmbientAlgebra r s) (b : Fin s) : realPartsProjection g (Sum.inr b) = (g.2 b).re := rfl

def toAmbientAlgebra : GaugeAlgebraWithRealParts r s →L[ℝ] GaugeAmbientAlgebra r s :=
  InfinitesimalGaugeAlgebra.toGaugeAlgebra ∘L orthogonalSumFst (InfinitesimalGaugeAlgebra r s) (EuclideanSpace ℝ (GaugeFactor r s)) +
    realPartsEmbedding ∘L orthogonalSumSnd (InfinitesimalGaugeAlgebra r s) (EuclideanSpace ℝ (GaugeFactor r s))
def ofAmbientAlgebra : GaugeAmbientAlgebra r s →L[ℝ] GaugeAlgebraWithRealParts r s := orthogonalSumProd InfinitesimalGaugeAlgebra.ofGaugeAlgebra realPartsProjection

theorem toAmbientAlgebra_apply (w : GaugeAlgebraWithRealParts r s) : toAmbientAlgebra w = InfinitesimalGaugeAlgebra.toGaugeAlgebra w.fst + realPartsEmbedding w.snd := rfl
theorem ofAmbientAlgebra_fst (y : GaugeAmbientAlgebra r s) : (ofAmbientAlgebra y).fst = InfinitesimalGaugeAlgebra.ofGaugeAlgebra y := rfl
theorem ofAmbientAlgebra_snd (y : GaugeAmbientAlgebra r s) : (ofAmbientAlgebra y).snd = realPartsProjection y := rfl

theorem ofGaugeAlgebra_realPartsEmbedding (c : EuclideanSpace ℝ (GaugeFactor r s)) : InfinitesimalGaugeAlgebra.ofGaugeAlgebra (realPartsEmbedding c) = 0 := by
  ext (⟨a, k⟩ | b)
  · rw [InfinitesimalGaugeAlgebra.ofGaugeAlgebra_inl, realPartsEmbedding_fst]; fin_cases k <;> simp [imCoords]
  · rw [InfinitesimalGaugeAlgebra.ofGaugeAlgebra_inr, realPartsEmbedding_snd]; simp

theorem ofAmbientAlgebra_toAmbientAlgebra (w : GaugeAlgebraWithRealParts r s) : ofAmbientAlgebra (toAmbientAlgebra w) = w := by
  apply orthogonalSum_ext
  · rw [ofAmbientAlgebra_fst, toAmbientAlgebra_apply, map_add, InfinitesimalGaugeAlgebra.ofGaugeAlgebra_toGaugeAlgebra, ofGaugeAlgebra_realPartsEmbedding, add_zero]
  · ext (a | b)
    · rw [ofAmbientAlgebra_snd, realPartsProjection_inl, toAmbientAlgebra_apply]
      simp [InfinitesimalGaugeAlgebra.toGaugeAlgebra_fst, realPartsEmbedding_fst]
    · rw [ofAmbientAlgebra_snd, realPartsProjection_inr, toAmbientAlgebra_apply]
      simp [InfinitesimalGaugeAlgebra.toGaugeAlgebra_snd, realPartsEmbedding_snd]

theorem toAmbientAlgebra_ofAmbientAlgebra (y : GaugeAmbientAlgebra r s) : toAmbientAlgebra (ofAmbientAlgebra y) = y := by
  rw [toAmbientAlgebra_apply, ofAmbientAlgebra_fst, ofAmbientAlgebra_snd, InfinitesimalGaugeAlgebra.toGaugeAlgebra_ofGaugeAlgebra_eq_half_smul_sub_star]
  refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
  · ext <;> simp [realPartsEmbedding_fst, realPartsProjection_inl] <;> ring
  · apply Complex.ext <;> simp [realPartsEmbedding_snd, realPartsProjection_inr] <;> ring

theorem toAmbientAlgebra_injective : Function.Injective (toAmbientAlgebra : GaugeAlgebraWithRealParts r s → GaugeAmbientAlgebra r s) := fun v w h => by
  rw [← ofAmbientAlgebra_toAmbientAlgebra v, h, ofAmbientAlgebra_toAmbientAlgebra]

theorem realPartsEmbedding_mul_comm (c : EuclideanSpace ℝ (GaugeFactor r s)) (y : GaugeAmbientAlgebra r s) : realPartsEmbedding c * y = y * realPartsEmbedding c := by
  refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
  · show ((c (Sum.inl a) : ℝ) : ℍ) * y.1 a = y.1 a * ((c (Sum.inl a) : ℝ) : ℍ)
    exact Quaternion.coe_commutes _ _
  · show ((c (Sum.inr b) : ℝ) : ℂ) * y.2 b = y.2 b * ((c (Sum.inr b) : ℝ) : ℂ)
    exact mul_comm _ _

theorem star_realPartsEmbedding (c : EuclideanSpace ℝ (GaugeFactor r s)) : star (realPartsEmbedding c) = realPartsEmbedding c := by
  refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
  · ext <;> simp [realPartsEmbedding_fst]
  · apply Complex.ext <;> simp [realPartsEmbedding_snd]

theorem toAmbientAlgebra_orthogonalSumMap_adjointAction {k : GaugeAmbientAlgebra r s} (hk : k * star k = 1) (w : GaugeAlgebraWithRealParts r s) :
    toAmbientAlgebra (orthogonalSumMap (InfinitesimalGaugeAlgebra.adjointAction k) (1 : EuclideanSpace ℝ (GaugeFactor r s) →L[ℝ] EuclideanSpace ℝ (GaugeFactor r s)) w) = k * toAmbientAlgebra w * star k := by
  have h1 : (orthogonalSumMap (InfinitesimalGaugeAlgebra.adjointAction k) (1 : EuclideanSpace ℝ (GaugeFactor r s) →L[ℝ] EuclideanSpace ℝ (GaugeFactor r s)) w).fst = InfinitesimalGaugeAlgebra.adjointAction k w.fst := rfl
  have h2 : (orthogonalSumMap (InfinitesimalGaugeAlgebra.adjointAction k) (1 : EuclideanSpace ℝ (GaugeFactor r s) →L[ℝ] EuclideanSpace ℝ (GaugeFactor r s)) w).snd = w.snd := rfl
  rw [toAmbientAlgebra_apply, h1, h2, InfinitesimalGaugeAlgebra.toGaugeAlgebra_adjointAction, toAmbientAlgebra_apply, mul_add, add_mul, mul_assoc k (realPartsEmbedding w.snd),
    realPartsEmbedding_mul_comm, ← mul_assoc, hk, one_mul]

theorem toAmbientAlgebra_orthogonalSumMap_neg_one (w : GaugeAlgebraWithRealParts r s) :
    toAmbientAlgebra (orthogonalSumMap (-1) (1 : EuclideanSpace ℝ (GaugeFactor r s) →L[ℝ] EuclideanSpace ℝ (GaugeFactor r s)) w) = star (toAmbientAlgebra w) := by
  have h1 : (orthogonalSumMap (-1 : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s)
    (1 : EuclideanSpace ℝ (GaugeFactor r s) →L[ℝ] EuclideanSpace ℝ (GaugeFactor r s)) w).fst = -w.fst := rfl
  have h2 : (orthogonalSumMap (-1 : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s)
    (1 : EuclideanSpace ℝ (GaugeFactor r s) →L[ℝ] EuclideanSpace ℝ (GaugeFactor r s)) w).snd = w.snd := rfl
  rw [toAmbientAlgebra_apply, h1, h2, toAmbientAlgebra_apply, star_add, InfinitesimalGaugeAlgebra.star_toGaugeAlgebra, star_realPartsEmbedding, map_neg]

def leftMulCLM : GaugeAmbientAlgebra r s →L[ℝ] (GaugeAlgebraWithRealParts r s →L[ℝ] GaugeAlgebraWithRealParts r s) :=
  (ContinuousLinearMap.compL ℝ (GaugeAlgebraWithRealParts r s) (GaugeAmbientAlgebra r s) (GaugeAlgebraWithRealParts r s) ofAmbientAlgebra) ∘L
    ((ContinuousLinearMap.compL ℝ (GaugeAlgebraWithRealParts r s) (GaugeAmbientAlgebra r s) (GaugeAmbientAlgebra r s)).flip toAmbientAlgebra) ∘L
      ContinuousLinearMap.mul ℝ (GaugeAmbientAlgebra r s)

def rightMulCLM : GaugeAmbientAlgebra r s →L[ℝ] (GaugeAlgebraWithRealParts r s →L[ℝ] GaugeAlgebraWithRealParts r s) :=
  (ContinuousLinearMap.compL ℝ (GaugeAlgebraWithRealParts r s) (GaugeAmbientAlgebra r s) (GaugeAlgebraWithRealParts r s) ofAmbientAlgebra) ∘L
    ((ContinuousLinearMap.compL ℝ (GaugeAlgebraWithRealParts r s) (GaugeAmbientAlgebra r s) (GaugeAmbientAlgebra r s)).flip toAmbientAlgebra) ∘L
      (ContinuousLinearMap.mul ℝ (GaugeAmbientAlgebra r s)).flip

theorem leftMulCLM_apply (p : GaugeAmbientAlgebra r s) (w : GaugeAlgebraWithRealParts r s) : leftMulCLM p w = ofAmbientAlgebra (p * toAmbientAlgebra w) := rfl
theorem rightMulCLM_apply (p : GaugeAmbientAlgebra r s) (w : GaugeAlgebraWithRealParts r s) : rightMulCLM p w = ofAmbientAlgebra (toAmbientAlgebra w * p) := rfl
theorem toAmbientAlgebra_leftMulCLM (p : GaugeAmbientAlgebra r s) (w : GaugeAlgebraWithRealParts r s) : toAmbientAlgebra (leftMulCLM p w) = p * toAmbientAlgebra w := by
  rw [leftMulCLM_apply, toAmbientAlgebra_ofAmbientAlgebra]
theorem toAmbientAlgebra_rightMulCLM (p : GaugeAmbientAlgebra r s) (w : GaugeAlgebraWithRealParts r s) : toAmbientAlgebra (rightMulCLM p w) = toAmbientAlgebra w * p := by
  rw [rightMulCLM_apply, toAmbientAlgebra_ofAmbientAlgebra]

theorem isInvertible_of_leftInverse_of_rightInverse {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f h : E →L[ℝ] E)
    (h1 : ∀ w, f (h w) = w) (h2 : ∀ w, h (f w) = w) : f.IsInvertible :=
  ⟨ContinuousLinearEquiv.equivOfInverse f h h2 h1, rfl⟩

theorem isInvertible_leftMulCLM {p : GaugeAmbientAlgebra r s} (h1 : p * star p = 1) (h2 : star p * p = 1) : (leftMulCLM p).IsInvertible :=
  isInvertible_of_leftInverse_of_rightInverse _ (leftMulCLM (star p)) (fun w => toAmbientAlgebra_injective (by rw [toAmbientAlgebra_leftMulCLM, toAmbientAlgebra_leftMulCLM, ← mul_assoc, h1, one_mul]))
    (fun w => toAmbientAlgebra_injective (by rw [toAmbientAlgebra_leftMulCLM, toAmbientAlgebra_leftMulCLM, ← mul_assoc, h2, one_mul]))

theorem isInvertible_rightMulCLM {p : GaugeAmbientAlgebra r s} (h1 : p * star p = 1) (h2 : star p * p = 1) : (rightMulCLM p).IsInvertible :=
  isInvertible_of_leftInverse_of_rightInverse _ (rightMulCLM (star p)) (fun w => toAmbientAlgebra_injective (by rw [toAmbientAlgebra_rightMulCLM, toAmbientAlgebra_rightMulCLM, mul_assoc, h2, mul_one]))
    (fun w => toAmbientAlgebra_injective (by rw [toAmbientAlgebra_rightMulCLM, toAmbientAlgebra_rightMulCLM, mul_assoc, h1, mul_one]))

end GaugeMultiplicationIsomorphism
end MonopoleEquations
