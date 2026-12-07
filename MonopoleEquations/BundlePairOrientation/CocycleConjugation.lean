import MonopoleEquations.BundlePairOrientation.OrientationSignProperties
import MonopoleEquations.GaugeRepresentations.MatrixRepresentationCriterion
open scoped Quaternion RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations
namespace StandardCoordinateCocycle

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W']

def linearIsometryEquivCLM (e : W ≃ₗᵢ[ℝ] W') : W →L[ℝ] W' := e.toContinuousLinearEquiv.toContinuousLinearMap
@[simp] theorem linearIsometryEquivCLM_apply (e : W ≃ₗᵢ[ℝ] W') (v : W) : linearIsometryEquivCLM e v = e v := rfl

def cocycleConj (e : W ≃ₗᵢ[ℝ] W') (κ : TransitionCocycle 𝒜 W) : TransitionCocycle 𝒜 W' := fun a b x =>
  linearIsometryEquivCLM e ∘L κ a b x ∘L linearIsometryEquivCLM e.symm
@[simp] theorem cocycleConj_apply (e : W ≃ₗᵢ[ℝ] W') (κ : TransitionCocycle 𝒜 W) (a b : Fin 𝒜.numCharts) (x : RealFourSpace) (v : W') :
    cocycleConj e κ a b x v = e (κ a b x (e.symm v)) := rfl

theorem isOrthogonalCocycle_cocycleConj (e : W ≃ₗᵢ[ℝ] W') {κ : TransitionCocycle 𝒜 W} (h : κ.IsOrthogonalCocycle) : (cocycleConj e κ).IsOrthogonalCocycle where
  contDiffOn a b := contDiffOn_const.clm_comp ((h.contDiffOn a b).clm_comp contDiffOn_const)
  norm_apply_eq a b x hx v := by simp [h.norm_apply_eq a b x hx]
  apply_self_eq_one a x hx := by ext v; simp [h.apply_self_eq_one a x hx]
  mul_comp_eq a b c x hx := by
    ext v
    simp only [ContinuousLinearMap.mul_apply, cocycleConj_apply, LinearIsometryEquiv.symm_apply_apply]
    rw [← h.mul_comp_eq a b c x hx, ContinuousLinearMap.mul_apply]

theorem isBundleIsomorphism_cocycleConj (e : W ≃ₗᵢ[ℝ] W') (κ : TransitionCocycle 𝒜 W) : κ.IsBundleIsomorphism (cocycleConj e κ) (fun _ _ => linearIsometryEquivCLM e) :=
  ⟨⟨fun _ => contDiffOn_const, fun a b x _ => by ext v; simp⟩,
    fun _ _ _ => ⟨e.toContinuousLinearEquiv, rfl⟩⟩
end

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem rightMatrixAction_eq_realMatrixAction_mul_star (M : ι → ι → ℍ) (L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) (p : ℍ)
    (h : ∀ i j, M i j = L (EuclideanSpace.single j 1) i • star p) (v : QuaternionInnerProductSpace ι) (i : ι) :
    QuaternionInnerProductSpace.rightMatrixAction M v i = QuaternionInnerProductSpace.realMatrixAction L v i * star p := by
  rw [QuaternionInnerProductSpace.realMatrixAction, QuaternionInnerProductSpace.rightMatrixAction_apply, QuaternionInnerProductSpace.rightMatrixAction_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h, mul_assoc, ← Quaternion.coe_mul_eq_smul]
end

end StandardCoordinateCocycle
end MonopoleEquations
