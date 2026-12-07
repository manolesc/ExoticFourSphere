import MonopoleEquations.SectionSpacesAndFibreAlgebras.FibreAlgebraStructure
open scoped RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace FibreAlgebraLinearMaps

section
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

theorem columns_apply (T : W →L[ℝ] W) (i : Fin (Module.finrank ℝ W)) :
    EndColumnSpace.columns W T i = T (stdOrthonormalBasis ℝ W i) := rfl

theorem toContinuousLinearMap_apply (c : EndColumnSpace W) (v : W) :
    EndColumnSpace.toContinuousLinearMap W c v = ∑ i, ⟪stdOrthonormalBasis ℝ W i, v⟫ • c i := by
  simp [EndColumnSpace.toContinuousLinearMap]

theorem toContinuousLinearMap_columns (T : W →L[ℝ] W) : EndColumnSpace.toContinuousLinearMap W (EndColumnSpace.columns W T) = T := by
  ext v
  rw [toContinuousLinearMap_apply]
  simp only [columns_apply, ← map_smul, ← map_sum]
  rw [OrthonormalBasis.sum_repr']

theorem columns_toContinuousLinearMap (c : EndColumnSpace W) : EndColumnSpace.columns W (EndColumnSpace.toContinuousLinearMap W c) = c := by
  ext i
  rw [columns_apply, toContinuousLinearMap_apply]
  classical
  simp [OrthonormalBasis.inner_eq_ite]

theorem toContinuousLinearMap_adjoint (c : EndColumnSpace W) :
    EndColumnSpace.toContinuousLinearMap W (EndColumnSpace.adjoint c) = LinearMap.toContinuousLinearMap (LinearMap.adjoint (EndColumnSpace.toContinuousLinearMap W c).toLinearMap) := by
  rw [EndColumnSpace.adjoint, toContinuousLinearMap_columns]

theorem inner_toContinuousLinearMap_adjoint_apply (c : EndColumnSpace W) (v v' : W) : ⟪EndColumnSpace.toContinuousLinearMap W (EndColumnSpace.adjoint c) v, v'⟫ = ⟪v, EndColumnSpace.toContinuousLinearMap W c v'⟫ := by
  rw [toContinuousLinearMap_adjoint]
  exact LinearMap.adjoint_inner_left _ _ _

theorem adjoint_add (c c' : EndColumnSpace W) : EndColumnSpace.adjoint (c + c') = EndColumnSpace.adjoint c + EndColumnSpace.adjoint c' := by
  simp only [EndColumnSpace.adjoint, map_add, ContinuousLinearMap.toLinearMap_add]

theorem adjoint_smul (a : ℝ) (c : EndColumnSpace W) : EndColumnSpace.adjoint (a • c) = a • EndColumnSpace.adjoint c := by
  simp only [EndColumnSpace.adjoint, map_smul, ContinuousLinearMap.toLinearMap_smul]
end

section
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

def continuousLinearMapOfLinear (f : E → G) (h1 : ∀ x y, f (x + y) = f x + f y) (h2 : ∀ (c : ℝ) x, f (c • x) = c • f x) :
    E →L[ℝ] G := LinearMap.toContinuousLinearMap ⟨⟨f, h1⟩, h2⟩

@[simp] theorem continuousLinearMapOfLinear_apply (f : E → G) (h1 h2) (x : E) : continuousLinearMapOfLinear f h1 h2 x = f x := rfl

def continuousBilinearMapOfBilinear (f : E → F → G) (h1 : ∀ x x' y, f (x + x') y = f x y + f x' y)
    (h2 : ∀ (c : ℝ) x y, f (c • x) y = c • f x y) (h3 : ∀ x y y', f x (y + y') = f x y + f x y')
    (h4 : ∀ (c : ℝ) x y, f x (c • y) = c • f x y) : E →L[ℝ] F →L[ℝ] G :=
  (LinearMap.mk₂ ℝ f h1 h2 h3 h4).toContinuousBilinearMap

@[simp] theorem continuousBilinearMapOfBilinear_apply (f : E → F → G) (h1 h2 h3 h4) (x : E) (y : F) :
    continuousBilinearMapOfBilinear f h1 h2 h3 h4 x y = f x y := rfl
end

end FibreAlgebraLinearMaps
end MonopoleEquations
