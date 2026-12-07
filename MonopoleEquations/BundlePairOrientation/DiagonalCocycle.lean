import MonopoleEquations.BundlePairOrientation.OrientationSignProperties
open scoped Topology RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations
namespace DiagonalCocycleIndex

section
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

abbrev PiLpPower (n : ℕ) (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] := PiLp 2 (fun _ : Fin n => W)

def diagonalCLM {n : ℕ} (f : Fin n → W →L[ℝ] W) : PiLpPower n W →L[ℝ] PiLpPower n W := piLpCLM fun i => f i ∘L piLpProj W i

@[simp] theorem diagonalCLM_apply {n : ℕ} (f : Fin n → W →L[ℝ] W) (v : PiLpPower n W) (i : Fin n) :
    diagonalCLM f v i = f i (v i) := rfl

def diagonalCLMHom (n : ℕ) [FiniteDimensional ℝ W] : (Fin n → W →L[ℝ] W) →L[ℝ] (PiLpPower n W →L[ℝ] PiLpPower n W) :=
  LinearMap.toContinuousLinearMap
  { toFun := diagonalCLM
    map_add' := fun f g => by ext v i; rfl
    map_smul' := fun c f => by ext v i; rfl }

theorem diagonalCLMHom_apply (n : ℕ) [FiniteDimensional ℝ W] (f : Fin n → W →L[ℝ] W) : diagonalCLMHom n f = diagonalCLM f := rfl

theorem norm_diagonalCLM {n : ℕ} (f : Fin n → W →L[ℝ] W) (hf : ∀ i w, ‖f i w‖ = ‖w‖) (v : PiLpPower n W) :
    ‖diagonalCLM f v‖ = ‖v‖ := by
  have h : ‖diagonalCLM f v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]; simp [hf]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

theorem diagonalCLM_isInvertible {n : ℕ} (f : Fin n → W →L[ℝ] W) (hf : ∀ i, (f i).IsInvertible) : (diagonalCLM f).IsInvertible := by
  choose e he using hf
  refine ⟨ContinuousLinearEquiv.equivOfInverse (diagonalCLM f) (diagonalCLM fun i => ((e i).symm : W →L[ℝ] W)) ?_ ?_, rfl⟩
  · intro v; ext i; simp [← he]
  · intro v; ext i; simp [← he]

theorem eq_zero_of_piLpPower_zero (v : PiLpPower 0 W) : v = 0 := by ext i; exact i.elim0

end
end DiagonalCocycleIndex
end MonopoleEquations

namespace MonopoleEquations
namespace DiagonalCocycleIndex
section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

def diagonalCocycle {n : ℕ} (κ : Fin n → TransitionCocycle 𝒜 W) : TransitionCocycle 𝒜 (PiLpPower n W) := fun a b x => diagonalCLM fun i => κ i a b x

def diagonalFamily {n : ℕ} (L : Fin n → 𝒜.LocalFamily (W →L[ℝ] W)) : 𝒜.LocalFamily (PiLpPower n W →L[ℝ] PiLpPower n W) :=
  fun a x => diagonalCLM fun i => L i a x

theorem diagonalCocycle_isOrthogonalCocycle [FiniteDimensional ℝ W] {n : ℕ} (κ : Fin n → TransitionCocycle 𝒜 W) (h : ∀ i, (κ i).IsOrthogonalCocycle) :
    (diagonalCocycle κ).IsOrthogonalCocycle where
  contDiffOn a b := by
    have := (diagonalCLMHom (W := W) n).contDiff.comp_contDiffOn (contDiffOn_pi.2 fun i => (h i).contDiffOn a b)
    exact this
  norm_apply_eq a b x hx v := norm_diagonalCLM _ (fun i w => (h i).norm_apply_eq a b x hx w) v
  apply_self_eq_one a x hx := by
    ext v i; show κ i a a x (v i) = v i; rw [(h i).apply_self_eq_one a x hx]; rfl
  mul_comp_eq a b c x hx := by
    ext v i; show κ i a b x (κ i b c _ (v i)) = κ i a c x (v i)
    rw [show κ i a b x (κ i b c (𝒜.transition a b x) (v i)) = (κ i a b x * κ i b c (𝒜.transition a b x)) (v i) from rfl,
      (h i).mul_comp_eq a b c x hx]

theorem isBundleIsomorphism_self_one (κ : TransitionCocycle 𝒜 W) : κ.IsBundleIsomorphism κ (fun _ _ => 1) :=
  ⟨⟨fun _ => contDiffOn_const, fun a b x _ => by ext v; rfl⟩, fun _ _ _ => ⟨ContinuousLinearEquiv.refl ℝ W, rfl⟩⟩

theorem diagonalCocycle_isBundleIsomorphism_diagonalFamily [FiniteDimensional ℝ W] {n : ℕ} (κ : Fin n → TransitionCocycle 𝒜 W) (L : Fin n → 𝒜.LocalFamily (W →L[ℝ] W))
    (h : ∀ i, (κ i).IsBundleIsomorphism (κ i) (L i)) : (diagonalCocycle κ).IsBundleIsomorphism (diagonalCocycle κ) (diagonalFamily L) := by
  refine ⟨⟨fun a => ?_, ?_⟩, ?_⟩
  · have := (diagonalCLMHom (W := W) n).contDiff.comp_contDiffOn (contDiffOn_pi.2 fun i => (h i).1.isSmooth a)
    exact this
  · intro a b x hx
    ext v i
    show L i a x (κ i a b x (v i)) = κ i a b x (L i b _ (v i))
    rw [← ContinuousLinearMap.comp_apply, (h i).1.comp_transition_eq a b x hx]; rfl
  · intro a x hx
    exact diagonalCLM_isInvertible _ fun i => (h i).2 a x hx

end
end DiagonalCocycleIndex
end MonopoleEquations
