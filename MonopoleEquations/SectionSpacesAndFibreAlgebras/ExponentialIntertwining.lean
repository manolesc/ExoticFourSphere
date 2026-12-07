import Mathlib
open scoped Topology
noncomputable section
namespace MonopoleEquations
namespace AtlasGaugeGroupExponential

section
variable {H W : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

theorem comp_pow_eq_pow_comp_of_intertwine (e : H →L[ℝ] W) (A : H →L[ℝ] H) (B : W →L[ℝ] W) (h : e ∘L A = B ∘L e)
    (n : ℕ) : e ∘L (A ^ n) = (B ^ n) ∘L e := by
  induction n with
  | zero => ext y; simp
  | succ n ih =>
    rw [pow_succ', pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
      ← ContinuousLinearMap.comp_assoc, h, ContinuousLinearMap.comp_assoc, ih,
      ContinuousLinearMap.comp_assoc]

theorem comp_exp_eq_exp_comp_of_intertwine (e : H →L[ℝ] W) (A : H →L[ℝ] H) (B : W →L[ℝ] W) (h : e ∘L A = B ∘L e) :
    e ∘L NormedSpace.exp A = NormedSpace.exp B ∘L e := by
  rw [congrFun (NormedSpace.exp_eq_tsum ℝ) A, congrFun (NormedSpace.exp_eq_tsum ℝ) B]
  have hA := NormedSpace.expSeries_summable' (𝕂 := ℝ) A
  have hB := NormedSpace.expSeries_summable' (𝕂 := ℝ) B
  have h1 := (ContinuousLinearMap.compL ℝ H H W e).map_tsum hA
  have h2 := ((ContinuousLinearMap.compL ℝ H W W).flip e).map_tsum hB
  simp only [ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply] at h1 h2
  rw [h1, h2]
  congr 1
  funext n
  rw [ContinuousLinearMap.comp_smul, comp_pow_eq_pow_comp_of_intertwine e A B h n, ContinuousLinearMap.smul_comp]

theorem map_exp_apply_of_intertwine (e : H →L[ℝ] W) (A : H →L[ℝ] H) (B : W →L[ℝ] W)
    (h : ∀ y, e (A y) = B (e y)) (y : H) : e (NormedSpace.exp A y) = NormedSpace.exp B (e y) := by
  have h' : e ∘L A = B ∘L e := ContinuousLinearMap.ext h
  exact congrArg (fun T : H →L[ℝ] W => T y) (comp_exp_eq_exp_comp_of_intertwine e A B h')
end

section
variable {S H W : Type} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem ext_of_denseRange (ι : S →ₗ[ℝ] H) (hι : DenseRange ι) (f g : H →L[ℝ] W)
    (h : ∀ u, f (ι u) = g (ι u)) : f = g :=
  ContinuousLinearMap.ext fun y =>
    hι.induction_on (p := fun y => f y = g y) y (isClosed_eq f.continuous g.continuous) h

theorem map_bilinear_of_denseRange (ι : S →ₗ[ℝ] H) (hι : DenseRange ι) (e : H →L[ℝ] W) (T : H →L[ℝ] H →L[ℝ] H)
    (L : W →L[ℝ] W →L[ℝ] W) (h : ∀ u v, e (T (ι u) (ι v)) = L (e (ι u)) (e (ι v))) (y z : H) :
    e (T y z) = L (e y) (e z) := by
  refine hι.induction_on₂ (p := fun y z => e (T y z) = L (e y) (e z)) ?_ h y z
  exact isClosed_eq (by fun_prop) (by fun_prop)
end
end AtlasGaugeGroupExponential
end MonopoleEquations
