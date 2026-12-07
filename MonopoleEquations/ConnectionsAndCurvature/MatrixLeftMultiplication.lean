import MonopoleEquations.ConnectionsAndCurvature.CocycleTrivializationMatrix
open scoped ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace CocycleTrivialization

section
variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [StarRing R] [StarModule ℝ R]
  {ι : Type} [Fintype ι] [DecidableEq ι]

def matrixLeftMulCLM (m : ι → ι → R) : (ι → R) →L[ℝ] (ι → R) :=
  ∑ a, ∑ b, (ContinuousLinearMap.single ℝ (fun _ : ι => R) a).comp
    ((ContinuousLinearMap.mul ℝ R (m a b)).comp (ContinuousLinearMap.proj b))

theorem matrixLeftMulCLM_apply (m : ι → ι → R) (s : ι → R) : matrixLeftMulCLM m s = mulVec m s := by
  funext a
  simp [matrixLeftMulCLM, mulVec, Finset.sum_apply, Pi.single_apply]

theorem contDiffOn_matrixLeftMulCLM {U : Set RealFourSpace} {m : ι → ι → RealFourSpace → R} (hm : ∀ a b, ContDiffOn ℝ ∞ (m a b) U) :
    ContDiffOn ℝ ∞ (fun y => matrixLeftMulCLM (fun a b => m a b y)) U := by
  simp only [matrixLeftMulCLM]
  refine ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ => ?_
  exact contDiffOn_const.clm_comp
    (((ContinuousLinearMap.mul ℝ R).contDiff.comp_contDiffOn (hm a b)).clm_comp contDiffOn_const)

theorem continuous_star [FiniteDimensional ℝ R] : Continuous (star : R → R) := by
  let f : R →ₗ[ℝ] R :=
    { toFun := star, map_add' := star_add, map_smul' := fun r x => by simp [star_smul] }
  exact f.continuous_of_finiteDimensional

theorem hasDerivAt_starDotProduct_self [FiniteDimensional ℝ R] {σ : ℝ → ι → R} {σ' : ι → R} {τ : ℝ}
    (h : HasDerivAt σ σ' τ) :
    HasDerivAt (fun t => starDotProduct (σ t) (σ t)) (starDotProduct σ' (σ τ) + starDotProduct (σ τ) σ') τ := by
  have : ContinuousStar R := ⟨continuous_star⟩
  have hc : ∀ a, HasDerivAt (fun t => σ t a) (σ' a) τ := hasDerivAt_pi.1 h
  have := HasDerivAt.fun_sum (u := Finset.univ) (fun a _ => ((hc a).star).fun_mul (hc a))
  simpa [starDotProduct, Finset.sum_add_distrib] using this

theorem fixed_and_starDotProduct_eq_of_hasDerivAt [FiniteDimensional ℝ R] {Q L : ℝ → (ι → R) →L[ℝ] (ι → R)} {σ : ℝ → ι → R}
    (hQd : ∀ τ, HasDerivAt Q (L τ) τ) (hQQ : ∀ τ v, Q τ (Q τ v) = Q τ v)
    (hQa : ∀ τ s t, starDotProduct (Q τ s) t = starDotProduct s (Q τ t))
    (hσ : ∀ τ ∈ Set.Ioo (-1 : ℝ) 2, HasDerivAt σ (L τ (σ τ)) τ)
    (huniq : ∀ w : ℝ → ι → R, w 0 = 0 →
      (∀ τ ∈ Set.Ioo (-1 : ℝ) 2, HasDerivAt w (-((Q τ).comp (L τ)) (w τ)) τ) →
      ∀ τ ∈ Set.Ioo (-1 : ℝ) 2, w τ = 0)
    (h0 : Q 0 (σ 0) = σ 0) :
    Q 1 (σ 1) = σ 1 ∧ starDotProduct (σ 1) (σ 1) = starDotProduct (σ 0) (σ 0) := by
  have hQLQ : ∀ τ v, Q τ (L τ (Q τ v)) = 0 := by
    intro τ v
    have h1 := (hQd τ).clm_comp (hQd τ)
    have hf : (fun t => (Q t).comp (Q t)) = Q := funext fun t => ContinuousLinearMap.ext (hQQ t)
    rw [hf] at h1
    have h2 := (hQd τ).unique h1
    have h3 : L τ (Q τ v) = L τ (Q τ (Q τ v)) + Q τ (L τ (Q τ v)) := by
      have := congrArg (fun T => T (Q τ v)) h2
      simpa using this
    rw [hQQ] at h3
    simpa using h3
  have hw : ∀ τ ∈ Set.Ioo (-1 : ℝ) 2, σ τ - Q τ (σ τ) = 0 := by
    refine huniq (fun τ => σ τ - Q τ (σ τ)) (by simp [h0]) ?_
    intro τ hτ
    have := (hσ τ hτ).fun_sub ((hQd τ).clm_apply (hσ τ hτ))
    refine this.congr_deriv ?_
    simp only [neg_apply, ContinuousLinearMap.comp_apply, map_sub, hQLQ]
    abel
  have hfix : ∀ τ ∈ Set.Ioo (-1 : ℝ) 2, Q τ (σ τ) = σ τ := fun τ hτ =>
    (sub_eq_zero.1 (hw τ hτ)).symm
  have h1 : (1 : ℝ) ∈ Set.Ioo (-1 : ℝ) 2 := by constructor <;> norm_num
  have h00 : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 2 := by constructor <;> norm_num
  refine ⟨hfix 1 h1, ?_⟩
  have hder : ∀ τ ∈ Set.Ioo (-1 : ℝ) 2, HasDerivAt (fun t => starDotProduct (σ t) (σ t)) 0 τ := by
    intro τ hτ
    have := hasDerivAt_starDotProduct_self (hσ τ hτ)
    convert this using 1
    have e1 : starDotProduct (L τ (σ τ)) (σ τ) = 0 := by
      calc starDotProduct (L τ (σ τ)) (σ τ) = starDotProduct (L τ (Q τ (σ τ))) (Q τ (σ τ)) := by rw [hfix τ hτ]
        _ = starDotProduct (Q τ (L τ (Q τ (σ τ)))) (σ τ) := (hQa _ _ _).symm
        _ = 0 := by rw [hQLQ]; simp [starDotProduct]
    have e2 : starDotProduct (σ τ) (L τ (σ τ)) = 0 := by
      calc starDotProduct (σ τ) (L τ (σ τ)) = starDotProduct (Q τ (σ τ)) (L τ (Q τ (σ τ))) := by rw [hfix τ hτ]
        _ = starDotProduct (σ τ) (Q τ (L τ (Q τ (σ τ)))) := hQa _ _ _
        _ = 0 := by rw [hQLQ]; simp [starDotProduct]
    rw [e1, e2, add_zero]
  exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun τ hτ => (hder τ hτ).differentiableAt.differentiableWithinAt)
    (fun τ hτ => (hder τ hτ).deriv) h1 h00
end

end CocycleTrivialization
end MonopoleEquations
