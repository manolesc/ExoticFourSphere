import MonopoleEquations.BubblingCompactness.DeformationConnectionSplitting
import MonopoleEquations.BubblingCompactness.WeightLinearityRules
open scoped ContDiff Topology RealInnerProductSpace
open Set
noncomputable section
namespace MonopoleEquations
namespace PiLpDiagonalAction

section
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

def piLpDiagonalLinearMap (n : ℕ) : (W →L[ℝ] W) →ₗ[ℝ]
    (PiLp 2 (fun _ : Fin n => W) →L[ℝ] PiLp 2 fun _ : Fin n => W) where
  toFun T := piLpCLM fun b => T ∘L piLpProj W b
  map_add' S T := ContinuousLinearMap.ext fun v => PiLp.ext fun b => by simp
  map_smul' c T := ContinuousLinearMap.ext fun v => PiLp.ext fun b => by simp

variable [FiniteDimensional ℝ W]

def piLpDiagonalCLM (n : ℕ) : (W →L[ℝ] W) →L[ℝ]
    (PiLp 2 (fun _ : Fin n => W) →L[ℝ] PiLp 2 fun _ : Fin n => W) :=
  LinearMap.toContinuousLinearMap (piLpDiagonalLinearMap n)

@[simp] theorem piLpDiagonalCLM_apply (n : ℕ) (T : W →L[ℝ] W) (v : PiLp 2 fun _ : Fin n => W) (b : Fin n) :
    piLpDiagonalCLM n T v b = T (v b) := rfl

theorem piLpDiagonalCLM_one (n : ℕ) : piLpDiagonalCLM n (1 : W →L[ℝ] W) = 1 :=
  ContinuousLinearMap.ext fun v => PiLp.ext fun b => by simp

theorem piLpDiagonalCLM_mul (n : ℕ) (S T : W →L[ℝ] W) : piLpDiagonalCLM n (S * T) = piLpDiagonalCLM n S * piLpDiagonalCLM n T :=
  ContinuousLinearMap.ext fun v => PiLp.ext fun b => by simp

theorem norm_piLpDiagonalCLM_apply (n : ℕ) {T : W →L[ℝ] W} (hT : ∀ w, ‖T w‖ = ‖w‖)
    (v : PiLp 2 fun _ : Fin n => W) : ‖piLpDiagonalCLM n T v‖ = ‖v‖ := by
  have h : ‖piLpDiagonalCLM n T v‖ ^ 2 = ‖v‖ ^ 2 := by
    simp only [PiLp.norm_sq_eq_of_L2, piLpDiagonalCLM_apply, hT]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

theorem isSmoothOrthogonalAction_piLpDiagonalCLM {r s : ℕ} (n : ℕ) {act : GaugeAmbientAlgebra r s → W →L[ℝ] W} {ρ : InfinitesimalGaugeAlgebra r s →L[ℝ] W →L[ℝ] W}
    (h : IsSmoothOrthogonalAction act ρ) : IsSmoothOrthogonalAction (fun g => piLpDiagonalCLM n (act g)) (piLpDiagonalCLM n ∘L ρ) where
  contDiff := by
    have hb : ContDiff ℝ ∞ (piLpDiagonalCLM (W := W) n) := (piLpDiagonalCLM (W := W) n).contDiff
    exact hb.comp h.contDiff
  map_one := by rw [h.map_one, piLpDiagonalCLM_one]
  norm_apply_and_map_mul_of_mem_unitary a ha := ⟨norm_piLpDiagonalCLM_apply n (h.norm_apply_and_map_mul_of_mem_unitary a ha).1, fun b => by
    rw [((h.norm_apply_and_map_mul_of_mem_unitary a ha).2 b).1, ((h.norm_apply_and_map_mul_of_mem_unitary a ha).2 b).2, piLpDiagonalCLM_mul, piLpDiagonalCLM_mul]; exact ⟨rfl, rfl⟩⟩
  fderiv_one_eq ξ := by
    have hd : DifferentiableAt ℝ act 1 := h.contDiff.differentiable (by simp) 1
    have : fderiv ℝ (fun g => piLpDiagonalCLM n (act g)) 1 = piLpDiagonalCLM n ∘L fderiv ℝ act 1 :=
      ((piLpDiagonalCLM (W := W) n).hasFDerivAt.comp (1 : GaugeAmbientAlgebra r s) hd.hasFDerivAt).fderiv
    rw [this]
    simp [h.fderiv_one_eq]

theorem isSkewAdjointRepresentation_piLpDiagonalCLM {r s : ℕ} (n : ℕ) {ρ : InfinitesimalGaugeAlgebra r s →L[ℝ] W →L[ℝ] W} (h : IsSkewAdjointRepresentation ρ) :
    IsSkewAdjointRepresentation (piLpDiagonalCLM n ∘L ρ) where
  map_bracket ξ η := by
    simp only [ContinuousLinearMap.comp_apply, h.map_bracket, map_sub, piLpDiagonalCLM_mul]
  inner_apply_left_eq_neg ξ v w := by
    simp only [ContinuousLinearMap.comp_apply, PiLp.inner_apply, piLpDiagonalCLM_apply, h.inner_apply_left_eq_neg ξ,
      Finset.sum_neg_distrib]

theorem contDiffOn_associatedConnection {r s : ℕ} {W' : Type} [NormedAddCommGroup W'] [InnerProductSpace ℝ W']
    (ρ : InfinitesimalGaugeAlgebra r s →L[ℝ] W' →L[ℝ] W') {A : GaugePotential r s} {U : Set RealFourSpace} (hA : ContDiffOn ℝ ∞ A U) :
    ContDiffOn ℝ ∞ (associatedConnection ρ A) U :=
  contDiffOn_pi.2 fun i => (ρ ∘L piLpProj (InfinitesimalGaugeAlgebra r s) i).contDiff.comp_contDiffOn hA

end
end PiLpDiagonalAction

open PiLpDiagonalAction in
theorem existsDiagonalRepresentation_of_covariantDerivCommutator [Fact CovariantDerivCommutatorIdentities] : ExistsDiagonalRepresentation := by
  intro r s n W _ _ _ act ρ hact hρ
  refine ⟨fun g => piLpDiagonalCLM (W := W) n (act g), piLpDiagonalCLM (W := W) n ∘L ρ, isSmoothOrthogonalAction_piLpDiagonalCLM n hact, isSkewAdjointRepresentation_piLpDiagonalCLM n hρ,
    fun _ _ _ => rfl, fun _ _ _ => rfl, ?_⟩
  intro e U A ψ he hA hψ x hx
  have hc : ∀ (I : List (Fin 4)) (b : Fin n),
      iteratedCovariantDerivAlong e (associatedConnection (piLpDiagonalCLM (W := W) n ∘L ρ) A) I ψ x b = iteratedCovariantDerivAlong e (associatedConnection ρ A) I (fun y => ψ y b) x := fun I b =>
    (WeightLinearity.iteratedCovariantDerivAlong_map (Γ := associatedConnection (piLpDiagonalCLM (W := W) n ∘L ρ) A) (Γ' := associatedConnection ρ A) (piLpProj W b) he
      (contDiffOn_associatedConnection (piLpDiagonalCLM (W := W) n ∘L ρ) hA) hψ (fun _ _ _ => rfl) I hx).symm
  refine ⟨hc, fun k => ?_⟩
  simp only [iteratedCovariantDerivNormSq, PiLp.norm_sq_eq_of_L2, hc]
  exact Finset.sum_comm

instance instFactExistsDiagonalRepresentation [Fact CovariantDerivCommutatorIdentities] : Fact ExistsDiagonalRepresentation := ⟨existsDiagonalRepresentation_of_covariantDerivCommutator⟩

end MonopoleEquations
