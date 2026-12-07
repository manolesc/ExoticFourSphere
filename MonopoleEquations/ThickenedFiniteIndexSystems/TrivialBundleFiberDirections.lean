import MonopoleEquations.ThickenedFiniteIndexSystems.DegreeProperties
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace TrivialBundleCharts

variable {r : ℕ}

def fiberDirections (r : ℕ) : Submodule ℝ (ℝ × RealCoordinateSpace r) := LinearMap.ker (LinearMap.fst ℝ ℝ (RealCoordinateSpace r))

def fiberLinearEquiv (r : ℕ) : RealCoordinateSpace r ≃ₗ[ℝ] fiberDirections r where
  toFun u := ⟨(0, u), by simp [fiberDirections]⟩
  invFun w := (w : ℝ × RealCoordinateSpace r).2
  map_add' a b := by ext <;> simp
  map_smul' c a := by ext <;> simp
  left_inv u := rfl
  right_inv w := by
    obtain ⟨⟨a, u⟩, hw⟩ := w
    have : a = 0 := by simpa [fiberDirections] using hw
    subst this; rfl

theorem det_eq_det_snd_comp_inr_of_fst_eq (M : (ℝ × RealCoordinateSpace r) →L[ℝ] (ℝ × RealCoordinateSpace r)) (h : ∀ p, (M p).1 = p.1) :
    M.det = (ContinuousLinearMap.snd ℝ ℝ (RealCoordinateSpace r) ∘L M ∘L ContinuousLinearMap.inr ℝ ℝ (RealCoordinateSpace r)).det := by
  have he : fiberDirections r ≤ (fiberDirections r).comap (M : (ℝ × RealCoordinateSpace r) →ₗ[ℝ] (ℝ × RealCoordinateSpace r)) := by
    intro p hp
    simp only [fiberDirections, LinearMap.mem_ker, LinearMap.fst_apply, Submodule.mem_comap] at hp ⊢
    rw [ContinuousLinearMap.coe_coe, h, hp]
  have hQ : (fiberDirections r).mapQ (fiberDirections r) (M : (ℝ × RealCoordinateSpace r) →ₗ[ℝ] (ℝ × RealCoordinateSpace r)) he = LinearMap.id := by
    apply Submodule.linearMap_qext
    refine LinearMap.ext fun p => ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply,
      LinearMap.id_comp]
    rw [Submodule.Quotient.eq]
    simp [fiberDirections, h]
  have hR : (M : (ℝ × RealCoordinateSpace r) →ₗ[ℝ] (ℝ × RealCoordinateSpace r)).restrict he =
      (fiberLinearEquiv r).toLinearMap ∘ₗ
        ((ContinuousLinearMap.snd ℝ ℝ (RealCoordinateSpace r) ∘L M ∘L ContinuousLinearMap.inr ℝ ℝ (RealCoordinateSpace r)) :
          RealCoordinateSpace r →ₗ[ℝ] RealCoordinateSpace r) ∘ₗ (fiberLinearEquiv r).symm.toLinearMap := by
    ext ⟨⟨a, u⟩, hw⟩ : 2
    have ha : a = 0 := by simpa [fiberDirections] using hw
    subst ha
    apply Prod.ext
    · simp [fiberLinearEquiv, h]
    · simp [fiberLinearEquiv]
  rw [ContinuousLinearMap.det, LinearMap.det_eq_det_mul_det (fiberDirections r) _ he, hQ, hR, LinearMap.det_conj,
    LinearMap.det_id, mul_one]

theorem exists_det_neg (hr : 0 < r) : ∃ A : RealCoordinateSpace r →L[ℝ] RealCoordinateSpace r, A.det < 0 := by
  set w : RealCoordinateSpace r := EuclideanSpace.single (⟨0, hr⟩ : Fin r) (1 : ℝ)
  have hw : w ≠ 0 := by
    intro h0
    have := congrArg (fun x : RealCoordinateSpace r => x ⟨0, hr⟩) h0
    simp [w] at this
  refine ⟨((Submodule.span ℝ {w})ᗮ.reflection.toContinuousLinearEquiv : RealCoordinateSpace r →L[ℝ] RealCoordinateSpace r), ?_⟩
  have h1 : Module.finrank ℝ (Submodule.span ℝ {w})ᗮᗮ = 1 := by
    rw [Submodule.orthogonal_orthogonal, finrank_span_singleton hw]
  have := Submodule.det_reflection (𝕜 := ℝ) (Submodule.span ℝ {w})ᗮ
  rw [h1, pow_one] at this
  rw [ContinuousLinearMap.det]
  convert (show (-1 : ℝ) < 0 by norm_num) using 1
  exact this

theorem fibreFderiv_eq_fderiv_comp_inr {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (ψ : ℝ × RealCoordinateSpace r → A) (v : ℝ × RealCoordinateSpace r)
    (h : DifferentiableAt ℝ ψ v) : ParametrizedGaugeSystem.fibreFderiv ψ v = fderiv ℝ ψ v ∘L ContinuousLinearMap.inr ℝ ℝ (RealCoordinateSpace r) := by
  unfold ParametrizedGaugeSystem.fibreFderiv
  have h1 : HasFDerivAt (fun u => ψ (v.1, u)) (fderiv ℝ ψ v ∘L ContinuousLinearMap.inr ℝ ℝ (RealCoordinateSpace r)) v.2 :=
    h.hasFDerivAt.comp v.2 (hasFDerivAt_prodMk_right v.1 v.2)
  exact h1.fderiv

end TrivialBundleCharts
end MonopoleEquations
