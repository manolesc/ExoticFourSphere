import MonopoleEquations.ThickenedFiniteIndexSystems.Thickening
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace FramedChartExistence
open ParametrizedGaugeSystem EquivariantKernelBundle

theorem exists_det_ne_zero_not_pos (r : ℕ) (hr : 0 < r) : ∃ A : RealCoordinateSpace r →L[ℝ] RealCoordinateSpace r, A.det ≠ 0 ∧ ¬ 0 < A.det := by
  set e : RealCoordinateSpace r := EuclideanSpace.single (⟨0, hr⟩ : Fin r) (1 : ℝ)
  have he : e ≠ 0 := by
    intro h
    have := congrArg (fun w : RealCoordinateSpace r => w (⟨0, hr⟩ : Fin r)) h
    simp [e] at this
  set K : Submodule ℝ (RealCoordinateSpace r) := (Submodule.span ℝ {e})ᗮ
  have hK : Module.finrank ℝ Kᗮ = 1 := by
    show Module.finrank ℝ (Submodule.span ℝ {e})ᗮᗮ = 1
    rw [Submodule.orthogonal_orthogonal]
    exact finrank_span_singleton (K := ℝ) he
  refine ⟨K.reflection.toContinuousLinearEquiv.toContinuousLinearMap, ?_⟩
  have hd : (K.reflection.toContinuousLinearEquiv.toContinuousLinearMap).det = -1 := by
    change LinearMap.det K.reflection.toLinearMap = -1
    rw [Submodule.det_reflection, hK, pow_one]
  rw [hd]; norm_num

section
variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup L'] [NormedSpace ℝ L']
  [Group G]

theorem orientationSign_eq_one_or_eq_neg_one (𝒢 : ParametrizedGaugeSystem X Y L L' G) {r : ℕ} (R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace r) (t : ℝ) (x : X)
    (v : RealCoordinateSpace r →L[ℝ] X) : 𝒢.orientationSign R t x v = 1 ∨ 𝒢.orientationSign R t x v = -1 := by
  unfold ParametrizedGaugeSystem.orientationSign; split_ifs <;> simp
end

theorem fibreFderiv_eq_fderiv_comp_inr {r : ℕ} {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (ψ : ℝ × RealCoordinateSpace r → A)
    (v : ℝ × RealCoordinateSpace r) (h : DifferentiableAt ℝ ψ v) :
    fibreFderiv ψ v = fderiv ℝ ψ v ∘L ContinuousLinearMap.inr ℝ ℝ (RealCoordinateSpace r) := by
  unfold ParametrizedGaugeSystem.fibreFderiv
  have h1 : HasFDerivAt (fun u : RealCoordinateSpace r => (v.1, u)) (ContinuousLinearMap.inr ℝ ℝ (RealCoordinateSpace r)) v.2 :=
    hasFDerivAt_prodMk_right v.1 v.2
  have h2 : HasFDerivAt ψ (fderiv ℝ ψ v) (v.1, v.2) := h.hasFDerivAt
  exact (h2.comp v.2 h1).fderiv

theorem continuousOn_fibreFderiv {r : ℕ} {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (ψ : ℝ × RealCoordinateSpace r → A)
    (V : Set (ℝ × RealCoordinateSpace r)) (hψ : ContDiffOn ℝ ∞ ψ V) (hV : IsOpen V) : ContinuousOn (fibreFderiv ψ) V := by
  have hc : ContinuousOn (fun v => fderiv ℝ ψ v ∘L ContinuousLinearMap.inr ℝ ℝ (RealCoordinateSpace r)) V :=
    (hψ.continuousOn_fderiv_of_isOpen hV (by simp)).clm_comp continuousOn_const
  refine hc.congr fun v hv => fibreFderiv_eq_fderiv_comp_inr ψ v ?_
  exact (hψ.differentiableOn (by simp)).differentiableAt (hV.mem_nhds hv)

end FramedChartExistence
end MonopoleEquations
