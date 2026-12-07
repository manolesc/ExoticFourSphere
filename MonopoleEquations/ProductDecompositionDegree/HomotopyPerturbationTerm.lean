import MonopoleEquations.ProductDecompositionDegree.OrientedDegreeHomotopyProperties
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace HomotopySystemPerturbation
open ParametrizedGaugeSystem ContinuousLinearMap

variable {X₁ Y₁ L₁ L₁' Xb Yb Lb Lb' Xs Ys G₁ G : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
  [CompleteSpace X₁] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [CompleteSpace Y₁]
  [NormedAddCommGroup L₁] [NormedSpace ℝ L₁] [CompleteSpace L₁]
  [NormedAddCommGroup L₁'] [NormedSpace ℝ L₁'] [CompleteSpace L₁']
  [NormedAddCommGroup Xb] [NormedSpace ℝ Xb] [CompleteSpace Xb]
  [NormedAddCommGroup Yb] [NormedSpace ℝ Yb] [CompleteSpace Yb]
  [NormedAddCommGroup Lb] [NormedSpace ℝ Lb] [CompleteSpace Lb]
  [NormedAddCommGroup Lb'] [NormedSpace ℝ Lb'] [CompleteSpace Lb']
  [NormedAddCommGroup Xs] [NormedSpace ℝ Xs] [CompleteSpace Xs]
  [NormedAddCommGroup Ys] [NormedSpace ℝ Ys] [CompleteSpace Ys] [Group G₁] [Group G]
  {D : NonlinearData X₁ L₁ L₁' Xb Yb Lb Lb' Xs Ys G₁ G} {𝒢₁ : ParametrizedGaugeSystem X₁ Y₁ L₁ L₁' G₁} {t₁ : ℝ}
  {𝒢 : ParametrizedGaugeSystem (X₁ × Xb × Xs) ((Y₁ × Yb × Ys) × RealCoordinateSpace 1) (L₁ × Lb) (L₁' × Lb') G} {t : ℝ}
  {σ : X₁ → Y₁} {O : Set X₁} {U : Set (ℝ × X₁)} {l : ℝ → X₁ × Xb → Xs →L[ℝ] Ys}

theorem ne_zero_iff_spinorInner_pos (hD : D.IsProductDecomposition 𝒢₁ t₁ 𝒢 t) (x : Xs) : x ≠ 0 ↔ 0 < D.spinorInner x x := by
  refine ⟨hD.linearData_spec.inner_pos_of_ne_zero.1 x, fun h h0 => ?_⟩
  subst h0; simp at h

theorem mem_of_mem_operatorDomain (hOp : D.IsEquivariantOperatorFamily 𝒢₁ t₁ σ O U l) {s : ℝ} {y : X₁} (h : (s, y) ∈ U) : y ∈ O := (hOp.subset_univ_prod h).2

theorem mem_domain_of_mem_homotopySystem_domain [Fact ProductStructureProperties] {R₁ : ℝ → X₁ →L[ℝ] (Y₁ × L₁') × RealCoordinateSpace 0}
    {R : ℝ → (X₁ × Xb × Xs) →L[ℝ] (((Y₁ × Yb × Ys) × RealCoordinateSpace 1) × (L₁' × Lb')) × RealCoordinateSpace 0}
    (hG₁ : 𝒢₁.IsOrientedIndexZero R₁) (hG : 𝒢.IsOrientedIndexZero R) (hD : D.IsProductDecomposition 𝒢₁ t₁ 𝒢 t) (hF : D.IsAdmissiblePerturbation 𝒢₁ t₁ σ O)
    (hOp : D.IsEquivariantOperatorFamily 𝒢₁ t₁ σ O U l) {s : ℝ} {z : X₁ × Xb × Xs} (h : (s, z) ∈ (D.homotopySystem 𝒢 t σ U l).domain) :
    (t, z) ∈ 𝒢.domain := by
  obtain ⟨hU, hx, -⟩ := h
  have hy := hF.subset_domain _ (mem_of_mem_operatorDomain hOp hU)
  exact ((Fact.out : ProductStructureProperties) X₁ Y₁ L₁ L₁' Xb Yb Lb Lb' Xs Ys G₁ G D 𝒢₁ t₁ 𝒢 t R₁ R hG₁ hG hD).2.1
    z hy.2 hy.1 hx

theorem isOpen_homotopySystem_domain (hOp : D.IsEquivariantOperatorFamily 𝒢₁ t₁ σ O U l) : IsOpen (D.homotopySystem 𝒢 t σ U l).domain := by
  show IsOpen ({p : ℝ × X₁ × Xb × Xs | (p.1, p.2.1) ∈ U} ∩
    ({p | p.2.2.2 ≠ 0} ∩ {p | D.spinorInner p.2.2.2 p.2.2.2 < D.profileBound}))
  refine (hOp.isOpenInvariant.1.preimage (by fun_prop)).inter ((isOpen_ne_fun (by fun_prop) (by fun_prop)).inter
    (isOpen_lt (by fun_prop) (by fun_prop)))

theorem action_mem_homotopySystem_domain (hD : D.IsProductDecomposition 𝒢₁ t₁ 𝒢 t) (hOp : D.IsEquivariantOperatorFamily 𝒢₁ t₁ σ O U l) {s : ℝ} {z : X₁ × Xb × Xs} (g : G)
    (h : (s, z) ∈ (D.homotopySystem 𝒢 t σ U l).domain) : (s, 𝒢.action t g z) ∈ (D.homotopySystem 𝒢 t σ U l).domain := by
  obtain ⟨hU, hx, hc⟩ := h
  have hip := (hD.fiberAction_complex_isometric g).2.2 z.2.2 z.2.2
  refine ⟨?_, ?_, ?_⟩
  · rw [hD.action_eq]; exact hOp.isOpenInvariant.2 s z.1 (D.groupProjection g) hU
  · rw [hD.action_eq]; show D.fiberAction g z.2.2 ≠ 0
    rw [ne_zero_iff_spinorInner_pos hD] at hx ⊢; rw [hip]; exact hx
  · rw [hD.action_eq]; show D.spinorInner (D.fiberAction g z.2.2) (D.fiberAction g z.2.2) < D.profileBound
    rw [hip]; exact hc

def perturbationTerm (σ : X₁ → Y₁) (l : ℝ → X₁ × Xb → Xs →L[ℝ] Ys) : ℝ → X₁ × Xb × Xs → (Y₁ × Yb × Ys) × RealCoordinateSpace 1 :=
  fun s z => ((s • σ z.1, 0, l s (z.1, z.2.1) z.2.2), 0)

theorem homotopySystem_eq_retime_add_perturbationTerm : D.homotopySystem 𝒢 t σ U l = (𝒢.reparametrize fun _ => t).withFieldEquation
    (fun s x => (𝒢.reparametrize fun _ => t).fieldEquation s x + perturbationTerm σ l s x) (D.homotopySystem 𝒢 t σ U l).domain := rfl

end HomotopySystemPerturbation
end MonopoleEquations
