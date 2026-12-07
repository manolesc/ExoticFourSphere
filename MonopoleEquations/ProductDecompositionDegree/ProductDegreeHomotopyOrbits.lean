import MonopoleEquations.ProductDecompositionDegree.ProductDegreeFiniteRankSign
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace ProductDecompositionDegree
open ParametrizedGaugeSystem ContinuousLinearMap

section
variable {X₁ Y₁ L₁ L₁' Xb Yb Lb Lb' Xs Ys G₁ G : Type}
  [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁]
  [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [CompleteSpace Y₁]
  [NormedAddCommGroup L₁] [NormedSpace ℝ L₁] [CompleteSpace L₁]
  [NormedAddCommGroup L₁'] [NormedSpace ℝ L₁'] [CompleteSpace L₁']
  [NormedAddCommGroup Xb] [NormedSpace ℝ Xb] [CompleteSpace Xb]
  [NormedAddCommGroup Yb] [NormedSpace ℝ Yb] [CompleteSpace Yb]
  [NormedAddCommGroup Lb] [NormedSpace ℝ Lb] [CompleteSpace Lb]
  [NormedAddCommGroup Lb'] [NormedSpace ℝ Lb'] [CompleteSpace Lb']
  [NormedAddCommGroup Xs] [NormedSpace ℝ Xs] [CompleteSpace Xs]
  [NormedAddCommGroup Ys] [NormedSpace ℝ Ys] [CompleteSpace Ys]
  [Group G₁] [Group G]
  {D : NonlinearData X₁ L₁ L₁' Xb Yb Lb Lb' Xs Ys G₁ G} {𝒢₁ : ParametrizedGaugeSystem X₁ Y₁ L₁ L₁' G₁} {t₁ : ℝ}
  {𝒢 : ParametrizedGaugeSystem (X₁ × Xb × Xs) ((Y₁ × Yb × Ys) × RealCoordinateSpace 1) (L₁ × Lb) (L₁' × Lb') G} {t : ℝ}

theorem exists_eq_action_of_mem_zeroSet_homotopySystem (hD : D.IsProductDecomposition 𝒢₁ t₁ 𝒢 t) (h₁v : 𝒢₁.IsAdmissible)
    {σ : X₁ → Y₁} {O : Set X₁} {U : Set (ℝ × X₁)} {l : ℝ → X₁ × Xb → Xs →L[ℝ] Ys}
    (hHv : (D.homotopySystem 𝒢 t σ U l).IsAdmissible)
    (hHZ : ∀ s z, (s, z) ∈ (D.homotopySystem 𝒢 t σ U l).zeroSet ↔ (s, z.1) ∈ (𝒢₁.linearPerturbationAt t₁ σ O).zeroSet ∧ D.circleSelfDualDiff z.2.1 = 0 ∧
      (D.fiberOperator (z.1, z.2.1) + l s (z.1, z.2.1)) z.2.2 = 0 ∧ D.spinorInner z.2.2 z.2.2 = D.profileZero)
    {χ : Xb →L[ℝ] Lb} (hχ : ∀ b, D.circleSelfDualDiff b = 0 → b = D.functionDifferential (χ b))
    {q : ℕ} {y : Fin q → X₁} {φ : Fin q → Xs}
    (hyall : ∀ x, ((1 : ℝ), x) ∈ (𝒢₁.linearPerturbationAt t₁ σ O).zeroSet → ∃ i g, x = (𝒢₁.linearPerturbationAt t₁ σ O).action 1 g (y i))
    (hline : ∀ j, D.toLinearPairingData.IsComplexLineKernel (D.fiberOperator (y j, 0) + l 1 (y j, 0)) (φ j) ∧ D.spinorInner (φ j) (φ j) = D.profileZero)
    (z : X₁ × Xb × Xs) (hz : ((1 : ℝ), z) ∈ (D.homotopySystem 𝒢 t σ U l).zeroSet) :
    ∃ i g, z = (D.homotopySystem 𝒢 t σ U l).action 1 g (y i, 0, φ i) := by
  obtain ⟨hz1, -, -, -⟩ := (hHZ 1 z).1 hz
  obtain ⟨i, g₁, hg₁⟩ := hyall z.1 hz1
  obtain ⟨h₁, hh₁⟩ := hD.groupProjection_surjective g₁⁻¹
  have hact : ∀ g w, (D.homotopySystem 𝒢 t σ U l).action 1 g w =
      (𝒢₁.action t₁ (D.groupProjection g) w.1, w.2.1 + D.baseTranslation g, D.fiberAction g w.2.2) := fun g w => hD.action_eq g w
  have e1 : (D.homotopySystem 𝒢 t σ U l).action 1 h₁ z = (y i, z.2.1 + D.baseTranslation h₁, D.fiberAction h₁ z.2.2) := by
    rw [hact, hh₁]
    congr 1
    rw [hg₁]
    show 𝒢₁.action t₁ g₁⁻¹ (𝒢₁.action t₁ g₁ (y i)) = y i
    rw [← h₁v.act_mul, inv_mul_cancel, h₁v.act_one]
  have hw1Z := action_mem_zeroSet _ hHv hz h₁
  rw [e1] at hw1Z
  obtain ⟨-, hdP, -, -⟩ := (hHZ 1 _).1 hw1Z
  have hb' := hχ _ hdP
  obtain ⟨he₂q, he₂β⟩ := hD.projection_expMap 0 (-χ (z.2.1 + D.baseTranslation h₁))
  have e2 : (D.homotopySystem 𝒢 t σ U l).action 1 (𝒢.expMap (0, -χ (z.2.1 + D.baseTranslation h₁))) (y i, z.2.1 + D.baseTranslation h₁, D.fiberAction h₁ z.2.2)
      = (y i, 0, D.fiberAction (𝒢.expMap (0, -χ (z.2.1 + D.baseTranslation h₁))) (D.fiberAction h₁ z.2.2)) := by
    rw [hact]
    show (𝒢₁.action t₁ (D.groupProjection (𝒢.expMap (0, -χ (z.2.1 + D.baseTranslation h₁)))) (y i),
      (z.2.1 + D.baseTranslation h₁) + D.baseTranslation (𝒢.expMap (0, -χ (z.2.1 + D.baseTranslation h₁))), _) = _
    rw [he₂q, he₂β, h₁v.exp_zero, h₁v.act_one, map_neg, ← hb', add_neg_cancel]
  have hw2Z := action_mem_zeroSet _ hHv hw1Z (𝒢.expMap (0, -χ (z.2.1 + D.baseTranslation h₁)))
  rw [e2] at hw2Z
  obtain ⟨-, -, hker, hip⟩ := (hHZ 1 _).1 hw2Z
  obtain ⟨a, b, hab⟩ := ((hline i).1.apply_eq_zero_iff _).1 hker
  have hab' : D.fiberAction (𝒢.expMap (0, -χ (z.2.1 + D.baseTranslation h₁))) (D.fiberAction h₁ z.2.2) = a • φ i + b • D.complexStructure (φ i) := hab
  have hJJ : D.complexStructure (D.complexStructure (φ i)) = - φ i := by
    have := congrArg (fun T => T (φ i)) hD.linearData_spec.complexStructure_sq_eq_neg_one.1; simpa using this
  have hJ : D.spinorInner (φ i) (D.complexStructure (φ i)) = 0 := by
    have h1 := hD.linearData_spec.spinorInner_complexStructure (φ i) (D.complexStructure (φ i))
    rw [hJJ, map_neg, hD.linearData_spec.spinorInner_symm (D.complexStructure (φ i)) (φ i)] at h1
    linarith
  have hsq : a ^ 2 + b ^ 2 = 1 := by
    have hip' : D.spinorInner (D.fiberAction (𝒢.expMap (0, -χ (z.2.1 + D.baseTranslation h₁))) (D.fiberAction h₁ z.2.2))
        (D.fiberAction (𝒢.expMap (0, -χ (z.2.1 + D.baseTranslation h₁))) (D.fiberAction h₁ z.2.2)) = D.profileZero := hip
    rw [hab'] at hip'
    simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul] at hip'
    rw [hD.linearData_spec.spinorInner_symm (D.complexStructure (φ i)) (φ i), hJ, hD.linearData_spec.spinorInner_complexStructure, (hline i).2] at hip'
    have hc := hD.radialProfile_nondegenerate_zero.2.1
    have h3 : (a ^ 2 + b ^ 2 - 1) * D.profileZero = 0 := by linear_combination hip'
    rcases mul_eq_zero.1 h3 with h4 | h4
    · linarith
    · linarith
  obtain ⟨g₃, hg₃q, hg₃β, hg₃S⟩ := hD.exists_fiberAction_eq_circle a b hsq
  have e3 : (D.homotopySystem 𝒢 t σ U l).action 1 g₃ (y i, 0, φ i) =
      (y i, 0, D.fiberAction (𝒢.expMap (0, -χ (z.2.1 + D.baseTranslation h₁))) (D.fiberAction h₁ z.2.2)) := by
    rw [hact]
    show (𝒢₁.action t₁ (D.groupProjection g₃) (y i), (0 : Xb) + D.baseTranslation g₃, D.fiberAction g₃ (φ i)) = _
    rw [hg₃q, hg₃β, hg₃S, h₁v.act_one, add_zero, hab']
    simp
  refine ⟨i, h₁⁻¹ * ((𝒢.expMap (0, -χ (z.2.1 + D.baseTranslation h₁)))⁻¹ * g₃), ?_⟩
  rw [hHv.act_mul, hHv.act_mul, e3, ← eq_action_inv_of_action_eq _ hHv e2, ← eq_action_inv_of_action_eq _ hHv e1]

end
end ProductDecompositionDegree
end MonopoleEquations
