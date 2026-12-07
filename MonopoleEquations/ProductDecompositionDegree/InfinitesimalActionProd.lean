import MonopoleEquations.ProductDecompositionDegree.OrientedDegreeHomotopyProperties
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace ProductDecompositionProperties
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

theorem infinitesimalAction_prod (h₁ : 𝒢₁.IsAdmissible) (h : 𝒢.IsAdmissible) (hD : D.IsProductDecomposition 𝒢₁ t₁ 𝒢 t) (z : X₁ × Xb × Xs) (ξ : L₁) (f : Lb) :
    (𝒢.infinitesimalAction t z (ξ, f)).1 = 𝒢₁.infinitesimalAction t₁ z.1 ξ ∧ (𝒢.infinitesimalAction t z (ξ, f)).2.1 = D.functionDifferential f := by
  have hφ : HasFDerivAt (fun η => 𝒢.action t (𝒢.expMap η) z) (𝒢.infinitesimalAction t z) 0 := by
    have : ContDiff ℝ ∞ (fun η : L₁ × Lb => 𝒢.action t (𝒢.expMap η) z) :=
      h.contDiff_act_exp.comp ((contDiff_id (𝕜 := ℝ)).prodMk (contDiff_const (c := ((t, z) : ℝ × (X₁ × Xb × Xs)))))
    exact ((this.differentiable (by simp)) 0).hasFDerivAt
  have hψ : HasFDerivAt (fun ξ => 𝒢₁.action t₁ (𝒢₁.expMap ξ) z.1) (𝒢₁.infinitesimalAction t₁ z.1) 0 := by
    have : ContDiff ℝ ∞ (fun ξ : L₁ => 𝒢₁.action t₁ (𝒢₁.expMap ξ) z.1) :=
      h₁.contDiff_act_exp.comp ((contDiff_id (𝕜 := ℝ)).prodMk (contDiff_const (c := ((t₁, z.1) : ℝ × X₁))))
    exact ((this.differentiable (by simp)) 0).hasFDerivAt
  have e1 : (fun η : L₁ × Lb => (𝒢.action t (𝒢.expMap η) z).1) = fun η => 𝒢₁.action t₁ (𝒢₁.expMap η.1) z.1 := by
    funext η; rw [hD.action_eq, (hD.projection_expMap η.1 η.2).1]
  have e2 : (fun η : L₁ × Lb => (𝒢.action t (𝒢.expMap η) z).2.1) = fun η => z.2.1 + D.functionDifferential η.2 := by
    funext η; rw [hD.action_eq, (hD.projection_expMap η.1 η.2).2]
  have k1 : HasFDerivAt (fun η : L₁ × Lb => 𝒢₁.action t₁ (𝒢₁.expMap η.1) z.1)
      (𝒢₁.infinitesimalAction t₁ z.1 ∘L ContinuousLinearMap.fst ℝ L₁ Lb) 0 := by
    have hψ' : HasFDerivAt (fun ξ => 𝒢₁.action t₁ (𝒢₁.expMap ξ) z.1) (𝒢₁.infinitesimalAction t₁ z.1) ((0 : L₁ × Lb).1) := hψ
    exact hψ'.comp (0 : L₁ × Lb) hasFDerivAt_fst
  have k2 : HasFDerivAt (fun η : L₁ × Lb => z.2.1 + D.functionDifferential η.2)
      (D.functionDifferential ∘L ContinuousLinearMap.snd ℝ L₁ Lb) 0 := by
    have k := (hasFDerivAt_const z.2.1 (0 : L₁ × Lb)).add
      (D.functionDifferential.hasFDerivAt.comp (0 : L₁ × Lb) (hasFDerivAt_snd (p := (0 : L₁ × Lb))))
    rw [zero_add] at k
    exact k
  have u1 := (e1 ▸ hφ.fst).unique k1
  have u2 := (e2 ▸ hφ.snd.fst).unique k2
  constructor
  · have := congrArg (fun A => A (ξ, f)) u1; simpa using this
  · have := congrArg (fun A => A (ξ, f)) u2; simpa using this

theorem map_one_and_map_mul (h : 𝒢.IsAdmissible) (hD : D.IsProductDecomposition 𝒢₁ t₁ 𝒢 t) :
    (D.baseTranslation 1 = 0 ∧ D.fiberAction 1 = 1 ∧ D.fiberEquationAction 1 = 1 ∧ (∀ y, 𝒢₁.action t₁ (D.groupProjection 1) y = y) ∧ ∀ g h,
    D.baseTranslation (g * h) = D.baseTranslation g + D.baseTranslation h ∧ D.fiberAction (g * h) = D.fiberAction g ∘L D.fiberAction h ∧ D.fiberEquationAction (g * h) = D.fiberEquationAction g ∘L D.fiberEquationAction h ∧
    ∀ y, 𝒢₁.action t₁ (D.groupProjection (g * h)) y = 𝒢₁.action t₁ (D.groupProjection g) (𝒢₁.action t₁ (D.groupProjection h) y)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := congrArg (fun z : X₁ × Xb × Xs => z.2.1) ((hD.action_eq 1 0).symm.trans (h.act_one t 0))
    simpa using this
  · ext x
    have := congrArg (fun z : X₁ × Xb × Xs => z.2.2) ((hD.action_eq 1 (0, 0, x)).symm.trans (h.act_one t _))
    simpa using this
  · ext y
    have h1 := hD.equationAction_eq 1 ((0, 0, y), 0)
    rw [map_one] at h1
    have := congrArg (fun w : (Y₁ × Yb × Ys) × RealCoordinateSpace 1 => w.1.2.2) h1
    exact this.symm
  · intro y
    have := congrArg (fun z : X₁ × Xb × Xs => z.1) ((hD.action_eq 1 (y, 0, 0)).symm.trans (h.act_one t _))
    simpa using this
  · intro g k
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := congrArg (fun z : X₁ × Xb × Xs => z.2.1) (h.act_mul t g k 0)
      simp only [hD.action_eq] at this
      simpa [add_comm] using this
    · ext x
      have := congrArg (fun z : X₁ × Xb × Xs => z.2.2) (h.act_mul t g k (0, 0, x))
      simp only [hD.action_eq] at this
      simpa using this
    · ext y
      have h1 := hD.equationAction_eq (g * k) ((0, 0, y), 0)
      rw [map_mul] at h1
      change 𝒢.equationAction g (𝒢.equationAction k ((0, 0, y), 0)) = _ at h1
      rw [hD.equationAction_eq k, hD.equationAction_eq g] at h1
      have := congrArg (fun w : (Y₁ × Yb × Ys) × RealCoordinateSpace 1 => w.1.2.2) h1
      exact this.symm
    · intro y
      have := congrArg (fun z : X₁ × Xb × Xs => z.1) (h.act_mul t g k (y, 0, 0))
      simp only [hD.action_eq] at this
      simpa using this
end ProductDecompositionProperties
end MonopoleEquations
