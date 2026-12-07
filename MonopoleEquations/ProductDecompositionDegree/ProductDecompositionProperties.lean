import MonopoleEquations.ProductDecompositionDegree.ProductFiberAction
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

theorem exists_fiber_ne_zero (hD : D.IsProductDecomposition 𝒢₁ t₁ 𝒢 t) : ∃ x : Xs, x ≠ 0 := by
  by_contra hne
  push_neg at hne
  have : Subsingleton Xs := ⟨fun a b => (hne a).trans (hne b).symm⟩
  have h2 := (hD.isFiniteIndex_fiberOperator (0, 0)).2.1
  unfold index at h2
  rw [Module.finrank_zero_of_subsingleton] at h2
  omega

theorem circleSelfDualDiff_baseTranslation (h₁ : 𝒢₁.IsAdmissible) (h : 𝒢.IsAdmissible) (hD : D.IsProductDecomposition 𝒢₁ t₁ 𝒢 t)
    (hex : ∃ y ∈ D.zeroNeighborhood, (t₁, y) ∈ 𝒢₁.domain) (g : G) : D.circleSelfDualDiff (D.baseTranslation g) = 0 := by
  obtain ⟨y, hy, hyΩ⟩ := hex
  obtain ⟨x₀, hx₀⟩ := exists_fiber_ne_zero hD
  have lin := hD.linearData_spec
  set p := D.spinorInner x₀ x₀ with hp
  have pp : 0 < p := lin.inner_pos_of_ne_zero.1 x₀ hx₀
  obtain ⟨-, hc2, hc23, -⟩ := hD.radialProfile_nondegenerate_zero
  set s : ℝ := D.profileBound / (D.profileBound + p) with hs
  have s0 : 0 < s := div_pos (by linarith) (by linarith)
  have s1 : s ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have sp : s * p < D.profileBound := by
    rw [hs, div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith
  set x := s • x₀ with hx
  have hxne : x ≠ 0 := smul_ne_zero s0.ne' hx₀
  have hipx : D.spinorInner x x < D.profileBound := by
    have : D.spinorInner x x = s * s * p := by simp [hx, hp, map_smul, smul_eq_mul]; ring
    rw [this]; nlinarith
  set z : X₁ × Xb × Xs := (y, 0, x) with hz
  have hzΩ : (t, z) ∈ 𝒢.domain := mem_domain_of_fiber_ne_zero h₁ h hD z hy hyΩ hxne
  have hF1 := hD.fieldEquation_eq z hy hipx
  have hgz : 𝒢.action t g z = (𝒢₁.action t₁ (D.groupProjection g) y, D.baseTranslation g, D.fiberAction g x) := by rw [hD.action_eq]; simp [hz]
  have hF2 := hD.fieldEquation_eq (𝒢.action t g z) (by rw [hgz]; exact hD.zeroNeighborhood_isOpen_invariant.2 _ _ hy)
    (by rw [hgz]; simpa [(hD.fiberAction_complex_isometric g).2.2] using hipx)
  have hE := h.equation_act t z g hzΩ
  rw [hF2, hD.equationAction_eq, hF1] at hE
  have := congrArg (fun w : (Y₁ × Yb × Ys) × RealCoordinateSpace 1 => w.1.2.1) hE
  simp only [hgz] at this
  simpa [hz] using this

theorem properties_of_isProductDecomposition [Fact ApproximableIsClosedIdeal] [Fact OrbitDirectionsEquivariant] (h₁ : 𝒢₁.IsAdmissible) (h : 𝒢.IsAdmissible) (ha : 𝒢.AdmitsCutoffPerturbation)
    (hD : D.IsProductDecomposition 𝒢₁ t₁ 𝒢 t) :
  (∀ z ξ f, (𝒢.infinitesimalAction t z (ξ, f)).1 = 𝒢₁.infinitesimalAction t₁ z.1 ξ ∧ (𝒢.infinitesimalAction t z (ξ, f)).2.1 = D.functionDifferential f) ∧
  (∀ z : X₁ × Xb × Xs, z.1 ∈ D.zeroNeighborhood → (t₁, z.1) ∈ 𝒢₁.domain → z.2.2 ≠ 0 → (t, z) ∈ 𝒢.domain) ∧
  (D.baseTranslation 1 = 0 ∧ D.fiberAction 1 = 1 ∧ D.fiberEquationAction 1 = 1 ∧ (∀ y, 𝒢₁.action t₁ (D.groupProjection 1) y = y) ∧ ∀ g h,
    D.baseTranslation (g * h) = D.baseTranslation g + D.baseTranslation h ∧ D.fiberAction (g * h) = D.fiberAction g ∘L D.fiberAction h ∧ D.fiberEquationAction (g * h) = D.fiberEquationAction g ∘L D.fiberEquationAction h ∧
    ∀ y, 𝒢₁.action t₁ (D.groupProjection (g * h)) y = 𝒢₁.action t₁ (D.groupProjection g) (𝒢₁.action t₁ (D.groupProjection h) y)) ∧
  (ContDiff ℝ ∞ fun η => D.fiberAction (𝒢.expMap η)) ∧ (ContDiff ℝ ∞ fun η => D.fiberEquationAction (𝒢.expMap η)) ∧
  (∀ η y, IsFiniteRankLimit (fderiv ℝ (fun η' => D.fiberEquationAction (𝒢.expMap η') y) η)) ∧
  ((∃ y ∈ D.zeroNeighborhood, (t₁, y) ∈ 𝒢₁.domain) → ∀ g, D.circleSelfDualDiff (D.baseTranslation g) = 0) :=
  ⟨fun z ξ f => infinitesimalAction_prod h₁ h hD z ξ f, fun z hz hΩ hx => mem_domain_of_fiber_ne_zero h₁ h hD z hz hΩ hx, map_one_and_map_mul h hD,
    (contDiff_fiberAction_and_isFiniteRankLimit h ha hD).1, (contDiff_fiberAction_and_isFiniteRankLimit h ha hD).2.1, (contDiff_fiberAction_and_isFiniteRankLimit h ha hD).2.2, fun hex g => circleSelfDualDiff_baseTranslation h₁ h hD hex g⟩
end ProductDecompositionProperties

theorem nonlinearData_productDecomposition_properties [Fact ApproximableIsClosedIdeal] [Fact OrbitDirectionsEquivariant] : ProductStructureProperties := by
  intro X₁ _ _ _ Y₁ _ _ _ L₁ _ _ _ L₁' _ _ _ Xb _ _ _ Yb _ _ _ Lb _ _ _ Lb' _ _ _ Xs _ _ _ Ys _ _ _
    G₁ G _ _ D 𝒢₁ t₁ 𝒢 t R₁ R hG₁ hG hD
  exact ProductDecompositionProperties.properties_of_isProductDecomposition hG₁.isAdmissible hG.isAdmissible hG.cutoffPerturbable hD

instance instFactProductStructureProperties [Fact ApproximableIsClosedIdeal] [Fact OrbitDirectionsEquivariant] : Fact ProductStructureProperties :=
  ⟨nonlinearData_productDecomposition_properties⟩
end MonopoleEquations
