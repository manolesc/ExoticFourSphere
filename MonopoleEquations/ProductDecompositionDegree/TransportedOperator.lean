import MonopoleEquations.ProductDecompositionDegree.OrientedDegreeHomotopyProperties
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace TransportedOperator
open ContinuousLinearMap

section
variable {E F H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

lemma isFiniteRankLimit_of_isFiniteRank (hI : ApproximableIsClosedIdeal) (K : E →L[ℝ] F) (h : IsFiniteRank K) : IsFiniteRankLimit K := (hI E F E).1 K h
lemma isFiniteRankLimit_add (hI : ApproximableIsClosedIdeal) (K K' : E →L[ℝ] F) (h : IsFiniteRankLimit K) (h' : IsFiniteRankLimit K') : IsFiniteRankLimit (K + K') :=
  (hI E F E).2.1 K K' h h'
lemma isFiniteRankLimit_smul (hI : ApproximableIsClosedIdeal) (c : ℝ) (K : E →L[ℝ] F) (h : IsFiniteRankLimit K) : IsFiniteRankLimit (c • K) :=
  (hI E F E).2.2.1 c K h
lemma isFiniteRankLimit_clm_comp (hI : ApproximableIsClosedIdeal) (S : F →L[ℝ] H) (K : E →L[ℝ] F) (h : IsFiniteRankLimit K) : IsFiniteRankLimit (S ∘L K) :=
  (hI E F H).2.2.2.2.1 K S h
lemma isFiniteRankLimit_comp_clm (hI : ApproximableIsClosedIdeal) (K : F →L[ℝ] H) (S : E →L[ℝ] F) (h : IsFiniteRankLimit K) : IsFiniteRankLimit (K ∘L S) :=
  (hI E F H).2.2.2.2.2.1 K S h
omit [CompleteSpace E] [CompleteSpace F] in
lemma isFiniteRankLimit_zero : IsFiniteRankLimit (0 : E →L[ℝ] F) := by
  apply subset_closure
  show FiniteDimensional ℝ (LinearMap.range ((0 : E →L[ℝ] F) : E →ₗ[ℝ] F))
  rw [ContinuousLinearMap.toLinearMap_zero, LinearMap.range_zero]
  infer_instance
lemma isFiniteRankLimit_smulRight (hI : ApproximableIsClosedIdeal) (c : E →L[ℝ] ℝ) (v : F) : IsFiniteRankLimit (c.smulRight v) := by
  have : c.smulRight v = (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v) ∘L c := by
    ext u; simp
  rw [this]
  exact isFiniteRankLimit_clm_comp hI _ _ (isFiniteRankLimit_of_isFiniteRank hI c ((hI E ℝ E).2.2.2.2.2.2.2.2 c (Or.inr inferInstance)))
end

variable {X₁ Y₁ L₁ L₁' Xb Yb Lb Lb' Xs Ys G₁ G : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
  [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [NormedAddCommGroup L₁] [NormedSpace ℝ L₁]
  [NormedAddCommGroup L₁'] [NormedSpace ℝ L₁'] [NormedAddCommGroup Xb] [NormedSpace ℝ Xb]
  [NormedAddCommGroup Yb] [NormedSpace ℝ Yb] [NormedAddCommGroup Lb] [NormedSpace ℝ Lb]
  [NormedAddCommGroup Lb'] [NormedSpace ℝ Lb'] [NormedAddCommGroup Xs] [NormedSpace ℝ Xs]
  [NormedAddCommGroup Ys] [NormedSpace ℝ Ys] [Group G₁] [Group G]

structure NonlinearDataHypotheses (D : NonlinearData X₁ L₁ L₁' Xb Yb Lb Lb' Xs Ys G₁ G) (𝒢₁ : ParametrizedGaugeSystem X₁ Y₁ L₁ L₁' G₁) (t₁ : ℝ)
    (e : L₁ × Lb → G) : Prop where
  baseTranslation_one : D.baseTranslation 1 = 0
  fiberAction_one : D.fiberAction 1 = 1
  fiberEquationAction_one : D.fiberEquationAction 1 = 1
  action_groupProjection_one : ∀ y, 𝒢₁.action t₁ (D.groupProjection 1) y = y
  baseTranslation_mul : ∀ g h, D.baseTranslation (g * h) = D.baseTranslation g + D.baseTranslation h
  fiberAction_mul : ∀ g h, D.fiberAction (g * h) = D.fiberAction g ∘L D.fiberAction h
  fiberEquationAction_mul : ∀ g h, D.fiberEquationAction (g * h) = D.fiberEquationAction g ∘L D.fiberEquationAction h
  action_groupProjection_mul : ∀ g h y, 𝒢₁.action t₁ (D.groupProjection (g * h)) y = 𝒢₁.action t₁ (D.groupProjection g) (𝒢₁.action t₁ (D.groupProjection h) y)
  contDiff_fiberAction_comp_expMap : ContDiff ℝ ∞ fun η => D.fiberAction (e η)
  contDiff_fiberEquationAction_comp_expMap : ContDiff ℝ ∞ fun η => D.fiberEquationAction (e η)
  isFiniteRankLimit_fderiv_fiberEquationAction : ∀ η y, IsFiniteRankLimit (fderiv ℝ (fun η' => D.fiberEquationAction (e η') y) η)
  circleSelfDualDiff_baseTranslation : ∀ g, D.circleSelfDualDiff (D.baseTranslation g) = 0
  groupProjection_expMap : ∀ ξ f, D.groupProjection (e (ξ, f)) = 𝒢₁.expMap ξ
  baseTranslation_expMap : ∀ ξ f, D.baseTranslation (e (ξ, f)) = D.functionDifferential f
  fiberActions_comm_complexStructure : ∀ g, D.fiberAction g ∘L D.complexStructure = D.complexStructure ∘L D.fiberAction g ∧ D.fiberEquationAction g ∘L D.targetComplexStructure = D.targetComplexStructure ∘L D.fiberEquationAction g
  fiberAction_eq_scalar_of_action_trivial : ∀ g, (∀ y, 𝒢₁.action t₁ (D.groupProjection g) y = y) → D.baseTranslation g = 0 →
    ∃ a b : ℝ, D.fiberAction g = a • 1 + b • D.complexStructure ∧ D.fiberEquationAction g = a • 1 + b • D.targetComplexStructure
  eq_zero_of_circleSelfDualDiff_codifferential : ∀ b, D.circleSelfDualDiff b = 0 → D.codifferential b = 0 → b = 0
  groupProjection_surjective : Function.Surjective D.groupProjection
  action_sub_action : ∀ g x y, 𝒢₁.action t₁ g x - 𝒢₁.action t₁ g y = 𝒢₁.configurationAction g (x - y)

structure GaugeSlice (𝒢₁ : ParametrizedGaugeSystem X₁ Y₁ L₁ L₁' G₁) (t₁ : ℝ) (y₀ : X₁) (N : Set (ℝ × X₁)) (ξ : ℝ × X₁ → L₁)
    (s : ℝ × X₁ → X₁) : Prop where
  isOpen : IsOpen N
  contDiffOn_coordinate : ContDiffOn ℝ ∞ ξ N
  slice_decomposition : ∀ z ∈ N, (z.1, s z) ∈ N ∧ 𝒢₁.gaugeFixing t₁ y₀ (s z - y₀) = 0 ∧ 𝒢₁.action t₁ (𝒢₁.expMap (ξ z)) (s z) = z.2
  action_trivial_of_mem_slice : ∀ t x g, (t, x) ∈ N → (t, 𝒢₁.action t₁ g x) ∈ N → 𝒢₁.gaugeFixing t₁ y₀ (x - y₀) = 0 →
    𝒢₁.gaugeFixing t₁ y₀ (𝒢₁.action t₁ g x - y₀) = 0 → ∀ y, 𝒢₁.action t₁ g y = y

def SliceRepresentative (D : NonlinearData X₁ L₁ L₁' Xb Yb Lb Lb' Xs Ys G₁ G) (𝒢₁ : ParametrizedGaugeSystem X₁ Y₁ L₁ L₁' G₁) (t₁ : ℝ) (y₀ : X₁)
    (N : Set (ℝ × X₁)) (s : ℝ) (w : X₁ × Xb) (γ : G) : Prop :=
  ∃ y' b, (s, y') ∈ N ∧ 𝒢₁.gaugeFixing t₁ y₀ (y' - y₀) = 0 ∧ D.codifferential b = 0 ∧ w.1 = 𝒢₁.action t₁ (D.groupProjection γ) y' ∧
    w.2 = b + D.baseTranslation γ

open Classical in
def transportedOperator (D : NonlinearData X₁ L₁ L₁' Xb Yb Lb Lb' Xs Ys G₁ G) (𝒢₁ : ParametrizedGaugeSystem X₁ Y₁ L₁ L₁' G₁) (t₁ : ℝ) (y₀ : X₁)
    (N : Set (ℝ × X₁)) (l₀ : Xs →L[ℝ] Ys) (s : ℝ) (w : X₁ × Xb) : Xs →L[ℝ] Ys :=
  if h : ∃ γ, SliceRepresentative D 𝒢₁ t₁ y₀ N s w γ then D.fiberEquationAction h.choose ∘L l₀ ∘L D.fiberAction h.choose⁻¹ else 0

def localTransportedOperator (D : NonlinearData X₁ L₁ L₁' Xb Yb Lb Lb' Xs Ys G₁ G) (e : L₁ × Lb → G) (l₀ : Xs →L[ℝ] Ys)
    (η : L₁ × Lb) : Xs →L[ℝ] Ys :=
  D.fiberEquationAction (e η) ∘L l₀ ∘L Ring.inverse (D.fiberAction (e η))

variable {D : NonlinearData X₁ L₁ L₁' Xb Yb Lb Lb' Xs Ys G₁ G} {𝒢₁ : ParametrizedGaugeSystem X₁ Y₁ L₁ L₁' G₁} {t₁ : ℝ}
  {e : L₁ × Lb → G} (H : NonlinearDataHypotheses D 𝒢₁ t₁ e)
include H

lemma beta_inv (g : G) : D.baseTranslation g⁻¹ = -D.baseTranslation g := by
  have h := H.baseTranslation_mul g⁻¹ g
  rw [inv_mul_cancel, H.baseTranslation_one] at h
  exact eq_neg_of_add_eq_zero_left h.symm
lemma fiberAction_inv_apply_apply (g : G) (x : Xs) : D.fiberAction g⁻¹ (D.fiberAction g x) = x := by
  have h := H.fiberAction_mul g⁻¹ g
  rw [inv_mul_cancel, H.fiberAction_one] at h
  rw [← ContinuousLinearMap.comp_apply, ← h]; rfl
lemma fiberAction_apply_inv_apply (g : G) (x : Xs) : D.fiberAction g (D.fiberAction g⁻¹ x) = x := by
  have h := H.fiberAction_mul g g⁻¹
  rw [mul_inv_cancel, H.fiberAction_one] at h
  rw [← ContinuousLinearMap.comp_apply, ← h]; rfl
lemma action_inv_action (g : G) (y : X₁) : 𝒢₁.action t₁ (D.groupProjection g⁻¹) (𝒢₁.action t₁ (D.groupProjection g) y) = y := by
  rw [← H.action_groupProjection_mul, inv_mul_cancel, H.action_groupProjection_one]
lemma ringInverse_fiberAction (g : G) : Ring.inverse (D.fiberAction g) = D.fiberAction g⁻¹ := by
  let u : (Xs →L[ℝ] Xs)ˣ := ⟨D.fiberAction g, D.fiberAction g⁻¹, by
    rw [ContinuousLinearMap.mul_def, ← H.fiberAction_mul, mul_inv_cancel, H.fiberAction_one], by
    rw [ContinuousLinearMap.mul_def, ← H.fiberAction_mul, inv_mul_cancel, H.fiberAction_one]⟩
  exact Ring.inverse_unit u

variable {y₀ : X₁} {N : Set (ℝ × X₁)} {ξ : ℝ × X₁ → L₁} {sl : ℝ × X₁ → X₁} (hS : GaugeSlice 𝒢₁ t₁ y₀ N ξ sl)
  {l₀ : Xs →L[ℝ] Ys} (hl₀ : l₀ ∘L D.complexStructure = D.targetComplexStructure ∘L l₀)
include hS hl₀

lemma conj_eq_of_sliceRepresentative {s : ℝ} {w : X₁ × Xb} {γ γ' : G} (h : SliceRepresentative D 𝒢₁ t₁ y₀ N s w γ)
    (h' : SliceRepresentative D 𝒢₁ t₁ y₀ N s w γ') :
    D.fiberEquationAction γ ∘L l₀ ∘L D.fiberAction γ⁻¹ = D.fiberEquationAction γ' ∘L l₀ ∘L D.fiberAction γ'⁻¹ := by
  obtain ⟨y', b, hN, hδ, hb, h1, h2⟩ := h
  obtain ⟨y'', b', hN', hδ', hb', h1', h2'⟩ := h'
  have hy : 𝒢₁.action t₁ (D.groupProjection (γ⁻¹ * γ')) y'' = y' := by
    rw [H.action_groupProjection_mul, ← h1', h1, action_inv_action H]
  have htriv := hS.action_trivial_of_mem_slice s y'' (D.groupProjection (γ⁻¹ * γ')) hN' (by rw [hy]; exact hN) hδ' (by rw [hy]; exact hδ)
  have he : b + D.baseTranslation γ = b' + D.baseTranslation γ' := h2.symm.trans h2'
  have hβ : D.baseTranslation (γ⁻¹ * γ') = b - b' := by
    rw [H.baseTranslation_mul, beta_inv H]
    calc -D.baseTranslation γ + D.baseTranslation γ' = -D.baseTranslation γ + (b' + D.baseTranslation γ') - b' := by abel
      _ = -D.baseTranslation γ + (b + D.baseTranslation γ) - b' := by rw [he]
      _ = b - b' := by abel
  have hβ0 : D.baseTranslation (γ⁻¹ * γ') = 0 := H.eq_zero_of_circleSelfDualDiff_codifferential _ (H.circleSelfDualDiff_baseTranslation _) (by rw [hβ, map_sub, hb, hb', sub_zero])
  obtain ⟨a, c, hSa, hTa⟩ := H.fiberAction_eq_scalar_of_action_trivial _ htriv hβ0
  have hγ' : γ' = γ * (γ⁻¹ * γ') := by group
  generalize γ⁻¹ * γ' = k at hSa hTa hγ'
  have hcomm : ∀ v, D.fiberEquationAction k (l₀ v) = l₀ (D.fiberAction k v) := by
    intro v
    have hJ := DFunLike.congr_fun hl₀ v
    simp only [ContinuousLinearMap.comp_apply] at hJ
    rw [hSa, hTa]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply, map_add, map_smul, hJ]
  ext x
  rw [hγ', H.fiberEquationAction_mul, mul_inv_rev, H.fiberAction_mul]
  simp only [ContinuousLinearMap.comp_apply]
  rw [hcomm, fiberAction_apply_inv_apply H]

lemma transportedOperator_eq_of_sliceRepresentative {s : ℝ} {w : X₁ × Xb} {γ : G} (h : SliceRepresentative D 𝒢₁ t₁ y₀ N s w γ) :
    transportedOperator D 𝒢₁ t₁ y₀ N l₀ s w = D.fiberEquationAction γ ∘L l₀ ∘L D.fiberAction γ⁻¹ := by
  have hex : ∃ γ, SliceRepresentative D 𝒢₁ t₁ y₀ N s w γ := ⟨γ, h⟩
  unfold transportedOperator
  rw [dif_pos hex]
  exact conj_eq_of_sliceRepresentative H hS hl₀ hex.choose_spec h

omit hS hl₀ in
lemma sliceRepresentative_action_mul {s : ℝ} {w : X₁ × Xb} {γ : G} (g : G) (h : SliceRepresentative D 𝒢₁ t₁ y₀ N s w γ) :
    SliceRepresentative D 𝒢₁ t₁ y₀ N s (𝒢₁.action t₁ (D.groupProjection g) w.1, w.2 + D.baseTranslation g) (g * γ) := by
  obtain ⟨y', b, hN, hδ, hb, h1, h2⟩ := h
  refine ⟨y', b, hN, hδ, hb, ?_, ?_⟩
  · show 𝒢₁.action t₁ (D.groupProjection g) w.1 = _
    rw [H.action_groupProjection_mul, ← h1]
  · show w.2 + D.baseTranslation g = _
    rw [H.baseTranslation_mul, h2]; abel

omit hS hl₀ in
lemma sliceRepresentative_inv_mul_of_action {s : ℝ} {w : X₁ × Xb} {γ : G} (g : G)
    (h : SliceRepresentative D 𝒢₁ t₁ y₀ N s (𝒢₁.action t₁ (D.groupProjection g) w.1, w.2 + D.baseTranslation g) γ) :
    SliceRepresentative D 𝒢₁ t₁ y₀ N s w (g⁻¹ * γ) := by
  obtain ⟨y', b, hN, hδ, hb, h1, h2⟩ := h
  refine ⟨y', b, hN, hδ, hb, ?_, ?_⟩
  · change 𝒢₁.action t₁ (D.groupProjection g) w.1 = _ at h1
    rw [H.action_groupProjection_mul, ← h1, action_inv_action H]
  · change w.2 + D.baseTranslation g = _ at h2
    rw [H.baseTranslation_mul, beta_inv H]
    calc w.2 = (w.2 + D.baseTranslation g) - D.baseTranslation g := by abel
      _ = _ := by rw [h2]; abel

lemma transportedOperator_action_comp_fiberAction (s : ℝ) (w : X₁ × Xb) (g : G) :
    transportedOperator D 𝒢₁ t₁ y₀ N l₀ s (𝒢₁.action t₁ (D.groupProjection g) w.1, w.2 + D.baseTranslation g) ∘L D.fiberAction g =
      D.fiberEquationAction g ∘L transportedOperator D 𝒢₁ t₁ y₀ N l₀ s w := by
  by_cases h : ∃ γ, SliceRepresentative D 𝒢₁ t₁ y₀ N s w γ
  · obtain ⟨γ, hγ⟩ := h
    rw [transportedOperator_eq_of_sliceRepresentative H hS hl₀ (sliceRepresentative_action_mul H g hγ), transportedOperator_eq_of_sliceRepresentative H hS hl₀ hγ]
    ext x
    simp only [ContinuousLinearMap.comp_apply, H.fiberEquationAction_mul, H.fiberAction_mul, mul_inv_rev, fiberAction_inv_apply_apply H]
  · have h' : ¬ ∃ γ, SliceRepresentative D 𝒢₁ t₁ y₀ N s (𝒢₁.action t₁ (D.groupProjection g) w.1, w.2 + D.baseTranslation g) γ :=
      fun ⟨γ, hγ⟩ => h ⟨_, sliceRepresentative_inv_mul_of_action H g hγ⟩
    unfold transportedOperator
    rw [dif_neg h, dif_neg h']
    simp

omit hS in
lemma transportedOperator_comp_complexStructure (s : ℝ) (w : X₁ × Xb) :
    transportedOperator D 𝒢₁ t₁ y₀ N l₀ s w ∘L D.complexStructure = D.targetComplexStructure ∘L transportedOperator D 𝒢₁ t₁ y₀ N l₀ s w := by
  unfold transportedOperator
  split_ifs with h
  · ext x
    have h1 := DFunLike.congr_fun (H.fiberActions_comm_complexStructure h.choose⁻¹).1 x
    have h2 := DFunLike.congr_fun hl₀ (D.fiberAction h.choose⁻¹ x)
    have h3 := DFunLike.congr_fun (H.fiberActions_comm_complexStructure h.choose).2 (l₀ (D.fiberAction h.choose⁻¹ x))
    simp only [ContinuousLinearMap.comp_apply] at h1 h2 h3 ⊢
    rw [h1, h2, h3]
  · simp

omit hS hl₀ H in
lemma isFiniteRankLimit_transportedOperator [CompleteSpace Xs] [CompleteSpace Ys] (hI : ApproximableIsClosedIdeal) (hf : IsFiniteRank l₀) (s : ℝ) (w : X₁ × Xb) :
    IsFiniteRankLimit (transportedOperator D 𝒢₁ t₁ y₀ N l₀ s w) := by
  unfold transportedOperator
  split_ifs with h
  · exact isFiniteRankLimit_clm_comp hI _ _ (isFiniteRankLimit_comp_clm hI _ _ (isFiniteRankLimit_of_isFiniteRank hI _ hf))
  · exact isFiniteRankLimit_zero

omit hl₀ in
lemma sliceRepresentative_of_mem (χP : Xb →L[ℝ] Lb) (hχP : ∀ b, D.codifferential (b - D.functionDifferential (χP b)) = 0) {s : ℝ} {y : X₁} {b : Xb}
    {g : G} (hz : (s, 𝒢₁.action t₁ (D.groupProjection g) y) ∈ N) :
    SliceRepresentative D 𝒢₁ t₁ y₀ N s (y, b) (g⁻¹ * e (ξ (s, 𝒢₁.action t₁ (D.groupProjection g) y), χP (b - D.baseTranslation g⁻¹))) := by
  obtain ⟨hN, hδ, hact⟩ := hS.slice_decomposition _ hz
  refine ⟨sl (s, 𝒢₁.action t₁ (D.groupProjection g) y), b - D.baseTranslation g⁻¹ - D.functionDifferential (χP (b - D.baseTranslation g⁻¹)), hN, hδ, hχP _, ?_, ?_⟩
  · show y = _
    rw [H.action_groupProjection_mul, H.groupProjection_expMap, hact, action_inv_action H]
  · show b = _
    rw [H.baseTranslation_mul, H.baseTranslation_expMap]; abel

lemma transportedOperator_eq_localTransportedOperator (χP : Xb →L[ℝ] Lb) (hχP : ∀ b, D.codifferential (b - D.functionDifferential (χP b)) = 0) {s : ℝ} {y : X₁} {b : Xb}
    {g : G} (hz : (s, 𝒢₁.action t₁ (D.groupProjection g) y) ∈ N) :
    transportedOperator D 𝒢₁ t₁ y₀ N l₀ s (y, b) =
      D.fiberEquationAction g⁻¹ ∘L localTransportedOperator D e l₀ (ξ (s, 𝒢₁.action t₁ (D.groupProjection g) y), χP (b - D.baseTranslation g⁻¹)) ∘L D.fiberAction g := by
  rw [transportedOperator_eq_of_sliceRepresentative H hS hl₀ (sliceRepresentative_of_mem H hS χP hχP hz)]
  unfold localTransportedOperator
  rw [ringInverse_fiberAction H, mul_inv_rev, inv_inv, H.fiberEquationAction_mul, H.fiberAction_mul]
  ext x
  simp only [ContinuousLinearMap.comp_apply]

end TransportedOperator
end MonopoleEquations
