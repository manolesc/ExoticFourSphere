import MonopoleEquations.ProductDecompositionDegree.NonlinearSplittingConditions
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentation
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
namespace FactorRestrictionExtension
variable {r s s₁ : ℕ}

theorem restrict_apply (σ : Fin s₁ → Fin s) (ξ : InfinitesimalGaugeAlgebra r s) (α : GaugeAlgebraBasisIndex r s₁) :
    InfinitesimalGaugeAlgebra.restrict σ ξ α = ξ (Sum.map id σ α) := rfl
theorem circleFactorCoord_apply (b : Fin s) (ξ : InfinitesimalGaugeAlgebra r s) : InfinitesimalGaugeAlgebra.circleFactorCoord b ξ = ξ (.inr b) := rfl
theorem basisVector_apply (α β : GaugeAlgebraBasisIndex r s) : (InfinitesimalGaugeAlgebra.basisVector α : InfinitesimalGaugeAlgebra r s) β = if β = α then 1 else 0 := by
  simp [InfinitesimalGaugeAlgebra.basisVector]

theorem inner_extendByZero (σ : Fin s₁ → Fin s) (ξ : InfinitesimalGaugeAlgebra r s₁) (η : InfinitesimalGaugeAlgebra r s) :
    ⟪InfinitesimalGaugeAlgebra.extendByZero σ ξ, η⟫ = ⟪ξ, InfinitesimalGaugeAlgebra.restrict σ η⟫ := by
  conv_rhs => rw [GaugeAlgebraCoordinates.eq_sum_smul_basisVector ξ]
  simp only [InfinitesimalGaugeAlgebra.extendByZero, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply, piLpProj_apply, sum_inner, inner_smul_left]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [real_inner_comm, GaugeAlgebraCoordinates.inner_basisVector, real_inner_comm, GaugeAlgebraCoordinates.inner_basisVector, restrict_apply]

theorem restrict_basisVector_map {σ : Fin s₁ → Fin s} (hσ : Function.Injective σ) (α : GaugeAlgebraBasisIndex r s₁) :
    InfinitesimalGaugeAlgebra.restrict σ (InfinitesimalGaugeAlgebra.basisVector (Sum.map id σ α) : InfinitesimalGaugeAlgebra r s) = InfinitesimalGaugeAlgebra.basisVector α := by
  have hi : Function.Injective (Sum.map id σ : GaugeAlgebraBasisIndex r s₁ → GaugeAlgebraBasisIndex r s) :=
    Sum.map_injective.2 ⟨Function.injective_id, hσ⟩
  ext β
  rw [restrict_apply, basisVector_apply, basisVector_apply]; simp only [hi.eq_iff]

theorem restrict_basisVector_inr_of_notMem_range {σ : Fin s₁ → Fin s} {b₀ : Fin s} (hb : b₀ ∉ Set.range σ) :
    InfinitesimalGaugeAlgebra.restrict σ (InfinitesimalGaugeAlgebra.basisVector (.inr b₀) : InfinitesimalGaugeAlgebra r s) = (0 : InfinitesimalGaugeAlgebra r s₁) := by
  ext β
  rw [restrict_apply, basisVector_apply]
  rcases β with β | b
  · simp
  · have : σ b ≠ b₀ := fun h => hb ⟨b, h⟩
    simp [this]

variable {σ : Fin s₁ → Fin s} {b₀ : Fin s}

theorem extendByZero_apply_map (hσ : Function.Injective σ) (ξ : InfinitesimalGaugeAlgebra r s₁) (α : GaugeAlgebraBasisIndex r s₁) :
    InfinitesimalGaugeAlgebra.extendByZero σ ξ (Sum.map id σ α) = ξ α := by
  rw [← GaugeAlgebraCoordinates.inner_basisVector, inner_extendByZero, restrict_basisVector_map hσ, GaugeAlgebraCoordinates.inner_basisVector]

theorem extendByZero_apply_inr_of_notMem_range (hb : b₀ ∉ Set.range σ) (ξ : InfinitesimalGaugeAlgebra r s₁) : InfinitesimalGaugeAlgebra.extendByZero σ ξ (.inr b₀) = 0 := by
  rw [← GaugeAlgebraCoordinates.inner_basisVector, inner_extendByZero, restrict_basisVector_inr_of_notMem_range hb, inner_zero_right]

theorem restrict_extendByZero (hσ : Function.Injective σ) (ξ : InfinitesimalGaugeAlgebra r s₁) : InfinitesimalGaugeAlgebra.restrict σ (InfinitesimalGaugeAlgebra.extendByZero σ ξ) = ξ := by
  ext α; rw [restrict_apply, extendByZero_apply_map hσ]

theorem circleFactorCoord_extendByZero_of_notMem_range (hb : b₀ ∉ Set.range σ) (ξ : InfinitesimalGaugeAlgebra r s₁) : InfinitesimalGaugeAlgebra.circleFactorCoord b₀ (InfinitesimalGaugeAlgebra.extendByZero σ ξ) = 0 := extendByZero_apply_inr_of_notMem_range hb ξ

theorem circleFactorCoord_basisVector_inr (b₀ : Fin s) : InfinitesimalGaugeAlgebra.circleFactorCoord b₀ (InfinitesimalGaugeAlgebra.basisVector (.inr b₀) : InfinitesimalGaugeAlgebra r s) = 1 := by
  rw [circleFactorCoord_apply, basisVector_apply]; simp

theorem extendByZero_restrict_add_smul_basisVector (hσ : Function.Injective σ) (hb : b₀ ∉ Set.range σ) (hidx : ∀ b, b = b₀ ∨ b ∈ Set.range σ)
    (ξ : InfinitesimalGaugeAlgebra r s) : InfinitesimalGaugeAlgebra.extendByZero σ (InfinitesimalGaugeAlgebra.restrict σ ξ) + InfinitesimalGaugeAlgebra.circleFactorCoord b₀ ξ • InfinitesimalGaugeAlgebra.basisVector (.inr b₀) = ξ := by
  ext β
  rcases β with β | b
  · have := extendByZero_apply_map hσ (InfinitesimalGaugeAlgebra.restrict σ ξ) (.inl β)
    simp only [Sum.map_inl, id] at this
    simp [this, basisVector_apply, restrict_apply]
  · rcases hidx b with rfl | ⟨b', rfl⟩
    · simp [extendByZero_apply_inr_of_notMem_range hb, circleFactorCoord_apply, basisVector_apply]
    · have := extendByZero_apply_map hσ (InfinitesimalGaugeAlgebra.restrict σ ξ) (.inr b')
      simp only [Sum.map_inr] at this
      have hne : σ b' ≠ b₀ := fun h => hb ⟨b', h⟩
      simp [this, basisVector_apply, restrict_apply, hne]

theorem restrict_adjointAction (σ : Fin s₁ → Fin s) (g : GaugeAmbientAlgebra r s) (ξ : InfinitesimalGaugeAlgebra r s) :
    InfinitesimalGaugeAlgebra.restrict σ (InfinitesimalGaugeAlgebra.adjointAction g ξ) = InfinitesimalGaugeAlgebra.adjointAction (GaugeAmbientAlgebra.restrict σ g) (InfinitesimalGaugeAlgebra.restrict σ ξ) := by
  ext (⟨a, k⟩ | b)
  · simp only [restrict_apply, Sum.map_inl, id, InfinitesimalGaugeAlgebra.adjointAction_inl]; try rfl
  · simp only [restrict_apply, Sum.map_inr, InfinitesimalGaugeAlgebra.adjointAction_inr]; try rfl

theorem circleFactorCoord_adjointAction (b₀ : Fin s) (g : GaugeAmbientAlgebra r s) (ξ : InfinitesimalGaugeAlgebra r s) :
    InfinitesimalGaugeAlgebra.circleFactorCoord b₀ (InfinitesimalGaugeAlgebra.adjointAction g ξ) = ‖g.2 b₀‖ ^ 2 * InfinitesimalGaugeAlgebra.circleFactorCoord b₀ ξ := InfinitesimalGaugeAlgebra.adjointAction_inr g ξ b₀

theorem adjointAction_extendByZero (hσ : Function.Injective σ) (hb : b₀ ∉ Set.range σ) (hidx : ∀ b, b = b₀ ∨ b ∈ Set.range σ)
    (g : GaugeAmbientAlgebra r s) (η : InfinitesimalGaugeAlgebra r s₁) : InfinitesimalGaugeAlgebra.adjointAction g (InfinitesimalGaugeAlgebra.extendByZero σ η) = InfinitesimalGaugeAlgebra.extendByZero σ (InfinitesimalGaugeAlgebra.adjointAction (GaugeAmbientAlgebra.restrict σ g) η) := by
  rw [← extendByZero_restrict_add_smul_basisVector hσ hb hidx (InfinitesimalGaugeAlgebra.adjointAction g (InfinitesimalGaugeAlgebra.extendByZero σ η)), restrict_adjointAction, restrict_extendByZero hσ, circleFactorCoord_adjointAction, circleFactorCoord_extendByZero_of_notMem_range hb]; simp

theorem restrict_bracket (σ : Fin s₁ → Fin s) (ξ η : InfinitesimalGaugeAlgebra r s) :
    InfinitesimalGaugeAlgebra.restrict σ (InfinitesimalGaugeAlgebra.bracket ξ η) = InfinitesimalGaugeAlgebra.bracket (InfinitesimalGaugeAlgebra.restrict σ ξ) (InfinitesimalGaugeAlgebra.restrict σ η) := by
  ext (⟨a, k⟩ | b)
  · simp only [restrict_apply, Sum.map_inl, id, InfinitesimalGaugeAlgebra.bracket_inl]; try rfl
  · simp only [restrict_apply, Sum.map_inr, InfinitesimalGaugeAlgebra.bracket_inr]

theorem circleFactorCoord_bracket (b : Fin s) (ξ η : InfinitesimalGaugeAlgebra r s) : InfinitesimalGaugeAlgebra.circleFactorCoord b (InfinitesimalGaugeAlgebra.bracket ξ η) = 0 := InfinitesimalGaugeAlgebra.bracket_inr ξ η b

theorem restrict_toGaugeAlgebra (σ : Fin s₁ → Fin s) (ξ : InfinitesimalGaugeAlgebra r s) : GaugeAmbientAlgebra.restrict σ (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) = InfinitesimalGaugeAlgebra.toGaugeAlgebra (InfinitesimalGaugeAlgebra.restrict σ ξ) := rfl

theorem restrict_couplingScale (σ : Fin s₁ → Fin s) (c : GaugeFactor r s → ℝ) (ξ : InfinitesimalGaugeAlgebra r s) :
    InfinitesimalGaugeAlgebra.restrict σ (InfinitesimalGaugeAlgebra.couplingScale c ξ) = InfinitesimalGaugeAlgebra.couplingScale (c ∘ GaugeFactor.inclusion σ) (InfinitesimalGaugeAlgebra.restrict σ ξ) := by
  ext (⟨a, k⟩ | b) <;> rfl

def restrictCLM (σ : Fin s₁ → Fin s) : GaugeAmbientAlgebra r s →L[ℝ] GaugeAmbientAlgebra r s₁ := LinearMap.toContinuousLinearMap
  { toFun := GaugeAmbientAlgebra.restrict σ, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
theorem restrictCLM_apply (σ : Fin s₁ → Fin s) (g : GaugeAmbientAlgebra r s) : restrictCLM σ g = GaugeAmbientAlgebra.restrict σ g := rfl
theorem restrict_mul (σ : Fin s₁ → Fin s) (g h : GaugeAmbientAlgebra r s) : GaugeAmbientAlgebra.restrict σ (g * h) = GaugeAmbientAlgebra.restrict σ g * GaugeAmbientAlgebra.restrict σ h := rfl
theorem restrict_one (σ : Fin s₁ → Fin s) : GaugeAmbientAlgebra.restrict σ (1 : GaugeAmbientAlgebra r s) = 1 := rfl
theorem restrict_star (σ : Fin s₁ → Fin s) (g : GaugeAmbientAlgebra r s) : GaugeAmbientAlgebra.restrict σ (star g) = star (GaugeAmbientAlgebra.restrict σ g) := rfl
theorem restrict_add (σ : Fin s₁ → Fin s) (g h : GaugeAmbientAlgebra r s) : GaugeAmbientAlgebra.restrict σ (g + h) = GaugeAmbientAlgebra.restrict σ g + GaugeAmbientAlgebra.restrict σ h := rfl

open Classical in
def extendByConst (σ : Fin s₁ → Fin s) (c : ℂ) (h : GaugeAmbientAlgebra r s₁) : GaugeAmbientAlgebra r s :=
  (h.1, fun b => if hb : ∃ b', σ b' = b then h.2 hb.choose else c)

theorem extendByConst_snd_apply_image (hσ : Function.Injective σ) (c : ℂ) (h : GaugeAmbientAlgebra r s₁) (b' : Fin s₁) :
    (extendByConst σ c h).2 (σ b') = h.2 b' := by
  have hex : ∃ x, σ x = σ b' := ⟨b', rfl⟩
  simp only [extendByConst]; rw [dif_pos hex]; exact congrArg h.2 (hσ hex.choose_spec)

theorem extendByConst_snd_apply_of_not_mem_range (hb : b₀ ∉ Set.range σ) (c : ℂ) (h : GaugeAmbientAlgebra r s₁) : (extendByConst σ c h).2 b₀ = c := by
  simp only [extendByConst]; rw [dif_neg]; rintro ⟨b', hb'⟩; exact hb ⟨b', hb'⟩

theorem restrict_extendByConst (hσ : Function.Injective σ) (c : ℂ) (h : GaugeAmbientAlgebra r s₁) : GaugeAmbientAlgebra.restrict σ (extendByConst σ c h) = h :=
  Prod.ext rfl (funext fun b' => extendByConst_snd_apply_image hσ c h b')

theorem gaugeAmbientAlgebra_ext_of_cover (hidx : ∀ b, b = b₀ ∨ b ∈ Set.range σ) {g g' : GaugeAmbientAlgebra r s} (h1 : g.1 = g'.1)
    (h0 : g.2 b₀ = g'.2 b₀) (h2 : ∀ b', g.2 (σ b') = g'.2 (σ b')) : g = g' :=
  Prod.ext h1 (funext fun b => by rcases hidx b with rfl | ⟨b', rfl⟩; exacts [h0, h2 b'])

def extendByZeroCLM (σ : Fin s₁ → Fin s) : GaugeAmbientAlgebra r s₁ →L[ℝ] GaugeAmbientAlgebra r s := LinearMap.toContinuousLinearMap
  { toFun := extendByConst σ 0
    map_add' := fun x y => Prod.ext rfl (funext fun b => by
      simp only [extendByConst, Prod.snd_add, Pi.add_apply]; split_ifs <;> simp)
    map_smul' := fun c x => Prod.ext rfl (funext fun b => by
      simp only [extendByConst, Prod.smul_snd, Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp) }
theorem extendByZeroCLM_apply (σ : Fin s₁ → Fin s) (h : GaugeAmbientAlgebra r s₁) : extendByZeroCLM σ h = extendByConst σ 0 h := rfl

theorem extendByConst_zero_restrict_conj (hσ : Function.Injective σ) (hb : b₀ ∉ Set.range σ)
    (hidx : ∀ b, b = b₀ ∨ b ∈ Set.range σ) (g : GaugeAmbientAlgebra r s) (h : GaugeAmbientAlgebra r s₁) :
    extendByConst σ 0 (GaugeAmbientAlgebra.restrict σ g * h * GaugeAmbientAlgebra.restrict σ (star g)) = g * extendByConst σ 0 h * star g := by
  refine gaugeAmbientAlgebra_ext_of_cover hidx rfl ?_ ?_
  · simp [extendByConst_snd_apply_of_not_mem_range hb]
  · intro b'; simp only [Prod.snd_mul, Prod.snd_star, Pi.mul_apply, Pi.star_apply, extendByConst_snd_apply_image hσ]; rfl

end FactorRestrictionExtension
end MonopoleEquations
