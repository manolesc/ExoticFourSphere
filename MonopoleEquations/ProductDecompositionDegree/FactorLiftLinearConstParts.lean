import MonopoleEquations.ProductDecompositionDegree.FactorPositiveNegativeActions
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace FactorRestrictionExtension
def compLeftRightL {E F F' G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : F →L[ℝ] G) (h : E →L[ℝ] F') : (F' →L[ℝ] F) →L[ℝ] (E →L[ℝ] G) :=
  ContinuousLinearMap.compL ℝ E F G f ∘L (ContinuousLinearMap.compL ℝ E F' F).flip h
theorem sandwich_apply {E F F' G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : F →L[ℝ] G) (h : E →L[ℝ] F') (A : F' →L[ℝ] F) : compLeftRightL f h A = f ∘L A ∘L h := rfl

variable {r s s₁ : ℕ} {V V₁ W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {P : QuaternionicRepresentation r s V} {P₁ : QuaternionicRepresentation r s₁ V₁} {Q : QuaternionicRepresentation r s W} {σ : Fin s₁ → Fin s}
  {ι : V₁ →L[ℝ] V} {ρ : V →L[ℝ] V₁} {ι' : W →L[ℝ] V} {ρ' : V →L[ℝ] W} {b₀ : Fin s}

def liftLinearPart (σ : Fin s₁ → Fin s) (ι : V₁ →L[ℝ] V) (ρ : V →L[ℝ] V₁) (ι' : W →L[ℝ] V) (ρ' : V →L[ℝ] W)
    (l : GaugeAmbientAlgebra r s₁ →L[ℝ] W →L[ℝ] W) (w : FibreAlgebra r s₁ V₁) : FibreAlgebra r s V :=
  FibreAlgebra.mk (extendByConst σ 0 w.gaugePart) (InfinitesimalGaugeAlgebra.extendByZero σ ∘L w.adjointPart ∘L InfinitesimalGaugeAlgebra.restrict σ) (ι ∘L w.positivePart ∘L ρ + ι' ∘L l w.gaugePart ∘L ρ')
    (ι ∘L w.negativePart ∘L ρ + ι' ∘L l w.gaugePart ∘L ρ')

def liftConstPart (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (b₀ : Fin s) : FibreAlgebra r s V :=
  FibreAlgebra.mk (0, Pi.single b₀ 1) ((InfinitesimalGaugeAlgebra.circleFactorCoord b₀).smulRight (InfinitesimalGaugeAlgebra.basisVector (.inr b₀))) 0 0

theorem exists_continuousLinearMap_eq_restrict (hW : FibreAlgebraOperationsContinuousLinear) (hP : P.IsQuaternionicUnitary) (hP₁ : P₁.IsQuaternionicUnitary) :
    ∃ L : FibreAlgebra r s V →L[ℝ] FibreAlgebra r s₁ V₁, ∀ w, L w = FibreAlgebra.restrict σ ι ρ w := by
  obtain ⟨-, -, -, -, ⟨La, ha⟩, ⟨Lp, hp⟩, ⟨Lm, hm⟩, ⟨Lg, hg⟩, -⟩ := hW r s V P hP
  obtain ⟨-, -, -, -, -, -, -, -, ⟨Lmk, hmk⟩, -⟩ := hW r s₁ V₁ P₁ hP₁
  refine ⟨Lmk ∘L ((restrictCLM σ ∘L Lg).prod ((compLeftRightL (InfinitesimalGaugeAlgebra.restrict σ) (InfinitesimalGaugeAlgebra.extendByZero σ) ∘L La).prod
    ((compLeftRightL ρ ι ∘L Lp).prod (compLeftRightL ρ ι ∘L Lm)))), fun w => ?_⟩
  rw [ContinuousLinearMap.comp_apply, hmk]
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply, hg, ha, hp, hm, sandwich_apply,
    restrictCLM_apply]
  rfl

theorem exists_continuousLinearMap_eq_liftLinearPart (hW : FibreAlgebraOperationsContinuousLinear) (hP : P.IsQuaternionicUnitary) (hP₁ : P₁.IsQuaternionicUnitary) (l : GaugeAmbientAlgebra r s₁ →L[ℝ] W →L[ℝ] W) :
    ∃ L : FibreAlgebra r s₁ V₁ →L[ℝ] FibreAlgebra r s V, ∀ w, L w = liftLinearPart σ ι ρ ι' ρ' l w := by
  obtain ⟨-, -, -, -, ⟨La, ha⟩, ⟨Lp, hp⟩, ⟨Lm, hm⟩, ⟨Lg, hg⟩, -⟩ := hW r s₁ V₁ P₁ hP₁
  obtain ⟨-, -, -, -, -, -, -, -, ⟨Lmk, hmk⟩, -⟩ := hW r s V P hP
  refine ⟨Lmk ∘L ((extendByZeroCLM σ ∘L Lg).prod ((compLeftRightL (InfinitesimalGaugeAlgebra.extendByZero σ) (InfinitesimalGaugeAlgebra.restrict σ) ∘L La).prod
    ((compLeftRightL ι ρ ∘L Lp + compLeftRightL ι' ρ' ∘L (l ∘L Lg)).prod (compLeftRightL ι ρ ∘L Lm + compLeftRightL ι' ρ' ∘L (l ∘L Lg))))), fun w => ?_⟩
  rw [ContinuousLinearMap.comp_apply, hmk]
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
    hg, ha, hp, hm, sandwich_apply, extendByZeroCLM_apply]
  rfl

theorem parts_restrict (hW : FibreAlgebraOperationsContinuousLinear) (hP₁ : P₁.IsQuaternionicUnitary) (w : FibreAlgebra r s V) :
    (FibreAlgebra.restrict σ ι ρ w).gaugePart = GaugeAmbientAlgebra.restrict σ w.gaugePart ∧ (FibreAlgebra.restrict σ ι ρ w).adjointPart = InfinitesimalGaugeAlgebra.restrict σ ∘L w.adjointPart ∘L InfinitesimalGaugeAlgebra.extendByZero σ ∧
    (FibreAlgebra.restrict σ ι ρ w).positivePart = ρ ∘L w.positivePart ∘L ι ∧ (FibreAlgebra.restrict σ ι ρ w).negativePart = ρ ∘L w.negativePart ∘L ι := by
  unfold FibreAlgebra.restrict; exact fibreAlgebra_mk_parts hW hP₁ _ _ _ _

theorem parts_liftLinearPart (hW : FibreAlgebraOperationsContinuousLinear) (hP : P.IsQuaternionicUnitary) (l : GaugeAmbientAlgebra r s₁ →L[ℝ] W →L[ℝ] W) (w : FibreAlgebra r s₁ V₁) :
    (liftLinearPart σ ι ρ ι' ρ' l w).gaugePart = extendByConst σ 0 w.gaugePart ∧ (liftLinearPart σ ι ρ ι' ρ' l w).adjointPart = InfinitesimalGaugeAlgebra.extendByZero σ ∘L w.adjointPart ∘L InfinitesimalGaugeAlgebra.restrict σ ∧
    (liftLinearPart σ ι ρ ι' ρ' l w).positivePart = ι ∘L w.positivePart ∘L ρ + ι' ∘L l w.gaugePart ∘L ρ' ∧
    (liftLinearPart σ ι ρ ι' ρ' l w).negativePart = ι ∘L w.negativePart ∘L ρ + ι' ∘L l w.gaugePart ∘L ρ' := by
  unfold liftLinearPart; exact fibreAlgebra_mk_parts hW hP _ _ _ _

theorem parts_liftConstPart (hW : FibreAlgebraOperationsContinuousLinear) (hP : P.IsQuaternionicUnitary) :
    (liftConstPart V b₀ : FibreAlgebra r s V).gaugePart = (0, Pi.single b₀ 1) ∧ (liftConstPart V b₀ : FibreAlgebra r s V).adjointPart = (InfinitesimalGaugeAlgebra.circleFactorCoord b₀).smulRight (InfinitesimalGaugeAlgebra.basisVector (.inr b₀)) ∧
    (liftConstPart V b₀ : FibreAlgebra r s V).positivePart = 0 ∧ (liftConstPart V b₀ : FibreAlgebra r s V).negativePart = 0 := by
  unfold liftConstPart; exact fibreAlgebra_mk_parts hW hP _ _ _ _

section
variable (hW : FibreAlgebraOperationsContinuousLinear) (hpas : IsSplitWithCircleFactor P P₁ σ ι ρ Q ι' ρ' b₀) (l : GaugeAmbientAlgebra r s₁ →L[ℝ] W →L[ℝ] W)
include hW hpas

theorem restrict_liftLinearPart_add_liftConstPart (w : FibreAlgebra r s₁ V₁) : FibreAlgebra.restrict σ ι ρ (liftLinearPart σ ι ρ ι' ρ' l w + liftConstPart V b₀) = w := by
  have hP := hpas.isQuaternionicUnitary.1
  have hP₁ := hpas.isQuaternionicUnitary.2.1
  have hσ := hpas.isSubrepresentation_base.injective_factorIndex
  have hb := hpas.circleIndex_isCompl_range.1
  obtain ⟨g1, a1, p1, m1⟩ := parts_liftLinearPart (σ := σ) (ι := ι) (ρ := ρ) (ι' := ι') (ρ' := ρ') hW hP l w
  obtain ⟨g0, a0, p0, m0⟩ := parts_liftConstPart (V := V) (b₀ := b₀) hW hP
  obtain ⟨ag, aa, ap, am⟩ := fibreAlgebra_add_parts hW hP (liftLinearPart σ ι ρ ι' ρ' l w) (liftConstPart V b₀)
  obtain ⟨rg, ra, rp, rm⟩ := parts_restrict (σ := σ) (ι := ι) (ρ := ρ) hW hP₁ (liftLinearPart σ ι ρ ι' ρ' l w + liftConstPart V b₀)
  have h0 : GaugeAmbientAlgebra.restrict σ ((0, Pi.single b₀ 1) : GaugeAmbientAlgebra r s) = 0 :=
    Prod.ext rfl (funext fun b' => Pi.single_eq_of_ne (fun h => hb ⟨b', h⟩) _)
  refine fibreAlgebra_ext hW hP₁ ?_ ?_ ?_ ?_
  · rw [rg, ag, g1, g0, restrict_add, restrict_extendByConst hσ, h0, add_zero]
  · rw [ra, aa, a1, a0]
    ext1 ξ
    simp [restrict_extendByZero hσ, circleFactorCoord_extendByZero_of_notMem_range hb]
  · rw [rp, ap, p1, p0]
    ext1 v
    simp [hpas.isSubrepresentation_base.proj_incl, hpas.proj_incl_complement_eq_zero, complementProjection_inclusion_eq_zero hpas.isSubrepresentation_base hpas.isSubrepresentation_complement hpas.proj_incl_complement_eq_zero]
  · rw [rm, am, m1, m0]
    ext1 v
    simp [hpas.isSubrepresentation_base.proj_incl, hpas.proj_incl_complement_eq_zero, complementProjection_inclusion_eq_zero hpas.isSubrepresentation_base hpas.isSubrepresentation_complement hpas.proj_incl_complement_eq_zero]
end

end FactorRestrictionExtension
end MonopoleEquations
