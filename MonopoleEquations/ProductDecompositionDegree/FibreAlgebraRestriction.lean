import MonopoleEquations.ProductDecompositionDegree.ConstantBundleMapRestriction
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace FactorRestrictionExtension
variable {r s s₁ : ℕ} {V V₁ W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {P : QuaternionicRepresentation r s V} {P₁ : QuaternionicRepresentation r s₁ V₁} {σ : Fin s₁ → Fin s}
  {ι : V₁ →L[ℝ] V} {ρ : V →L[ℝ] V₁}

theorem infinitesimalToFibreAlgebra_parts {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {P : QuaternionicRepresentation r s V} (hW : FibreAlgebraOperationsContinuousLinear) (hP : P.IsQuaternionicUnitary) (ξ : InfinitesimalGaugeAlgebra r s) :
    (P.infinitesimalToFibreAlgebra ξ).gaugePart = InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ ∧ (P.infinitesimalToFibreAlgebra ξ).adjointPart = InfinitesimalGaugeAlgebra.bracket ξ ∧ (P.infinitesimalToFibreAlgebra ξ).positivePart = P.infinitesimalAction ξ ∧ (P.infinitesimalToFibreAlgebra ξ).negativePart = P.infinitesimalAction ξ := by
  unfold QuaternionicRepresentation.infinitesimalToFibreAlgebra; exact fibreAlgebra_mk_parts hW hP _ _ _ _

theorem restrict_gaugeToFibreAlgebra (hW : FibreAlgebraOperationsContinuousLinear) (hP : P.IsQuaternionicUnitary) (hP₁ : P₁.IsQuaternionicUnitary) (sub : IsSubrepresentation P₁ P σ ι ρ) (g : GaugeAmbientAlgebra r s) :
    FibreAlgebra.restrict σ ι ρ (P.gaugeToFibreAlgebra g) = P₁.gaugeToFibreAlgebra (GaugeAmbientAlgebra.restrict σ g) := by
  refine fibreAlgebra_ext hW hP₁ ?_ ?_ ?_ ?_
  · rw [(parts_restrict hW hP₁ _).1, (parts_gaugeToFibreAlgebra hW hP g).1, (parts_gaugeToFibreAlgebra hW hP₁ _).1]
  · rw [(parts_restrict hW hP₁ _).2.1, (parts_gaugeToFibreAlgebra hW hP g).2.1, (parts_gaugeToFibreAlgebra hW hP₁ _).2.1]
    ext1 ξ; simp only [ContinuousLinearMap.comp_apply]; rw [restrict_adjointAction, restrict_extendByZero sub.injective_factorIndex]
  · rw [(parts_restrict hW hP₁ _).2.2.1, (parts_gaugeToFibreAlgebra hW hP g).2.2.1, (parts_gaugeToFibreAlgebra hW hP₁ _).2.2.1]
    ext1 v; simp only [ContinuousLinearMap.comp_apply]; rw [sub.groupAction_incl, sub.proj_incl]
  · rw [(parts_restrict hW hP₁ _).2.2.2, (parts_gaugeToFibreAlgebra hW hP g).2.2.2, (parts_gaugeToFibreAlgebra hW hP₁ _).2.2.2]
    ext1 v; simp only [ContinuousLinearMap.comp_apply]; rw [sub.groupAction_incl, sub.proj_incl]

theorem restrict_infinitesimalToFibreAlgebra (hW : FibreAlgebraOperationsContinuousLinear) (hP : P.IsQuaternionicUnitary) (hP₁ : P₁.IsQuaternionicUnitary) (sub : IsSubrepresentation P₁ P σ ι ρ)
    (hr : ∀ ξ v, ρ (P.infinitesimalAction ξ v) = P₁.infinitesimalAction (InfinitesimalGaugeAlgebra.restrict σ ξ) (ρ v)) (ξ : InfinitesimalGaugeAlgebra r s) :
    FibreAlgebra.restrict σ ι ρ (P.infinitesimalToFibreAlgebra ξ) = P₁.infinitesimalToFibreAlgebra (InfinitesimalGaugeAlgebra.restrict σ ξ) := by
  refine fibreAlgebra_ext hW hP₁ ?_ ?_ ?_ ?_
  · rw [(parts_restrict hW hP₁ _).1, (infinitesimalToFibreAlgebra_parts hW hP ξ).1, (infinitesimalToFibreAlgebra_parts hW hP₁ _).1]; rfl
  · rw [(parts_restrict hW hP₁ _).2.1, (infinitesimalToFibreAlgebra_parts hW hP ξ).2.1, (infinitesimalToFibreAlgebra_parts hW hP₁ _).2.1]
    ext1 η; simp only [ContinuousLinearMap.comp_apply]; rw [restrict_bracket, restrict_extendByZero sub.injective_factorIndex]
  · rw [(parts_restrict hW hP₁ _).2.2.1, (infinitesimalToFibreAlgebra_parts hW hP ξ).2.2.1, (infinitesimalToFibreAlgebra_parts hW hP₁ _).2.2.1]
    ext1 v; simp only [ContinuousLinearMap.comp_apply]; rw [hr, sub.proj_incl]
  · rw [(parts_restrict hW hP₁ _).2.2.2, (infinitesimalToFibreAlgebra_parts hW hP ξ).2.2.2, (infinitesimalToFibreAlgebra_parts hW hP₁ _).2.2.2]
    ext1 v; simp only [ContinuousLinearMap.comp_apply]; rw [hr, sub.proj_incl]
end FactorRestrictionExtension

open FactorRestrictionExtension in
theorem fibreAlgebra_restrict_compatible_of_continuousLinear [Fact FibreAlgebraOperationsContinuousLinear] : PassiveBlockFibreAlgebra := by
  intro r s s₁ V _ _ _ V₁ _ _ _ W _ _ _ P P₁ σ ι ρ Q ι' ρ' b₀ hpas
  have hW : FibreAlgebraOperationsContinuousLinear := Fact.out
  have hP := hpas.isQuaternionicUnitary.1
  have hP₁ := hpas.isQuaternionicUnitary.2.1
  have hQ := hpas.isQuaternionicUnitary.2.2
  have hσ := hpas.isSubrepresentation_base.injective_factorIndex
  have hb := hpas.circleIndex_isCompl_range.1
  have hidx := hpas.circleIndex_isCompl_range.2
  have sub := hpas.isSubrepresentation_base
  have sub' := hpas.isSubrepresentation_complement
  have hsum := hpas.incl_proj_add_incl_proj_eq
  have horth := hpas.proj_incl_complement_eq_zero
  have hact := projection_groupAction sub sub' hsum horth
  have hact' := complementProjection_groupAction sub sub' hsum horth
  have hr : ∀ ξ v, ρ (P.infinitesimalAction ξ v) = P₁.infinitesimalAction (InfinitesimalGaugeAlgebra.restrict σ ξ) (ρ v) := fun ξ v =>
    map_fderiv_groupAction_of_intertwining hP hP₁ (restrictCLM σ) rfl ρ hact (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) v
  have hr' : ∀ ξ v, ρ' (P.infinitesimalAction ξ v) = Q.infinitesimalAction ξ (ρ' v) := fun ξ v =>
    map_fderiv_groupAction_of_intertwining hP hQ (ContinuousLinearMap.id ℝ _) rfl ρ' hact' (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) v
  obtain ⟨l, hl⟩ := hpas.exists_groupAction_eq_restrict
  obtain ⟨L', hL'⟩ := exists_continuousLinearMap_eq_restrict (σ := σ) (ι := ι) (ρ := ρ) hW hP hP₁
  obtain ⟨L, hL⟩ := exists_continuousLinearMap_eq_liftLinearPart (σ := σ) (ι := ι) (ρ := ρ) (ι' := ι') (ρ' := ρ') hW hP hP₁ l
  refine ⟨fun ξ => ⟨restrict_extendByZero hσ ξ, circleFactorCoord_extendByZero_of_notMem_range hb ξ, fun η => inner_extendByZero σ ξ η⟩, ⟨restrict_basisVector_inr_of_notMem_range hb, circleFactorCoord_basisVector_inr b₀⟩,
    extendByZero_restrict_add_smul_basisVector hσ hb hidx, complementProjection_inclusion_eq_zero sub sub' horth, fun g v => ⟨hact g v, hact' g v⟩,
    fun a v => ⟨projection_quaternionMul sub sub' hsum horth a v, complementProjection_quaternionMul sub sub' hsum horth a v⟩,
    fun ξ v => ⟨hr ξ v, hr' ξ v⟩, ?_, fun ξ η => ⟨restrict_bracket σ ξ η, circleFactorCoord_bracket b₀ ξ η⟩,
    fun ξ => ⟨restrict_infinitesimalToFibreAlgebra hW hP hP₁ sub hr ξ, restrict_toGaugeAlgebra σ ξ⟩, ?_, fun c ξ => restrict_couplingScale σ c ξ, ⟨L', hL'⟩,
    L, liftConstPart V b₀, fun w => by rw [hL]; exact restrict_liftLinearPart_add_liftConstPart hW hpas l w,
    fun g _ hg1 => by rw [hL]; exact liftLinearPart_gaugeToFibreAlgebra_add_liftConstPart hW hpas hl g hg1,
    fun X _ _ 𝒜 B B₁ hres => ⟨fun L'' hL'' => isConstantBundleMap_restrict hW hpas B B₁ hres L'' hL'',
      isConstantBundleMap_liftLinearPart hW hpas hl B B₁ hres L hL, fun a b x hx => fibreAlgebraCocycle_liftConstPart hW hpas B a b x hx⟩⟩
  · intro g hg ξ
    refine ⟨restrict_adjointAction σ g ξ, ?_, restrict_gaugeToFibreAlgebra hW hP hP₁ sub g⟩
    rw [circleFactorCoord_adjointAction, norm_snd_apply_eq_one hg b₀]; simp
  · intro v w
    refine ⟨ext_inner_right ℝ fun ξ => ?_, fun a => ext_inner_right ℝ fun ξ => ?_⟩
    · rw [inner_add_left, inner_extendByZero, inner_infinitesimalActionDual_eq_inner_infinitesimalAction, inner_infinitesimalActionDual_eq_inner_infinitesimalAction, inner_infinitesimalActionDual_eq_inner_infinitesimalAction, inner_eq_inner_projection_add_inner_complementProjection sub sub' hsum, hr, hr']
    · rw [inner_add_left, inner_extendByZero, QuaternionicRepresentation.inner_polarizedMomentMap, QuaternionicRepresentation.inner_polarizedMomentMap, QuaternionicRepresentation.inner_polarizedMomentMap,
        inner_eq_inner_projection_add_inner_complementProjection sub sub' hsum, projection_quaternionMul sub sub' hsum horth, hr, complementProjection_quaternionMul sub sub' hsum horth, hr']

instance instFactPassiveBlockFibreAlgebra [Fact FibreAlgebraOperationsContinuousLinear] : Fact PassiveBlockFibreAlgebra := ⟨fibreAlgebra_restrict_compatible_of_continuousLinear⟩

end MonopoleEquations
