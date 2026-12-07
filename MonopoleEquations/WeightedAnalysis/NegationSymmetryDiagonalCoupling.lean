import MonopoleEquations.WeightedAnalysis.NegationSymmetryDeformationSplitting
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations.FibreNegationSymmetry
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex

theorem fieldDiagonal_apply_fst (α β γ : ℝ) (u : FieldSpace) (i : Fin 4) : (fieldDiagonal α β γ u).fst i = (![α, β, α, β] i : ℝ) • u.fst i := by
  fin_cases i <;> rfl
theorem fieldDiagonal_apply_snd (α β γ : ℝ) (u : FieldSpace) : (fieldDiagonal α β γ u).snd = γ • u.snd := rfl
theorem equationDiagonal_apply_fst (α β γ : ℝ) (y : EquationSpace) (k : Fin 3) : (equationDiagonal α β γ y).fst k = (![β, α, β] k : ℝ) • y.fst k := by
  fin_cases k <;> rfl
theorem equationDiagonal_apply_snd (α β γ : ℝ) (y : EquationSpace) : (equationDiagonal α β γ y).snd = γ • y.snd := rfl
theorem fieldCouplingScale_apply_fst (a : GaugeFactor 2 2 → ℝ) (u : FieldSpace) (i : Fin 4) : (fieldCouplingScale a u).fst i = InfinitesimalGaugeAlgebra.couplingScale a (u.fst i) := rfl
theorem fieldCouplingScale_apply_snd (a : GaugeFactor 2 2 → ℝ) (u : FieldSpace) : (fieldCouplingScale a u).snd = u.snd := rfl
theorem equationCouplingScale_apply_fst (a : GaugeFactor 2 2 → ℝ) (y : EquationSpace) (k : Fin 3) : (equationCouplingScale a y).fst k = InfinitesimalGaugeAlgebra.couplingScale a (y.fst k) := rfl
theorem equationCouplingScale_apply_snd (a : GaugeFactor 2 2 → ℝ) (y : EquationSpace) : (equationCouplingScale a y).snd = y.snd := rfl
theorem fieldInfinitesimalAction_apply_fst (ξ : GaugeAlgebra) (u : FieldSpace) (i : Fin 4) : (fieldInfinitesimalAction ξ u).fst i = InfinitesimalGaugeAlgebra.bracket ξ (u.fst i) := rfl
theorem fieldInfinitesimalAction_apply_snd (ξ : GaugeAlgebra) (u : FieldSpace) : (fieldInfinitesimalAction ξ u).snd = infinitesimalRepresentation ξ u.snd := rfl

theorem diagonal_comm_negationSymmetry_isAdjointPair_mul (α β γ : ℝ) : fieldDiagonal α β γ ∘L fieldNegationSymmetry = fieldNegationSymmetry ∘L fieldDiagonal α β γ ∧ equationDiagonal α β γ ∘L equationNegationSymmetry = equationNegationSymmetry ∘L equationDiagonal α β γ ∧
    IsAdjointPair (fieldDiagonal α β γ) (fieldDiagonal α β γ) ∧ IsAdjointPair (equationDiagonal α β γ) (equationDiagonal α β γ) ∧ ∀ α' β' γ',
      fieldDiagonal α β γ ∘L fieldDiagonal α' β' γ' = fieldDiagonal (α * α') (β * β') (γ * γ') ∧
      equationDiagonal α β γ ∘L equationDiagonal α' β' γ' = equationDiagonal (α * α') (β * β') (γ * γ') := by
  refine ⟨?_, ?_, fun u v => ?_, fun u v => ?_, fun α' β' γ' => ⟨?_, ?_⟩⟩
  · ext1 u; refine fieldSpace_ext (fun i => ?_) ?_
    · simp only [ContinuousLinearMap.comp_apply, fieldDiagonal_apply_fst, fieldNegationSymmetry_fst, map_smul, smul_comm (![α, β, α, β] i)]
    · simp only [ContinuousLinearMap.comp_apply, fieldDiagonal_apply_snd, fieldNegationSymmetry_snd, map_smul]
  · ext1 u; refine equationSpace_ext (fun i => ?_) ?_
    · simp only [ContinuousLinearMap.comp_apply, equationDiagonal_apply_fst, equationNegationSymmetry_fst, map_smul, smul_comm (![β, α, β] i)]
    · simp only [ContinuousLinearMap.comp_apply, equationDiagonal_apply_snd, equationNegationSymmetry_snd, map_smul]
  · simp only [fieldSpace_inner, fieldDiagonal_apply_fst, fieldDiagonal_apply_snd, real_inner_smul_left, real_inner_smul_right]
  · simp only [equationSpace_inner, equationDiagonal_apply_fst, equationDiagonal_apply_snd, real_inner_smul_left, real_inner_smul_right]
  · ext1 u; refine fieldSpace_ext (fun i => ?_) ?_
    · simp only [ContinuousLinearMap.comp_apply, fieldDiagonal_apply_fst, smul_smul]; fin_cases i <;> simp
    · simp only [ContinuousLinearMap.comp_apply, fieldDiagonal_apply_snd, smul_smul]
  · ext1 u; refine equationSpace_ext (fun i => ?_) ?_
    · simp only [ContinuousLinearMap.comp_apply, equationDiagonal_apply_fst, smul_smul]; fin_cases i <;> simp
    · simp only [ContinuousLinearMap.comp_apply, equationDiagonal_apply_snd, smul_smul]

theorem fieldDiagonal_one_and_equationDiagonal_one : fieldDiagonal 1 1 1 = 1 ∧ equationDiagonal 1 1 1 = 1 := by
  refine ⟨?_, ?_⟩
  · ext1 u; refine fieldSpace_ext (fun i => ?_) ?_
    · rw [fieldDiagonal_apply_fst]; fin_cases i <;> simp
    · rw [fieldDiagonal_apply_snd, one_smul]; rfl
  · ext1 u; refine equationSpace_ext (fun i => ?_) ?_
    · rw [equationDiagonal_apply_fst]; fin_cases i <;> simp
    · rw [equationDiagonal_apply_snd, one_smul]; rfl

theorem exists_continuousLinear_diagonal_infinitesimalAction : (∃ L : ℝ × ℝ × ℝ →L[ℝ] FieldSpace →L[ℝ] FieldSpace, ∀ q, L q = fieldDiagonal q.1 q.2.1 q.2.2) ∧
    (∃ L : ℝ × ℝ × ℝ →L[ℝ] EquationSpace →L[ℝ] EquationSpace, ∀ q, L q = equationDiagonal q.1 q.2.1 q.2.2) ∧
    (∃ L : GaugeAlgebra →L[ℝ] FieldSpace →L[ℝ] FieldSpace, ∀ ξ, L ξ = fieldInfinitesimalAction ξ) := by
  refine ⟨⟨FibreAlgebraLinearMaps.continuousLinearMapOfLinear (fun q : ℝ × ℝ × ℝ => fieldDiagonal q.1 q.2.1 q.2.2) (fun x y => ?_) (fun c x => ?_), fun _ => rfl⟩,
    ⟨FibreAlgebraLinearMaps.continuousLinearMapOfLinear (fun q : ℝ × ℝ × ℝ => equationDiagonal q.1 q.2.1 q.2.2) (fun x y => ?_) (fun c x => ?_), fun _ => rfl⟩,
    ⟨FibreAlgebraLinearMaps.continuousLinearMapOfLinear (fun ξ => fieldInfinitesimalAction ξ) (fun x y => ?_) (fun c x => ?_), fun _ => rfl⟩⟩
  · ext1 u; refine fieldSpace_ext (fun i => ?_) ?_
    · simp only [ContinuousLinearMap.add_apply, WithLp.add_fst, PiLp.add_apply, fieldDiagonal_apply_fst]
      fin_cases i <;> simp [add_smul]
    · simp only [ContinuousLinearMap.add_apply, WithLp.add_snd, fieldDiagonal_apply_snd, Prod.fst_add, Prod.snd_add, add_smul]
  · ext1 u; refine fieldSpace_ext (fun i => ?_) ?_
    · simp only [ContinuousLinearMap.smul_apply, WithLp.smul_fst, PiLp.smul_apply, fieldDiagonal_apply_fst]
      fin_cases i <;> simp [smul_smul]
    · simp only [ContinuousLinearMap.smul_apply, WithLp.smul_snd, fieldDiagonal_apply_snd, Prod.smul_fst, Prod.smul_snd, smul_smul,
        smul_eq_mul]
  · ext1 u; refine equationSpace_ext (fun i => ?_) ?_
    · simp only [ContinuousLinearMap.add_apply, WithLp.add_fst, PiLp.add_apply, equationDiagonal_apply_fst]
      fin_cases i <;> simp [add_smul]
    · simp only [ContinuousLinearMap.add_apply, WithLp.add_snd, equationDiagonal_apply_snd, Prod.fst_add, Prod.snd_add, add_smul]
  · ext1 u; refine equationSpace_ext (fun i => ?_) ?_
    · simp only [ContinuousLinearMap.smul_apply, WithLp.smul_fst, PiLp.smul_apply, equationDiagonal_apply_fst]
      fin_cases i <;> simp [smul_smul]
    · simp only [ContinuousLinearMap.smul_apply, WithLp.smul_snd, equationDiagonal_apply_snd, Prod.smul_fst, Prod.smul_snd, smul_smul,
        smul_eq_mul]
  · ext1 u; refine fieldSpace_ext (fun i => ?_) ?_
    · simp only [ContinuousLinearMap.add_apply, WithLp.add_fst, PiLp.add_apply, fieldInfinitesimalAction_apply_fst, map_add]
    · simp only [ContinuousLinearMap.add_apply, WithLp.add_snd, fieldInfinitesimalAction_apply_snd, map_add]
  · ext1 u; refine fieldSpace_ext (fun i => ?_) ?_
    · simp only [ContinuousLinearMap.smul_apply, WithLp.smul_fst, PiLp.smul_apply, fieldInfinitesimalAction_apply_fst, map_smul]
    · simp only [ContinuousLinearMap.smul_apply, WithLp.smul_snd, fieldInfinitesimalAction_apply_snd, map_smul]

end MonopoleEquations.FibreNegationSymmetry
