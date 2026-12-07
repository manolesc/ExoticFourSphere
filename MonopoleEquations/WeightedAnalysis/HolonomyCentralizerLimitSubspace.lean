import MonopoleEquations.WeightedAnalysis.HolonomyCentralizerFixedPoints
open scoped Quaternion RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace HolonomyCentralizer
open PlanarFieldEquations ModelDeformationComplex ModelDeformationComplex.CouplingPath

variable (D : CouplingPath)

theorem exponentsAt_apply (s : ℝ) (i : Fin 4) :
    D.path.exponentsAt s i = D.path.exponentsStart i + Real.smoothTransition s * (D.path.exponentsEnd i - D.path.exponentsStart i) := by
  simp [ParameterPath.exponentsAt]

theorem quaternionFactorCoords_exponentsAt (s : ℝ) (a : Fin 2) :
    quaternionFactorCoords (D.path.exponentsAt s) a = quaternionFactorCoords D.path.exponentsStart a + Real.smoothTransition s * (quaternionFactorCoords D.path.exponentsEnd a - quaternionFactorCoords D.path.exponentsStart a) := by
  fin_cases a <;> simp [quaternionFactorCoords, exponentsAt_apply]

theorem quaternionFactorCoords_sub (d e : Fin 4 → ℝ) (a : Fin 2) : quaternionFactorCoords (d - e) a = quaternionFactorCoords d a - quaternionFactorCoords e a := by
  fin_cases a <;> simp [quaternionFactorCoords]

theorem quaternionFactorCoords_smul (c : ℝ) (d : Fin 4 → ℝ) (a : Fin 2) : quaternionFactorCoords (c • d) a = c * quaternionFactorCoords d a := by
  fin_cases a <;> simp [quaternionFactorCoords]

theorem quaternionFactorCoords_odd_const_and_separated (hD : D.IsAdmissible) (s : ℝ) (a : Fin 2) :
    (∀ n : ℤ, 2 * quaternionFactorCoords (D.path.exponentsAt s) a = 2 * n + 1 → quaternionFactorCoords D.path.exponentsEnd a = quaternionFactorCoords D.path.exponentsStart a) ∧
    (∀ n : ℤ, 2 * quaternionFactorCoords (D.path.exponentsAt s) a = 2 * n + 1 ∨ 1 / 2 ≤ |2 * quaternionFactorCoords (D.path.exponentsAt s) a - (2 * n + 1)|) := by
  have hg := hD.path_isAdmissible
  fin_cases a
  · exact ⟨fun n h => hg.end_eq_start_of_odd 0 (Or.inl rfl) s n h, (hg.admissibleAt s).root_exponents_separated 0 (Or.inl rfl)⟩
  · exact ⟨fun n h => hg.end_eq_start_of_odd 1 (Or.inr rfl) s n h, (hg.admissibleAt s).root_exponents_separated 1 (Or.inr rfl)⟩

theorem mem_gaugeAlgebraLimitSubspace (ξ : GaugeAlgebra) : ξ ∈ D.gaugeAlgebraLimitSubspace ↔
    InfinitesimalGaugeAlgebra.adjointAction (imaginaryUnitGauge * torusExp D.path.exponentsStart Real.pi) ξ = ξ ∧ InfinitesimalGaugeAlgebra.bracket (torusVector (D.path.exponentsEnd - D.path.exponentsStart)) ξ = 0 := by
  simp [CouplingPath.gaugeAlgebraLimitSubspace, Submodule.mem_inf, sub_eq_zero]

theorem mem_gaugeAlgebraLimitSubspace_iff_adjointAction_eq (hD : D.IsAdmissible) (s : ℝ) (ξ : GaugeAlgebra) :
    ξ ∈ D.gaugeAlgebraLimitSubspace ↔ InfinitesimalGaugeAlgebra.adjointAction (imaginaryUnitGauge * torusExp (D.path.exponentsAt s) Real.pi) ξ = ξ := by
  rw [mem_gaugeAlgebraLimitSubspace, adjointAction_holonomy_eq_self_iff, adjointAction_holonomy_eq_self_iff, bracket_torusVector_eq_zero_iff, ← forall_and]
  refine forall_congr' fun a => ?_
  obtain ⟨hcen, hroot⟩ := quaternionFactorCoords_odd_const_and_separated D hD s a
  rw [quaternionFactorCoords_exponentsAt] at hcen hroot ⊢
  rw [quaternionFactorCoords_sub]
  exact adFixedPointEquations_and_commute_iff_of_interpolate hcen hroot

theorem norm_sq_gaugeAlgebra (v : GaugeAlgebra) : ‖v‖ ^ 2 = ∑ a : Fin 2, ∑ k : Fin 3, v (.inl (a, k)) ^ 2 +
    ∑ b : Fin 2, v (.inr b) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, GaugeAlgebraBracketFormulas.inner_def]
  simp [sq]

theorem norm_le_norm_adjointAction_sub_of_orthogonal_fixed (hD : D.IsAdmissible) (s : ℝ) (w : GaugeAlgebra)
    (hw : ∀ p, InfinitesimalGaugeAlgebra.adjointAction (imaginaryUnitGauge * torusExp (D.path.exponentsAt s) Real.pi) p = p → ⟪p, w⟫ = 0) :
    ‖w‖ ≤ ‖InfinitesimalGaugeAlgebra.adjointAction (imaginaryUnitGauge * torusExp (D.path.exponentsAt s) Real.pi) w - w‖ := by
  set y := D.path.exponentsAt s
  have coord : ∀ α : GaugeAlgebraBasisIndex 2 2, InfinitesimalGaugeAlgebra.adjointAction (imaginaryUnitGauge * torusExp y Real.pi) (InfinitesimalGaugeAlgebra.basisVector α) = InfinitesimalGaugeAlgebra.basisVector α → w α = 0 := by
    intro α h
    have := hw _ h
    rwa [real_inner_comm, InfinitesimalGaugeAlgebra.inner_basisVector] at this
  have hinr : ∀ b, w (.inr b) = 0 := fun b => coord _ (by
    rw [adjointAction_holonomy_eq_self_iff]; intro a; simp [InfinitesimalGaugeAlgebra.basisVector])
  have hk1 : ∀ a : Fin 2, w (.inl (a, 1)) = 0 := fun a => coord _ (by
    rw [adjointAction_holonomy_eq_self_iff]; intro a'; simp [InfinitesimalGaugeAlgebra.basisVector])
  have hodd : ∀ a : Fin 2, (∃ n : ℤ, 2 * quaternionFactorCoords y a = 2 * n + 1) →
      w (.inl (a, 0)) = 0 ∧ w (.inl (a, 2)) = 0 := by
    rintro a ⟨n, hn⟩
    obtain ⟨hc, hs⟩ := cos_eq_neg_one_and_sin_eq_zero_of_two_mul_odd hn
    constructor
    · refine coord _ ?_
      rw [adjointAction_holonomy_eq_self_iff]; intro a'
      by_cases h : a' = a
      · subst h; simp [InfinitesimalGaugeAlgebra.basisVector, hc, hs]
      · simp [InfinitesimalGaugeAlgebra.basisVector, h]
    · refine coord _ ?_
      rw [adjointAction_holonomy_eq_self_iff]; intro a'
      by_cases h : a' = a
      · subst h; simp [InfinitesimalGaugeAlgebra.basisVector, hc, hs]
      · simp [InfinitesimalGaugeAlgebra.basisVector, h]
  have key : ‖w‖ ^ 2 ≤ ‖InfinitesimalGaugeAlgebra.adjointAction (imaginaryUnitGauge * torusExp y Real.pi) w - w‖ ^ 2 := by
    rw [norm_sq_gaugeAlgebra, norm_sq_gaugeAlgebra]
    simp only [Fin.sum_univ_two, Fin.sum_univ_three, PiLp.sub_apply, hinr, hk1, adjointAction_holonomy_apply_inr]
    have f0 := sq_add_sq_le_sq_reflection_sub_self (quaternionFactorCoords_odd_const_and_separated D hD s 0).2 (hodd 0)
    have f1 := sq_add_sq_le_sq_reflection_sub_self (quaternionFactorCoords_odd_const_and_separated D hD s 1).2 (hodd 1)
    rw [(adjointAction_holonomy_apply_inl y w 0).1, (adjointAction_holonomy_apply_inl y w 0).2.1, (adjointAction_holonomy_apply_inl y w 0).2.2, (adjointAction_holonomy_apply_inl y w 1).1, (adjointAction_holonomy_apply_inl y w 1).2.1,
      (adjointAction_holonomy_apply_inl y w 1).2.2, hk1, hk1]
    nlinarith [f0, f1]
  nlinarith [norm_nonneg w, norm_nonneg (InfinitesimalGaugeAlgebra.adjointAction (imaginaryUnitGauge * torusExp y Real.pi) w - w)]

theorem couplingScale_mem_gaugeAlgebraLimitSubspace (ξ : GaugeAlgebra) (hξ : ξ ∈ D.gaugeAlgebraLimitSubspace) (a : GaugeFactor 2 2 → ℝ) : InfinitesimalGaugeAlgebra.couplingScale a ξ ∈ D.gaugeAlgebraLimitSubspace := by
  rw [mem_gaugeAlgebraLimitSubspace] at hξ ⊢
  rw [← InfinitesimalGaugeAlgebra.couplingScale_adjointAction, ← InfinitesimalGaugeAlgebra.couplingScale_bracket, hξ.1, hξ.2, map_zero]
  exact ⟨rfl, rfl⟩

theorem torusExp_exponentsAt_eq_mul (s θ : ℝ) :
    torusExp (D.path.exponentsAt s) θ = torusExp D.path.exponentsStart θ * torusExp (Real.smoothTransition s • (D.path.exponentsEnd - D.path.exponentsStart)) θ := by
  refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
  · rw [Prod.fst_mul, Pi.mul_apply, torusExp_fst, torusExp_fst, torusExp_fst, quaternionExpJ_mul, quaternionFactorCoords_exponentsAt, quaternionFactorCoords_smul, quaternionFactorCoords_sub]
    ring_nf
  · rw [Prod.snd_mul, Pi.mul_apply]
    fin_cases b <;> simp [torusExp, exponentsAt_apply, ← Complex.exp_add] <;> ring_nf

theorem adjointAction_torusExp_smul_eq_of_bracket_eq_zero (c θ : ℝ) (ξ : GaugeAlgebra) (hξ : InfinitesimalGaugeAlgebra.bracket (torusVector (D.path.exponentsEnd - D.path.exponentsStart)) ξ = 0) :
    InfinitesimalGaugeAlgebra.adjointAction (torusExp (c • (D.path.exponentsEnd - D.path.exponentsStart)) θ) ξ = ξ := by
  rw [bracket_torusVector_eq_zero_iff] at hξ
  refine gaugeAlgebra_ext (fun a k => ?_) (fun b => adjointAction_apply_inr_of_norm_snd_eq_one (norm_torusExp_snd _ θ) ξ b)
  obtain ⟨h0, h1, h2⟩ := adjointAction_apply_inl_of_fst_eq_quaternionExpJ (α := fun a => θ * quaternionFactorCoords (c • (D.path.exponentsEnd - D.path.exponentsStart)) a) (torusExp_fst _ θ) ξ a
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  · rw [h0]
    by_cases hd : quaternionFactorCoords (D.path.exponentsEnd - D.path.exponentsStart) a = 0
    · simp [quaternionFactorCoords_smul, hd]
    · have e0 := (mul_eq_zero.1 (hξ a).2).resolve_left hd
      have e2 := (mul_eq_zero.1 (hξ a).1).resolve_left hd
      rw [e0, e2]; ring
  · exact h1
  · rw [h2]
    by_cases hd : quaternionFactorCoords (D.path.exponentsEnd - D.path.exponentsStart) a = 0
    · simp [quaternionFactorCoords_smul, hd]
    · have e0 := (mul_eq_zero.1 (hξ a).2).resolve_left hd
      have e2 := (mul_eq_zero.1 (hξ a).1).resolve_left hd
      rw [e0, e2]; ring

theorem adjointAction_torusExp_exponentsAt_eq_start (ξ : GaugeAlgebra) (hξ : ξ ∈ D.gaugeAlgebraLimitSubspace) (s θ : ℝ) :
    InfinitesimalGaugeAlgebra.adjointAction (torusExp (D.path.exponentsAt s) θ) ξ = InfinitesimalGaugeAlgebra.adjointAction (torusExp D.path.exponentsStart θ) ξ := by
  rw [mem_gaugeAlgebraLimitSubspace] at hξ
  rw [torusExp_exponentsAt_eq_mul, InfinitesimalGaugeAlgebra.adjointAction_mul, ContinuousLinearMap.mul_apply, adjointAction_torusExp_smul_eq_of_bracket_eq_zero D _ θ ξ hξ.2]

end HolonomyCentralizer
end MonopoleEquations
