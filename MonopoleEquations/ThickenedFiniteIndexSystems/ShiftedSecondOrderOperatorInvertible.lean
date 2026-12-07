import MonopoleEquations.ThickenedFiniteIndexSystems.ShiftedSecondOrderOperatorIndex
open scoped Topology ContDiff RealInnerProductSpace
open Filter
noncomputable section
namespace MonopoleEquations
namespace ShiftedSecondOrderInvertibility
open InnerProductScale

variable {SX S S' : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup S] [Module ℝ S]
  [AddCommGroup S'] [Module ℝ S']
variable {σX : InnerProductScale SX} {σ : InnerProductScale S} {σ' : InnerProductScale S'} {Dp : AffineFirstOrderOperator SX S S'} {Dm : AffineFirstOrderOperator SX S' S} {m₀ : ℝ}

theorem continuous_completedOperator {σ₁ : InnerProductScale S} {σ₂ : InnerProductScale S'} (D : AffineFirstOrderOperator SX S S') (n m : ℕ) (t : ℝ) :
    Continuous fun x : σX.CompletedLevel n => D.completedOperator σX σ₁ σ₂ n m t x :=
  continuous_const.add (σX.bilinearExtension σ₁ σ₂ n (m + 1) m D.coupling).continuous

theorem mul_inner_self_le_inner_continuousExtension (he : ContinuousExtensionProperties) {w : S →ₗ[ℝ] S} {c : ℝ} (hw : σ.IsBoundedLinear σ 0 0 w)
    (hpos : ∀ v, c * σ.innerForm 0 v v ≤ σ.innerForm 0 (w v) v) (y : σ.CompletedLevel 0) :
    c * ⟪y, y⟫ ≤ ⟪σ.continuousExtension σ 0 0 w y, y⟫ := by
  refine (denseRange_toCompletedLevel he σ 0).induction_on y (isClosed_le (by fun_prop) (by fun_prop)) (fun s => ?_)
  rw [continuousExtension_toCompletedLevel he hw, inner_toCompletedLevel he, inner_toCompletedLevel he]
  exact hpos s

theorem inner_continuousExtension_completedOperator_comp_nonneg (he : ContinuousExtensionProperties) (hp : Dp.IsAdmissible σX σ σ') (hm : Dm.IsAdmissible σX σ' σ) {k : ℕ} (hk : 7 ≤ k)
    (t : ℝ) {w : S →ₗ[ℝ] S} (hw : σ.IsBoundedLinear σ 0 0 w)
    (hD : ∀ u v, 0 ≤ σ.innerForm 0 (w v) (Dm.eval t u (Dp.eval t u v))) (x : σX.CompletedLevel (k + 1))
    (v : σ.CompletedLevel (k + 1 + 1)) :
    0 ≤ ⟪σ.continuousExtension σ 0 0 w (σ.inclusion (k + 1 + 1) 0 v),
      σ.inclusion k 0 (Dm.completedOperator σX σ' σ (k + 1) k t x (Dp.completedOperator σX σ σ' (k + 1) (k + 1) t x v))⟫ := by
  refine apply_of_isClosed_of_denseRange_prod (p := fun x v => 0 ≤ ⟪σ.continuousExtension σ 0 0 w (σ.inclusion (k + 1 + 1) 0 v),
      σ.inclusion k 0 (Dm.completedOperator σX σ' σ (k + 1) k t x (Dp.completedOperator σX σ σ' (k + 1) (k + 1) t x v))⟫)
    (denseRange_toCompletedLevel he σX (k + 1)) (denseRange_toCompletedLevel he σ (k + 1 + 1)) (isClosed_le continuous_const ?_)
    (fun u s => ?_) x v
  · refine Continuous.inner (by fun_prop) ((σ.inclusion k 0).continuous.comp ?_)
    refine ((continuous_completedOperator Dm (k + 1) k t).comp continuous_fst).clm_apply ?_
    exact ((continuous_completedOperator Dp (k + 1) (k + 1) t).comp continuous_fst).clm_apply continuous_snd
  · rw [completedOperator_toCompletedLevel he t ((hp.1 (k + 1)).1 t) (isBoundedBilinear_coupling_of_right_factor he hp hk).2,
      completedOperator_toCompletedLevel he t ((hm.1 k).1 t) (isBoundedBilinear_coupling_of_left_factor he hm hk).2, inclusion_toCompletedLevel he σ (by omega), inclusion_toCompletedLevel he σ (by omega),
      continuousExtension_toCompletedLevel he hw, inner_toCompletedLevel he]
    exact hD u s

theorem eq_zero_of_shiftedSecondOrderOperator_apply_eq_zero (he : ContinuousExtensionProperties) (hi : InclusionProperties) (hσ : σ.IsAdmissible) (hp : Dp.IsAdmissible σX σ σ')
    (hm : Dm.IsAdmissible σX σ' σ) (hm₀ : 0 < m₀) {k : ℕ} (hk : 7 ≤ k) (t : ℝ)
    (hw : ∃ (w : S →ₗ[ℝ] S) (c : ℝ), 0 < c ∧ σ.IsBoundedLinear σ 0 0 w ∧ (∀ v, c * σ.innerForm 0 v v ≤ σ.innerForm 0 (w v) v) ∧
      ∀ u v, 0 ≤ σ.innerForm 0 (w v) (Dm.eval t u (Dp.eval t u v))) (x : σX.CompletedLevel (k + 1))
    (v : σ.CompletedLevel (k + 1 + 1)) (hv : shiftedSecondOrderOperator σX σ σ' Dp Dm m₀ k t x v = 0) : v = 0 := by
  obtain ⟨w, c, hc, hwb, hpos, hD⟩ := hw
  set y := σ.inclusion (k + 1 + 1) 0 v
  have h1 : σ.inclusion k 0 (shiftedSecondOrderOperator σX σ σ' Dp Dm m₀ k t x v) = m₀ • y +
      σ.inclusion k 0 (Dm.completedOperator σX σ' σ (k + 1) k t x (Dp.completedOperator σX σ σ' (k + 1) (k + 1) t x v)) := by
    simp only [shiftedSecondOrderOperator, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply, map_add, map_smul]
    rw [inclusion_inclusion he σ (by omega) (by omega)]
  rw [hv, map_zero] at h1
  have h2 := congrArg (fun z => ⟪σ.continuousExtension σ 0 0 w y, z⟫) h1
  simp only [inner_zero_right, inner_add_right, real_inner_smul_right] at h2
  have h3 := inner_continuousExtension_completedOperator_comp_nonneg he hp hm hk t hwb hD x v
  have h4 := mul_inner_self_le_inner_continuousExtension he hwb hpos y
  rw [real_inner_comm] at h4
  have h5 : ⟪y, y⟫ ≤ 0 := by
    by_contra hcon
    have hcon := not_le.mp hcon
    have : 0 < m₀ * (c * ⟪y, y⟫) := mul_pos hm₀ (mul_pos hc hcon)
    nlinarith
  have hy : y = 0 := real_inner_self_nonpos.mp h5
  exact inclusion_injective hi hσ.hasInjectiveInclusion (Nat.zero_le _) (by rw [map_zero]; exact hy)

theorem shiftedSecondOrderOperator_isInvertible (he : ContinuousExtensionProperties) (hi : InclusionProperties) (hc : ApproximableIsClosedIdeal) (hind : IndexCalculus) (hst : IndexStability)
    (hσ : σ.IsAdmissible) (hσ' : σ'.IsAdmissible) (hp : Dp.IsAdmissible σX σ σ') (hm : Dm.IsAdmissible σX σ' σ) (hm₀ : 0 < m₀)
    {k : ℕ} (hk : 7 ≤ k)
    (hyp : ∀ t, InnerProductScale.HasEllipticRegularity σ σ' 1 (Dp.baseOperator t) ∧ InnerProductScale.HasEllipticRegularity σ' σ 1 (Dm.baseOperator t) ∧
      InnerProductScale.algebraicIndex (Dp.baseOperator t) + InnerProductScale.algebraicIndex (Dm.baseOperator t) = 0)
    (hw : ∀ t, ∃ (w : S →ₗ[ℝ] S) (c : ℝ), 0 < c ∧ σ.IsBoundedLinear σ 0 0 w ∧
      (∀ v, c * σ.innerForm 0 v v ≤ σ.innerForm 0 (w v) v) ∧ ∀ u v, 0 ≤ σ.innerForm 0 (w v) (Dm.eval t u (Dp.eval t u v)))
    (t : ℝ) (x : σX.CompletedLevel (k + 1)) : (shiftedSecondOrderOperator σX σ σ' Dp Dm m₀ k t x).IsInvertible := by
  have hF := isFiniteIndex_shiftedSecondOrderOperator_index_eq_zero (m₀ := m₀) he hi hc hind hst hσ hσ' hp hm hk hyp t x
  refine (hind _ _ _).2.1 hF.1 hF.2 (Or.inl ?_)
  rw [LinearMap.ker_eq_bot']
  exact fun v hv => eq_zero_of_shiftedSecondOrderOperator_apply_eq_zero he hi hσ hp hm hm₀ hk t (hw t) x v hv

end ShiftedSecondOrderInvertibility
end MonopoleEquations
