import MonopoleEquations.ThickenedFiniteIndexSystems.ShiftedSecondOrderOperator
open scoped Topology ContDiff RealInnerProductSpace
open Filter
noncomputable section
namespace MonopoleEquations
namespace ShiftedSecondOrderInvertibility
open InnerProductScale

variable {SX S S' : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup S] [Module ℝ S]
  [AddCommGroup S'] [Module ℝ S']
variable {σX : InnerProductScale SX} {σ : InnerProductScale S} {σ' : InnerProductScale S'} {Dp : AffineFirstOrderOperator SX S S'} {Dm : AffineFirstOrderOperator SX S' S} {m₀ : ℝ}

theorem shiftedSecondOrderOperator_sub_baseOperator_comp (k : ℕ) (t : ℝ) (x : σX.CompletedLevel (k + 1)) :
    shiftedSecondOrderOperator σX σ σ' Dp Dm m₀ k t x - (σ'.continuousExtension σ (k + 1) k (Dm.baseOperator t)).comp (σ.continuousExtension σ' (k + 1 + 1) (k + 1) (Dp.baseOperator t)) =
      m₀ • σ.inclusion (k + 1 + 1) k + ((σ'.continuousExtension σ (k + 1) k (Dm.baseOperator t)).comp
        (σX.bilinearExtension σ σ' (k + 1) (k + 1 + 1) (k + 1) Dp.coupling x) +
        (σX.bilinearExtension σ' σ (k + 1) (k + 1) k Dm.coupling x).comp (Dp.completedOperator σX σ σ' (k + 1) (k + 1) t x)) := by
  simp only [shiftedSecondOrderOperator, AffineFirstOrderOperator.completedOperator, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
  abel

theorem isFiniteIndex_shiftedSecondOrderOperator_index_eq_zero (he : ContinuousExtensionProperties) (hi : InclusionProperties) (hc : ApproximableIsClosedIdeal) (hind : IndexCalculus) (hst : IndexStability)
    (hσ : σ.IsAdmissible) (hσ' : σ'.IsAdmissible) (hp : Dp.IsAdmissible σX σ σ') (hm : Dm.IsAdmissible σX σ' σ) {k : ℕ} (hk : 7 ≤ k)
    (hyp : ∀ t, InnerProductScale.HasEllipticRegularity σ σ' 1 (Dp.baseOperator t) ∧ InnerProductScale.HasEllipticRegularity σ' σ 1 (Dm.baseOperator t) ∧
      InnerProductScale.algebraicIndex (Dp.baseOperator t) + InnerProductScale.algebraicIndex (Dm.baseOperator t) = 0) (t : ℝ) (x : σX.CompletedLevel (k + 1)) :
    IsFiniteIndex (shiftedSecondOrderOperator σX σ σ' Dp Dm m₀ k t x) ∧ index (shiftedSecondOrderOperator σX σ σ' Dp Dm m₀ k t x) = 0 := by
  set Tp := σ.continuousExtension σ' (k + 1 + 1) (k + 1) (Dp.baseOperator t)
  set Tm := σ'.continuousExtension σ (k + 1) k (Dm.baseOperator t)
  have hTp := ((hyp t).1.isFiniteIndex_and_index_eq (k + 1))
  have hTm := ((hyp t).2.1.isFiniteIndex_and_index_eq k)
  have hT := (hind (σ.CompletedLevel (k + 1 + 1)) (σ'.CompletedLevel (k + 1)) Tp).2.2.2.2.1 (σ.CompletedLevel k) Tm hTp.1 hTm.1
  have cI : IsFiniteRankLimit (σ.inclusion (k + 1 + 1) k) := (hi S σ).2.1 hσ.hasCompactEmbedding _ _ (by omega)
  have cI' : IsFiniteRankLimit (σ.inclusion (k + 1 + 1) (k + 1)) := (hi S σ).2.1 hσ.hasCompactEmbedding _ _ (by omega)
  have cI'' : IsFiniteRankLimit (σ'.inclusion (k + 1) k) := (hi S' σ').2.1 hσ'.hasCompactEmbedding _ _ (by omega)
  have cBp : IsFiniteRankLimit (σX.bilinearExtension σ σ' (k + 1) (k + 1 + 1) (k + 1) Dp.coupling x) := by
    rw [bilinearExtension_eq_comp_inclusion he (isBoundedBilinear_coupling_of_right_factor he hp hk).1 (isBoundedBilinear_coupling_of_right_factor he hp hk).2 (by omega)]
    exact (hc _ _ _).2.2.2.2.1 _ _ cI'
  have cBm : IsFiniteRankLimit (σX.bilinearExtension σ' σ (k + 1) (k + 1) k Dm.coupling x) := by
    rw [bilinearExtension_eq_comp_inclusion he (isBoundedBilinear_coupling_of_left_factor he hm hk).1 (isBoundedBilinear_coupling_of_left_factor he hm hk).2 (by omega)]
    exact (hc _ _ _).2.2.2.2.1 _ _ cI''
  have cK : IsFiniteRankLimit (shiftedSecondOrderOperator σX σ σ' Dp Dm m₀ k t x - Tm.comp Tp) := by
    rw [shiftedSecondOrderOperator_sub_baseOperator_comp]
    refine (hc _ _ (σ.CompletedLevel k)).2.1 _ _ ((hc _ _ (σ.CompletedLevel k)).2.2.1 _ _ cI) ((hc _ _ (σ.CompletedLevel k)).2.1 _ _ ?_ ?_)
    · exact (hc _ _ _).2.2.2.2.1 _ _ cBp
    · exact (hc _ (σ'.CompletedLevel (k + 1)) _).2.2.2.2.2.1 _ _ cBm
  have hK := (hc (σ.CompletedLevel (k + 1 + 1)) (σ.CompletedLevel k) (σ.CompletedLevel k)).2.2.2.2.2.2.2.1 _ cK
  have := (hst _ _ (Tm.comp Tp) hT.1).2.1 _ hK
  rw [add_sub_cancel] at this
  refine ⟨this.1, ?_⟩
  rw [this.2, hT.2, hTp.2, hTm.2, add_comm]
  exact (hyp t).2.2

end ShiftedSecondOrderInvertibility
end MonopoleEquations
