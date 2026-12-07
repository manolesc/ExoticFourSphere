import MonopoleEquations.ThickenedFiniteIndexSystems.ThickeningData
import MonopoleEquations.ThickenedFiniteIndexSystems.ShiftedOperatorCompletedLevels
open scoped Topology ContDiff RealInnerProductSpace
open Filter
noncomputable section
namespace MonopoleEquations
namespace ShiftedSecondOrderInvertibility
open InnerProductScale

variable {SX S S' : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup S] [Module ℝ S]
  [AddCommGroup S'] [Module ℝ S']

def shiftedSecondOrderOperator (σX : InnerProductScale SX) (σ : InnerProductScale S) (σ' : InnerProductScale S') (Dp : AffineFirstOrderOperator SX S S') (Dm : AffineFirstOrderOperator SX S' S) (m₀ : ℝ)
    (k : ℕ) (t : ℝ) (x : σX.CompletedLevel (k + 1)) : σ.CompletedLevel (k + 1 + 1) →L[ℝ] σ.CompletedLevel k :=
  m₀ • σ.inclusion (k + 1 + 1) k + (Dm.completedOperator σX σ' σ (k + 1) k t x).comp (Dp.completedOperator σX σ σ' (k + 1) (k + 1) t x)

variable {σX : InnerProductScale SX} {σ : InnerProductScale S} {σ' : InnerProductScale S'} {Dp : AffineFirstOrderOperator SX S S'} {Dm : AffineFirstOrderOperator SX S' S} {m₀ : ℝ}

theorem isBoundedBilinear_coupling_of_right_factor (he : ContinuousExtensionProperties) (hp : Dp.IsAdmissible σX σ σ') {k : ℕ} (hk : 7 ≤ k) :
    σX.IsBoundedBilinear σ σ' (k + 1) (k + 1) (k + 1) Dp.coupling ∧ σX.IsBoundedBilinear σ σ' (k + 1) (k + 1 + 1) (k + 1) Dp.coupling := by
  have h := (hp.2 (k + 1) (k + 1) (by omega) le_rfl).1
  exact ⟨h, isBoundedBilinear_mono_second he h (by omega)⟩

theorem isBoundedBilinear_coupling_of_left_factor (he : ContinuousExtensionProperties) (hm : Dm.IsAdmissible σX σ' σ) {k : ℕ} (hk : 7 ≤ k) :
    σX.IsBoundedBilinear σ' σ (k + 1) k k Dm.coupling ∧ σX.IsBoundedBilinear σ' σ (k + 1) (k + 1) k Dm.coupling := by
  have h := (hm.2 (k + 1) k (by omega) (by omega)).1
  exact ⟨h, isBoundedBilinear_mono_second he h (by omega)⟩

theorem completedOperator_toCompletedLevel (he : ContinuousExtensionProperties) {σ₁ : InnerProductScale S} {σ₂ : InnerProductScale S'} {D : AffineFirstOrderOperator SX S S'} {n m : ℕ} (t : ℝ)
    (h0 : σ₁.IsBoundedLinear σ₂ (m + 1) m (D.baseOperator t)) (h2 : σX.IsBoundedBilinear σ₁ σ₂ n (m + 1) m D.coupling) (u : SX) (s : S) :
    D.completedOperator σX σ₁ σ₂ n m t (σX.toCompletedLevel n u) (σ₁.toCompletedLevel (m + 1) s) = σ₂.toCompletedLevel m (D.eval t u s) := by
  simp only [AffineFirstOrderOperator.completedOperator, AffineFirstOrderOperator.eval, ContinuousLinearMap.add_apply, LinearMap.add_apply, map_add]
  rw [continuousExtension_toCompletedLevel he h0, bilinearExtension_toCompletedLevel he h2]

theorem shiftedSecondOrderOperator_toCompletedLevel (he : ContinuousExtensionProperties) (hp : Dp.IsAdmissible σX σ σ') (hm : Dm.IsAdmissible σX σ' σ) {k : ℕ} (hk : 7 ≤ k)
    (t : ℝ) (u : SX) (s : S) :
    shiftedSecondOrderOperator σX σ σ' Dp Dm m₀ k t (σX.toCompletedLevel (k + 1) u) (σ.toCompletedLevel (k + 1 + 1) s) =
      σ.toCompletedLevel k (m₀ • s + Dm.eval t u (Dp.eval t u s)) := by
  simp only [shiftedSecondOrderOperator, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, map_add, map_smul]
  rw [inclusion_toCompletedLevel he σ (by omega), completedOperator_toCompletedLevel he t ((hp.1 (k + 1)).1 t) (isBoundedBilinear_coupling_of_right_factor he hp hk).2,
    completedOperator_toCompletedLevel he t ((hm.1 k).1 t) (isBoundedBilinear_coupling_of_left_factor he hm hk).2]

theorem contDiff_shiftedSecondOrderOperator (hp : Dp.IsAdmissible σX σ σ') (hm : Dm.IsAdmissible σX σ' σ) (k : ℕ) :
    ContDiff ℝ ∞ fun z : ℝ × σX.CompletedLevel (k + 1) => shiftedSecondOrderOperator σX σ σ' Dp Dm m₀ k z.1 z.2 := by
  have hP : ContDiff ℝ ∞ fun z : ℝ × σX.CompletedLevel (k + 1) => Dp.completedOperator σX σ σ' (k + 1) (k + 1) z.1 z.2 :=
    ((hp.1 (k + 1)).2.comp contDiff_fst).add
      ((σX.bilinearExtension σ σ' (k + 1) (k + 1 + 1) (k + 1) Dp.coupling).contDiff.comp contDiff_snd)
  have hM : ContDiff ℝ ∞ fun z : ℝ × σX.CompletedLevel (k + 1) => Dm.completedOperator σX σ' σ (k + 1) k z.1 z.2 :=
    ((hm.1 k).2.comp contDiff_fst).add
      ((σX.bilinearExtension σ' σ (k + 1) (k + 1) k Dm.coupling).contDiff.comp contDiff_snd)
  exact contDiff_const.add (hM.clm_comp hP)

theorem shiftedSecondOrderOperator_comp_inclusion (he : ContinuousExtensionProperties) (hp : Dp.IsAdmissible σX σ σ') (hm : Dm.IsAdmissible σX σ' σ) {k : ℕ}
    (hk : 7 ≤ k) (t : ℝ) (u : SX) (v : σ.CompletedLevel (k + 1 + 1 + 1)) :
    shiftedSecondOrderOperator σX σ σ' Dp Dm m₀ k t (σX.toCompletedLevel (k + 1) u) (σ.inclusion (k + 1 + 1 + 1) (k + 1 + 1) v) =
      σ.inclusion (k + 1) k (shiftedSecondOrderOperator σX σ σ' Dp Dm m₀ (k + 1) t (σX.toCompletedLevel (k + 1 + 1) u) v) := by
  refine (denseRange_toCompletedLevel he σ (k + 1 + 1 + 1)).induction_on v (isClosed_eq (by fun_prop) (by fun_prop))
    (fun s => ?_)
  rw [inclusion_toCompletedLevel he σ (by omega), shiftedSecondOrderOperator_toCompletedLevel he hp hm hk, shiftedSecondOrderOperator_toCompletedLevel he hp hm (by omega), inclusion_toCompletedLevel he σ (by omega)]

end ShiftedSecondOrderInvertibility
end MonopoleEquations
