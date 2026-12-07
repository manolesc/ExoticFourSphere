import MonopoleEquations.ThickenedFiniteIndexSystems.ScaledGaugeSystem
import MonopoleEquations.ThickenedFiniteIndexSystems.BootstrapCompletedLevels
open scoped Topology
noncomputable section
namespace MonopoleEquations
namespace SliceEquationRegularity
open InnerProductScale

variable {SX SY SL SA ST : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST]
  (𝒮 : ScaledGaugeSystem SX SY SL SA ST)

def IsOrderZero {S S' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
    (σ : InnerProductScale S) (σ' : InnerProductScale S') (K : S →ₗ[ℝ] S') : Prop := ∀ j, σ.IsBoundedLinear σ' j j K

theorem zero_isOrderZero {S S' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
    (σ : InnerProductScale S) (σ' : InnerProductScale S') : IsOrderZero σ σ' 0 := fun j => ⟨0, fun u => by
  simp [InnerProductScale.levelNorm]⟩

theorem isOrderZero_add_of_isOrderZero (hS : ContinuousExtensionProperties) {S S' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S']
    [Module ℝ S'] (σ : InnerProductScale S) (σ' : InnerProductScale S') {K K' : S →ₗ[ℝ] S'} (h : IsOrderZero σ σ' K)
    (h' : IsOrderZero σ σ' K') : IsOrderZero σ σ' (K + K') := fun j => (isBounded_add_and_continuousExtension_add hS σ σ' (h j) (h' j)).1

theorem isOrderZero_sliceCorrection (hV : 𝒮.IsAdmissible) (w : SX) : IsOrderZero 𝒮.configScale 𝒮.infinitesimalScale (𝒮.sliceCorrection w) := fun j =>
  isBoundedLinear_of_isBoundedBilinear_left _ _ _ (hV.sliceCorrection_isTameBilinear (max 7 j) j (le_max_left _ _) (le_max_right _ _)).1 w

theorem isOrderZero_quadraticTerm_apply (hV : 𝒮.IsAdmissible) (t : ℝ) (w : SX) : IsOrderZero 𝒮.configScale 𝒮.equationScale (𝒮.quadraticTerm t w) := fun j =>
  isBoundedLinear_of_isBoundedBilinear_left _ _ _ (hV.quadraticTerm_isTameBilinear t (max 7 j) j (le_max_left _ _) (le_max_right _ _)).1 w

theorem isOrderZero_quadraticTerm_flip_apply (hV : 𝒮.IsAdmissible) (t : ℝ) (w : SX) : IsOrderZero 𝒮.configScale 𝒮.equationScale ((𝒮.quadraticTerm t).flip w) := fun j =>
  isBoundedLinear_flip_of_isBoundedBilinear_right _ _ _ (hV.quadraticTerm_isTameBilinear t (max 7 j) j (le_max_left _ _) (le_max_right _ _)).2 w

theorem isBoundedLinear_linearTerm (hV : 𝒮.IsAdmissible) (t : ℝ) (m : ℕ) : 𝒮.configScale.IsBoundedLinear 𝒮.equationScale (m + 1) m (𝒮.linearTerm t) := (hV.smoothFirstOrder_linearEquationTerm m).1 t
theorem isBoundedLinear_sliceBaseOperator (hV : 𝒮.IsAdmissible) (t : ℝ) (m : ℕ) : 𝒮.configScale.IsBoundedLinear 𝒮.infinitesimalScale (m + 1) m (𝒮.sliceBaseOperator t) := (hV.smoothFirstOrder_linearGaugeFixingTerm m).1 t

theorem continuousExtension_lowerLevel_of_isOrderZero (hS : ContinuousExtensionProperties) {S S' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S']
    [Module ℝ S'] (σ : InnerProductScale S) (σ' : InnerProductScale S') {K : S →ₗ[ℝ] S'} (h : IsOrderZero σ σ' K) (m : ℕ)
    (x : σ.CompletedLevel (m + 1)) : σ.continuousExtension σ' (m + 1) m K x = σ'.inclusion (m + 1) m (σ.continuousExtension σ' (m + 1) (m + 1) K x) := by
  rw [inclusion_comp_continuousExtension hS σ σ' (isBoundedLinear_mono hS σ σ' (h (m + 1)) le_rfl (Nat.le_succ m)) (h (m + 1)) le_rfl
    (Nat.le_succ m), inclusion_refl_apply hS]

theorem exists_inclusion_eq_of_isOrderZero_perturbation (hS : ContinuousExtensionProperties) (hV : 𝒮.IsAdmissible) (t : ℝ) (m : ℕ) {KY : SX →ₗ[ℝ] SY} {KL : SX →ₗ[ℝ] SL}
    (hKY : IsOrderZero 𝒮.configScale 𝒮.equationScale KY) (hKL : IsOrderZero 𝒮.configScale 𝒮.infinitesimalScale KL) (x : 𝒮.configScale.CompletedLevel (m + 1)) (y : 𝒮.equationScale.CompletedLevel (m + 1))
    (z : 𝒮.infinitesimalScale.CompletedLevel (m + 1))
    (hy : 𝒮.configScale.continuousExtension 𝒮.equationScale (m + 1) m (𝒮.linearTerm t + KY) x = 𝒮.equationScale.inclusion (m + 1) m y)
    (hz : 𝒮.configScale.continuousExtension 𝒮.infinitesimalScale (m + 1) m (𝒮.sliceBaseOperator t + KL) x = 𝒮.infinitesimalScale.inclusion (m + 1) m z) :
    ∃ x' : 𝒮.configScale.CompletedLevel (m + 2), 𝒮.configScale.inclusion (m + 2) (m + 1) x' = x := by
  rw [(isBounded_add_and_continuousExtension_add hS _ _ (isBoundedLinear_linearTerm 𝒮 hV t m) (isBoundedLinear_mono hS _ _ (hKY (m + 1)) le_rfl (Nat.le_succ m))).2,
    add_apply, continuousExtension_lowerLevel_of_isOrderZero hS _ _ hKY] at hy
  rw [(isBounded_add_and_continuousExtension_add hS _ _ (isBoundedLinear_sliceBaseOperator 𝒮 hV t m) (isBoundedLinear_mono hS _ _ (hKL (m + 1)) le_rfl (Nat.le_succ m))).2,
    add_apply, continuousExtension_lowerLevel_of_isOrderZero hS _ _ hKL] at hz
  refine hV.regularity_of_linearization t m x (y - 𝒮.configScale.continuousExtension 𝒮.equationScale (m + 1) (m + 1) KY x)
    (z - 𝒮.configScale.continuousExtension 𝒮.infinitesimalScale (m + 1) (m + 1) KL x) ?_ ?_
  · rw [map_sub, ← hy]; abel
  · rw [map_sub, ← hz]; abel

theorem isBoundedBilinear_quadraticTerm (hS : ContinuousExtensionProperties) (hV : 𝒮.IsAdmissible) (t : ℝ) {m : ℕ} (hm : 6 ≤ m) {c : ℕ} (hc : c ≤ m + 1) :
    𝒮.configScale.IsBoundedBilinear 𝒮.configScale 𝒮.equationScale (m + 1) (m + 1) c (𝒮.quadraticTerm t) :=
  isBoundedBilinear_mono hS _ _ _ (hV.quadraticTerm_isTameBilinear t (m + 1) (m + 1) (by omega) le_rfl).1 le_rfl le_rfl hc

theorem exists_inclusion_eq_of_nonlinear_eq (hS : ContinuousExtensionProperties) (hV : 𝒮.IsAdmissible) {m : ℕ} (hm : 6 ≤ m) (t : ℝ) (w : SX)
    (x : 𝒮.configScale.CompletedLevel (m + 1)) (y : 𝒮.equationScale.CompletedLevel (m + 1)) (z : 𝒮.infinitesimalScale.CompletedLevel (m + 1))
    (hy : 𝒮.configScale.continuousExtension 𝒮.equationScale (m + 1) m (𝒮.linearTerm t) x + 𝒮.configScale.bilinearExtension 𝒮.configScale 𝒮.equationScale (m + 1) (m + 1) m (𝒮.quadraticTerm t) x x =
      𝒮.equationScale.inclusion (m + 1) m y)
    (hz : 𝒮.configScale.continuousExtension 𝒮.infinitesimalScale (m + 1) m (𝒮.sliceOperator t w) x = 𝒮.infinitesimalScale.inclusion (m + 1) m z) :
    ∃ x' : 𝒮.configScale.CompletedLevel (m + 2), 𝒮.configScale.inclusion (m + 2) (m + 1) x' = x := by
  have q := inclusion_bilinearExtension hS _ _ _ (isBoundedBilinear_quadraticTerm 𝒮 hS hV t hm (Nat.le_succ m)) (isBoundedBilinear_quadraticTerm 𝒮 hS hV t hm le_rfl)
    le_rfl le_rfl (Nat.le_succ m) x x
  rw [inclusion_refl_apply hS] at q
  refine exists_inclusion_eq_of_isOrderZero_perturbation 𝒮 hS hV t m (zero_isOrderZero _ _) (isOrderZero_sliceCorrection 𝒮 hV w) x
    (y - 𝒮.configScale.bilinearExtension 𝒮.configScale 𝒮.equationScale (m + 1) (m + 1) (m + 1) (𝒮.quadraticTerm t) x x) z ?_ hz
  rw [add_zero, map_sub, q, ← hy]; abel

theorem isBoundedLinear_add_of_isOrderZero (hS : ContinuousExtensionProperties) {S S' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S']
    [Module ℝ S'] (σ : InnerProductScale S) (σ' : InnerProductScale S') {A K : S →ₗ[ℝ] S'} {m : ℕ}
    (hA : σ.IsBoundedLinear σ' (m + 1) m A) (hK : IsOrderZero σ σ' K) : σ.IsBoundedLinear σ' (m + 1) m (A + K) :=
  (isBounded_add_and_continuousExtension_add hS σ σ' hA (isBoundedLinear_mono hS σ σ' (hK (m + 1)) le_rfl (Nat.le_succ m))).1

theorem injective_inclusion_succ (hI : InclusionProperties) {S : Type} [AddCommGroup S] [Module ℝ S] (σ : InnerProductScale S)
    (hg : σ.IsAdmissible) (m : ℕ) : Function.Injective (σ.inclusion (m + 1) m) :=
  (hI S σ).1 hg.hasInjectiveInclusion (m + 1) m (Nat.le_succ m)

theorem exists_toCompletedLevel_eq_of_nonlinear_eq (hS : ContinuousExtensionProperties) (hI : InclusionProperties) (hV : 𝒮.IsAdmissible) {k : ℕ} (hk : 6 ≤ k) (t : ℝ) (w : SX)
    (x : 𝒮.configScale.CompletedLevel (k + 1)) (y : SY) (z : SL)
    (hy : 𝒮.configScale.continuousExtension 𝒮.equationScale (k + 1) k (𝒮.linearTerm t) x + 𝒮.configScale.bilinearExtension 𝒮.configScale 𝒮.equationScale (k + 1) (k + 1) k (𝒮.quadraticTerm t) x x =
      𝒮.equationScale.toCompletedLevel k y)
    (hz : 𝒮.configScale.continuousExtension 𝒮.infinitesimalScale (k + 1) k (𝒮.sliceOperator t w) x = 𝒮.infinitesimalScale.toCompletedLevel k z) : ∃ u, 𝒮.configScale.toCompletedLevel (k + 1) u = x := by
  have hδ : ∀ m, 𝒮.configScale.IsBoundedLinear 𝒮.infinitesimalScale (m + 1) m (𝒮.sliceOperator t w) := fun m => isBoundedLinear_add_of_isOrderZero hS _ _ (isBoundedLinear_sliceBaseOperator 𝒮 hV t m) (isOrderZero_sliceCorrection 𝒮 hV w)
  refine exists_preimage_toCompletedLevel_of_lift_succ hS hI 𝒮.configScale hV.config_isAdmissible k (fun m x => 𝒮.configScale.continuousExtension 𝒮.equationScale (m + 1) m (𝒮.linearTerm t) x +
      𝒮.configScale.bilinearExtension 𝒮.configScale 𝒮.equationScale (m + 1) (m + 1) m (𝒮.quadraticTerm t) x x = 𝒮.equationScale.toCompletedLevel m y ∧
      𝒮.configScale.continuousExtension 𝒮.infinitesimalScale (m + 1) m (𝒮.sliceOperator t w) x = 𝒮.infinitesimalScale.toCompletedLevel m z) x ⟨hy, hz⟩ ?_
  rintro m hm x ⟨h1, h2⟩
  obtain ⟨x', hx'⟩ := exists_inclusion_eq_of_nonlinear_eq 𝒮 hS hV (by omega : 6 ≤ m) t w x (𝒮.equationScale.toCompletedLevel (m + 1) y) (𝒮.infinitesimalScale.toCompletedLevel (m + 1) z)
    (by rw [inclusion_toCompletedLevel_apply hS _ (Nat.le_succ m)]; exact h1) (by rw [inclusion_toCompletedLevel_apply hS _ (Nat.le_succ m)]; exact h2)
  refine ⟨x', hx', ?_, ?_⟩
  · apply injective_inclusion_succ hI _ hV.equation_isAdmissible m
    rw [map_add, inclusion_comp_continuousExtension hS _ _ (isBoundedLinear_linearTerm 𝒮 hV t m) (isBoundedLinear_linearTerm 𝒮 hV t (m + 1)) (Nat.le_succ _) (Nat.le_succ _),
      inclusion_bilinearExtension hS _ _ _ (isBoundedBilinear_quadraticTerm 𝒮 hS hV t (by omega : 6 ≤ m) (Nat.le_succ m))
        (isBoundedBilinear_quadraticTerm 𝒮 hS hV t (by omega : 6 ≤ m + 1) (Nat.le_succ (m + 1))) (Nat.le_succ _) (Nat.le_succ _)
        (Nat.le_succ _), hx', h1, inclusion_toCompletedLevel_apply hS _ (Nat.le_succ m)]
  · apply injective_inclusion_succ hI _ hV.infinitesimalGauge_isAdmissible m
    rw [inclusion_comp_continuousExtension hS _ _ (hδ m) (hδ (m + 1)) (Nat.le_succ _) (Nat.le_succ _), hx', h2,
      inclusion_toCompletedLevel_apply hS _ (Nat.le_succ m)]

theorem exists_toCompletedLevel_eq_of_linearizedEquation_eq (hS : ContinuousExtensionProperties) (hI : InclusionProperties) (hV : 𝒮.IsAdmissible) (k : ℕ) (t : ℝ) (u : SX)
    (x : 𝒮.configScale.CompletedLevel (k + 1)) (y : SY) (z : SL)
    (hy : 𝒮.configScale.continuousExtension 𝒮.equationScale (k + 1) k (𝒮.linearizedEquation t u) x = 𝒮.equationScale.toCompletedLevel k y)
    (hz : 𝒮.configScale.continuousExtension 𝒮.infinitesimalScale (k + 1) k (𝒮.sliceOperator t u) x = 𝒮.infinitesimalScale.toCompletedLevel k z) : ∃ v, 𝒮.configScale.toCompletedLevel (k + 1) v = x := by
  have hDF : 𝒮.linearizedEquation t u = 𝒮.linearTerm t + (𝒮.quadraticTerm t u + (𝒮.quadraticTerm t).flip u) := add_assoc (𝒮.linearTerm t) _ _
  have hδe : 𝒮.sliceOperator t u = 𝒮.sliceBaseOperator t + 𝒮.sliceCorrection u := rfl
  have oY : IsOrderZero 𝒮.configScale 𝒮.equationScale (𝒮.quadraticTerm t u + (𝒮.quadraticTerm t).flip u) := isOrderZero_add_of_isOrderZero hS _ _ (isOrderZero_quadraticTerm_apply 𝒮 hV t u) (isOrderZero_quadraticTerm_flip_apply 𝒮 hV t u)
  have bY : ∀ m, 𝒮.configScale.IsBoundedLinear 𝒮.equationScale (m + 1) m (𝒮.linearizedEquation t u) := fun m => hDF ▸ isBoundedLinear_add_of_isOrderZero hS _ _ (isBoundedLinear_linearTerm 𝒮 hV t m) oY
  have bL : ∀ m, 𝒮.configScale.IsBoundedLinear 𝒮.infinitesimalScale (m + 1) m (𝒮.sliceOperator t u) := fun m => isBoundedLinear_add_of_isOrderZero hS _ _ (isBoundedLinear_sliceBaseOperator 𝒮 hV t m) (isOrderZero_sliceCorrection 𝒮 hV u)
  refine exists_preimage_toCompletedLevel_of_lift_succ hS hI 𝒮.configScale hV.config_isAdmissible k (fun m x => 𝒮.configScale.continuousExtension 𝒮.equationScale (m + 1) m (𝒮.linearizedEquation t u) x = 𝒮.equationScale.toCompletedLevel m y ∧
      𝒮.configScale.continuousExtension 𝒮.infinitesimalScale (m + 1) m (𝒮.sliceOperator t u) x = 𝒮.infinitesimalScale.toCompletedLevel m z) x ⟨hy, hz⟩ ?_
  rintro m hm x ⟨h1, h2⟩
  obtain ⟨x', hx'⟩ := exists_inclusion_eq_of_isOrderZero_perturbation 𝒮 hS hV t m oY (isOrderZero_sliceCorrection 𝒮 hV u) x (𝒮.equationScale.toCompletedLevel (m + 1) y) (𝒮.infinitesimalScale.toCompletedLevel (m + 1) z)
    (by rw [← hDF, inclusion_toCompletedLevel_apply hS _ (Nat.le_succ m)]; exact h1)
    (by rw [← hδe, inclusion_toCompletedLevel_apply hS _ (Nat.le_succ m)]; exact h2)
  refine ⟨x', hx', ?_, ?_⟩
  · apply injective_inclusion_succ hI _ hV.equation_isAdmissible m
    rw [inclusion_comp_continuousExtension hS _ _ (bY m) (bY (m + 1)) (Nat.le_succ _) (Nat.le_succ _), hx', h1,
      inclusion_toCompletedLevel_apply hS _ (Nat.le_succ m)]
  · apply injective_inclusion_succ hI _ hV.infinitesimalGauge_isAdmissible m
    rw [inclusion_comp_continuousExtension hS _ _ (bL m) (bL (m + 1)) (Nat.le_succ _) (Nat.le_succ _), hx', h2,
      inclusion_toCompletedLevel_apply hS _ (Nat.le_succ m)]

end SliceEquationRegularity
end MonopoleEquations
