import MonopoleEquations.WeightedAnalysis.ScaledGaugeSliceSystem
import MonopoleEquations.WeightedAnalysis.ScaleLevelExtensions
open scoped Topology
noncomputable section
namespace MonopoleEquations
namespace GaugeFixedEquationRegularity
open InnerProductScale

variable {SX SY SL SV SA ST : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SV] [Module ℝ SV] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST]
  (𝒮 : ScaledGaugeSliceSystem SX SY SL SV SA ST)

def IsOrderZero {S S' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
    (σ : InnerProductScale S) (σ' : InnerProductScale S') (K : S →ₗ[ℝ] S') : Prop := ∀ j, σ.IsBoundedLinear σ' j j K

theorem isOrderZero_zero {S S' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
    (σ : InnerProductScale S) (σ' : InnerProductScale S') : IsOrderZero σ σ' 0 := fun j => ⟨0, fun u => by
  simp [InnerProductScale.levelNorm]⟩

theorem isOrderZero_add (hS : ContinuousExtensionProperties) {S S' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S']
    [Module ℝ S'] (σ : InnerProductScale S) (σ' : InnerProductScale S') {K K' : S →ₗ[ℝ] S'} (h : IsOrderZero σ σ' K)
    (h' : IsOrderZero σ σ' K') : IsOrderZero σ σ' (K + K') := fun j => (continuousExtension_add hS σ σ' (h j) (h' j)).1

theorem isOrderZero_gaugeFixingQuadratic (hV : 𝒮.IsWellPosed) (t : ℝ) (w : SX) : IsOrderZero 𝒮.configScale 𝒮.sliceScale (𝒮.gaugeFixingQuadratic t w) := fun j =>
  isBoundedLinear_of_isBoundedBilinear_left _ _ _ (hV.isTameBilinear_gaugeFixingQuadraticTerm t (max 7 j) j (le_max_left _ _) (le_max_right _ _)).1 w

theorem isOrderZero_equationQuadratic (hV : 𝒮.IsWellPosed) (t : ℝ) (w : SX) : IsOrderZero 𝒮.configScale 𝒮.equationScale (𝒮.equationQuadratic t w) := fun j =>
  isBoundedLinear_of_isBoundedBilinear_left _ _ _ (hV.isTameBilinear_quadraticTerm t (max 7 j) j (le_max_left _ _) (le_max_right _ _)).1 w

theorem isOrderZero_equationQuadratic_flip (hV : 𝒮.IsWellPosed) (t : ℝ) (w : SX) : IsOrderZero 𝒮.configScale 𝒮.equationScale ((𝒮.equationQuadratic t).flip w) := fun j =>
  isBoundedLinear_flip_of_isBoundedBilinear_right _ _ _ (hV.isTameBilinear_quadraticTerm t (max 7 j) j (le_max_left _ _) (le_max_right _ _)).2 w

theorem isBoundedLinear_equationLinear (hV : 𝒮.IsWellPosed) (t : ℝ) (m : ℕ) : 𝒮.configScale.IsBoundedLinear 𝒮.equationScale (m + 1) m (𝒮.equationLinear t) := (hV.isSmoothFirstOrderPath_linearTerm m).1 t
theorem isBoundedLinear_gaugeFixingLinear (hV : 𝒮.IsWellPosed) (t : ℝ) (m : ℕ) : 𝒮.configScale.IsBoundedLinear 𝒮.sliceScale (m + 1) m (𝒮.gaugeFixingLinear t) := (hV.isSmoothFirstOrderPath_gaugeFixing m).1 t

theorem continuousExtension_eq_inclusion_of_isOrderZero (hS : ContinuousExtensionProperties) {S S' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S']
    [Module ℝ S'] (σ : InnerProductScale S) (σ' : InnerProductScale S') {K : S →ₗ[ℝ] S'} (h : IsOrderZero σ σ' K) (m : ℕ)
    (x : σ.CompletedLevel (m + 1)) : σ.continuousExtension σ' (m + 1) m K x = σ'.inclusion (m + 1) m (σ.continuousExtension σ' (m + 1) (m + 1) K x) := by
  rw [inclusion_continuousExtension hS σ σ' (isBoundedLinear_mono hS σ σ' (h (m + 1)) le_rfl (Nat.le_succ m)) (h (m + 1)) le_rfl
    (Nat.le_succ m), inclusion_self_apply hS]

theorem exists_lift_of_linear_add_isOrderZero (hS : ContinuousExtensionProperties) (hV : 𝒮.IsWellPosed) (t : ℝ) (m : ℕ) {KY : SX →ₗ[ℝ] SY} {KL : SX →ₗ[ℝ] SV}
    (hKY : IsOrderZero 𝒮.configScale 𝒮.equationScale KY) (hKL : IsOrderZero 𝒮.configScale 𝒮.sliceScale KL) (x : 𝒮.configScale.CompletedLevel (m + 1)) (y : 𝒮.equationScale.CompletedLevel (m + 1))
    (z : 𝒮.sliceScale.CompletedLevel (m + 1))
    (hy : 𝒮.configScale.continuousExtension 𝒮.equationScale (m + 1) m (𝒮.equationLinear t + KY) x = 𝒮.equationScale.inclusion (m + 1) m y)
    (hz : 𝒮.configScale.continuousExtension 𝒮.sliceScale (m + 1) m (𝒮.gaugeFixingLinear t + KL) x = 𝒮.sliceScale.inclusion (m + 1) m z) :
    ∃ x' : 𝒮.configScale.CompletedLevel (m + 2), 𝒮.configScale.inclusion (m + 2) (m + 1) x' = x := by
  rw [(continuousExtension_add hS _ _ (isBoundedLinear_equationLinear 𝒮 hV t m) (isBoundedLinear_mono hS _ _ (hKY (m + 1)) le_rfl (Nat.le_succ m))).2,
    add_apply, continuousExtension_eq_inclusion_of_isOrderZero hS _ _ hKY] at hy
  rw [(continuousExtension_add hS _ _ (isBoundedLinear_gaugeFixingLinear 𝒮 hV t m) (isBoundedLinear_mono hS _ _ (hKL (m + 1)) le_rfl (Nat.le_succ m))).2,
    add_apply, continuousExtension_eq_inclusion_of_isOrderZero hS _ _ hKL] at hz
  refine hV.regularity_linearization t m x (y - 𝒮.configScale.continuousExtension 𝒮.equationScale (m + 1) (m + 1) KY x)
    (z - 𝒮.configScale.continuousExtension 𝒮.sliceScale (m + 1) (m + 1) KL x) ?_ ?_
  · rw [map_sub, ← hy]; abel
  · rw [map_sub, ← hz]; abel

theorem isBoundedBilinear_equationQuadratic (hS : ContinuousExtensionProperties) (hV : 𝒮.IsWellPosed) (t : ℝ) {m : ℕ} (hm : 6 ≤ m) {c : ℕ} (hc : c ≤ m + 1) :
    𝒮.configScale.IsBoundedBilinear 𝒮.configScale 𝒮.equationScale (m + 1) (m + 1) c (𝒮.equationQuadratic t) :=
  isBoundedBilinear_mono hS _ _ _ (hV.isTameBilinear_quadraticTerm t (m + 1) (m + 1) (by omega) le_rfl).1 le_rfl le_rfl hc

theorem exists_lift_of_equation_gaugeFixing (hS : ContinuousExtensionProperties) (hV : 𝒮.IsWellPosed) {m : ℕ} (hm : 6 ≤ m) (t : ℝ) (w : SX)
    (x : 𝒮.configScale.CompletedLevel (m + 1)) (y : 𝒮.equationScale.CompletedLevel (m + 1)) (z : 𝒮.sliceScale.CompletedLevel (m + 1))
    (hy : 𝒮.configScale.continuousExtension 𝒮.equationScale (m + 1) m (𝒮.equationLinear t) x + 𝒮.configScale.bilinearExtension 𝒮.configScale 𝒮.equationScale (m + 1) (m + 1) m (𝒮.equationQuadratic t) x x =
      𝒮.equationScale.inclusion (m + 1) m y)
    (hz : 𝒮.configScale.continuousExtension 𝒮.sliceScale (m + 1) m (𝒮.gaugeFixing t w) x = 𝒮.sliceScale.inclusion (m + 1) m z) :
    ∃ x' : 𝒮.configScale.CompletedLevel (m + 2), 𝒮.configScale.inclusion (m + 2) (m + 1) x' = x := by
  have q := inclusion_bilinearExtension hS _ _ _ (isBoundedBilinear_equationQuadratic 𝒮 hS hV t hm (Nat.le_succ m)) (isBoundedBilinear_equationQuadratic 𝒮 hS hV t hm le_rfl)
    le_rfl le_rfl (Nat.le_succ m) x x
  rw [inclusion_self_apply hS] at q
  refine exists_lift_of_linear_add_isOrderZero 𝒮 hS hV t m (isOrderZero_zero _ _) (isOrderZero_gaugeFixingQuadratic 𝒮 hV t w) x
    (y - 𝒮.configScale.bilinearExtension 𝒮.configScale 𝒮.equationScale (m + 1) (m + 1) (m + 1) (𝒮.equationQuadratic t) x x) z ?_ hz
  rw [add_zero, map_sub, q, ← hy]; abel

theorem isBoundedLinear_add_of_isOrderZero (hS : ContinuousExtensionProperties) {S S' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S']
    [Module ℝ S'] (σ : InnerProductScale S) (σ' : InnerProductScale S') {A K : S →ₗ[ℝ] S'} {m : ℕ}
    (hA : σ.IsBoundedLinear σ' (m + 1) m A) (hK : IsOrderZero σ σ' K) : σ.IsBoundedLinear σ' (m + 1) m (A + K) :=
  (continuousExtension_add hS σ σ' hA (isBoundedLinear_mono hS σ σ' (hK (m + 1)) le_rfl (Nat.le_succ m))).1

theorem inclusion_succ_injective (hI : InclusionProperties) {S : Type} [AddCommGroup S] [Module ℝ S] (σ : InnerProductScale S)
    (hg : σ.IsAdmissible) (m : ℕ) : Function.Injective (σ.inclusion (m + 1) m) :=
  (hI S σ).1 hg.hasInjectiveInclusion (m + 1) m (Nat.le_succ m)

theorem exists_toCompletedLevel_eq_of_equation_gaugeFixing (hS : ContinuousExtensionProperties) (hI : InclusionProperties) (hV : 𝒮.IsWellPosed) {k : ℕ} (hk : 6 ≤ k) (t : ℝ) (w : SX)
    (x : 𝒮.configScale.CompletedLevel (k + 1)) (y : SY) (z : SV)
    (hy : 𝒮.configScale.continuousExtension 𝒮.equationScale (k + 1) k (𝒮.equationLinear t) x + 𝒮.configScale.bilinearExtension 𝒮.configScale 𝒮.equationScale (k + 1) (k + 1) k (𝒮.equationQuadratic t) x x =
      𝒮.equationScale.toCompletedLevel k y)
    (hz : 𝒮.configScale.continuousExtension 𝒮.sliceScale (k + 1) k (𝒮.gaugeFixing t w) x = 𝒮.sliceScale.toCompletedLevel k z) : ∃ u, 𝒮.configScale.toCompletedLevel (k + 1) u = x := by
  have hδ : ∀ m, 𝒮.configScale.IsBoundedLinear 𝒮.sliceScale (m + 1) m (𝒮.gaugeFixing t w) := fun m => isBoundedLinear_add_of_isOrderZero hS _ _ (isBoundedLinear_gaugeFixingLinear 𝒮 hV t m) (isOrderZero_gaugeFixingQuadratic 𝒮 hV t w)
  refine exists_toCompletedLevel_eq_of_forall_lift hS hI 𝒮.configScale hV.isAdmissible_config k (fun m x => 𝒮.configScale.continuousExtension 𝒮.equationScale (m + 1) m (𝒮.equationLinear t) x +
      𝒮.configScale.bilinearExtension 𝒮.configScale 𝒮.equationScale (m + 1) (m + 1) m (𝒮.equationQuadratic t) x x = 𝒮.equationScale.toCompletedLevel m y ∧
      𝒮.configScale.continuousExtension 𝒮.sliceScale (m + 1) m (𝒮.gaugeFixing t w) x = 𝒮.sliceScale.toCompletedLevel m z) x ⟨hy, hz⟩ ?_
  rintro m hm x ⟨h1, h2⟩
  obtain ⟨x', hx'⟩ := exists_lift_of_equation_gaugeFixing 𝒮 hS hV (by omega : 6 ≤ m) t w x (𝒮.equationScale.toCompletedLevel (m + 1) y) (𝒮.sliceScale.toCompletedLevel (m + 1) z)
    (by rw [inclusion_toCompletedLevel hS _ (Nat.le_succ m)]; exact h1) (by rw [inclusion_toCompletedLevel hS _ (Nat.le_succ m)]; exact h2)
  refine ⟨x', hx', ?_, ?_⟩
  · apply inclusion_succ_injective hI _ hV.isAdmissible_equation m
    rw [map_add, inclusion_continuousExtension hS _ _ (isBoundedLinear_equationLinear 𝒮 hV t m) (isBoundedLinear_equationLinear 𝒮 hV t (m + 1)) (Nat.le_succ _) (Nat.le_succ _),
      inclusion_bilinearExtension hS _ _ _ (isBoundedBilinear_equationQuadratic 𝒮 hS hV t (by omega : 6 ≤ m) (Nat.le_succ m))
        (isBoundedBilinear_equationQuadratic 𝒮 hS hV t (by omega : 6 ≤ m + 1) (Nat.le_succ (m + 1))) (Nat.le_succ _) (Nat.le_succ _)
        (Nat.le_succ _), hx', h1, inclusion_toCompletedLevel hS _ (Nat.le_succ m)]
  · apply inclusion_succ_injective hI _ hV.isAdmissible_gaugeFixing m
    rw [inclusion_continuousExtension hS _ _ (hδ m) (hδ (m + 1)) (Nat.le_succ _) (Nat.le_succ _), hx', h2,
      inclusion_toCompletedLevel hS _ (Nat.le_succ m)]

theorem exists_toCompletedLevel_eq_of_equationDeriv_gaugeFixing (hS : ContinuousExtensionProperties) (hI : InclusionProperties) (hV : 𝒮.IsWellPosed) (k : ℕ) (t : ℝ) (u : SX)
    (x : 𝒮.configScale.CompletedLevel (k + 1)) (y : SY) (z : SV)
    (hy : 𝒮.configScale.continuousExtension 𝒮.equationScale (k + 1) k (𝒮.equationDeriv t u) x = 𝒮.equationScale.toCompletedLevel k y)
    (hz : 𝒮.configScale.continuousExtension 𝒮.sliceScale (k + 1) k (𝒮.gaugeFixing t u) x = 𝒮.sliceScale.toCompletedLevel k z) : ∃ v, 𝒮.configScale.toCompletedLevel (k + 1) v = x := by
  have hDF : 𝒮.equationDeriv t u = 𝒮.equationLinear t + (𝒮.equationQuadratic t u + (𝒮.equationQuadratic t).flip u) := add_assoc (𝒮.equationLinear t) _ _
  have hδe : 𝒮.gaugeFixing t u = 𝒮.gaugeFixingLinear t + 𝒮.gaugeFixingQuadratic t u := rfl
  have oY : IsOrderZero 𝒮.configScale 𝒮.equationScale (𝒮.equationQuadratic t u + (𝒮.equationQuadratic t).flip u) := isOrderZero_add hS _ _ (isOrderZero_equationQuadratic 𝒮 hV t u) (isOrderZero_equationQuadratic_flip 𝒮 hV t u)
  have bY : ∀ m, 𝒮.configScale.IsBoundedLinear 𝒮.equationScale (m + 1) m (𝒮.equationDeriv t u) := fun m => hDF ▸ isBoundedLinear_add_of_isOrderZero hS _ _ (isBoundedLinear_equationLinear 𝒮 hV t m) oY
  have bL : ∀ m, 𝒮.configScale.IsBoundedLinear 𝒮.sliceScale (m + 1) m (𝒮.gaugeFixing t u) := fun m => isBoundedLinear_add_of_isOrderZero hS _ _ (isBoundedLinear_gaugeFixingLinear 𝒮 hV t m) (isOrderZero_gaugeFixingQuadratic 𝒮 hV t u)
  refine exists_toCompletedLevel_eq_of_forall_lift hS hI 𝒮.configScale hV.isAdmissible_config k (fun m x => 𝒮.configScale.continuousExtension 𝒮.equationScale (m + 1) m (𝒮.equationDeriv t u) x = 𝒮.equationScale.toCompletedLevel m y ∧
      𝒮.configScale.continuousExtension 𝒮.sliceScale (m + 1) m (𝒮.gaugeFixing t u) x = 𝒮.sliceScale.toCompletedLevel m z) x ⟨hy, hz⟩ ?_
  rintro m hm x ⟨h1, h2⟩
  obtain ⟨x', hx'⟩ := exists_lift_of_linear_add_isOrderZero 𝒮 hS hV t m oY (isOrderZero_gaugeFixingQuadratic 𝒮 hV t u) x (𝒮.equationScale.toCompletedLevel (m + 1) y) (𝒮.sliceScale.toCompletedLevel (m + 1) z)
    (by rw [← hDF, inclusion_toCompletedLevel hS _ (Nat.le_succ m)]; exact h1)
    (by rw [← hδe, inclusion_toCompletedLevel hS _ (Nat.le_succ m)]; exact h2)
  refine ⟨x', hx', ?_, ?_⟩
  · apply inclusion_succ_injective hI _ hV.isAdmissible_equation m
    rw [inclusion_continuousExtension hS _ _ (bY m) (bY (m + 1)) (Nat.le_succ _) (Nat.le_succ _), hx', h1,
      inclusion_toCompletedLevel hS _ (Nat.le_succ m)]
  · apply inclusion_succ_injective hI _ hV.isAdmissible_gaugeFixing m
    rw [inclusion_continuousExtension hS _ _ (bL m) (bL (m + 1)) (Nat.le_succ _) (Nat.le_succ _), hx', h2,
      inclusion_toCompletedLevel hS _ (Nat.le_succ m)]

end GaugeFixedEquationRegularity
end MonopoleEquations
