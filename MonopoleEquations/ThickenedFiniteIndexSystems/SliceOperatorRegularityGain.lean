import MonopoleEquations.ThickenedFiniteIndexSystems.ThickeningCompletionProperties
import MonopoleEquations.ThickenedFiniteIndexSystems.ScaleRegularityBootstrap
open scoped Topology
noncomputable section
namespace MonopoleEquations
namespace CompletedScaleBilinearExtension
open InnerProductScale

variable {SX SY SL SA ST SW SP S : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST]
  [AddCommGroup SW] [Module ℝ SW] [AddCommGroup SP] [Module ℝ SP] [AddCommGroup S] [Module ℝ S] {N : ℕ}
  {𝒮 : ScaledGaugeSystem SX SY SL SA ST} {Θ : ThickeningData SX SY SA SW SP N}

theorem inclusion_smoothExtension (hS : ContinuousExtensionProperties) (hL : SmoothLiftCalculus) (σX : InnerProductScale SX) (σ : InnerProductScale S) (F : ℝ → SX → S)
    (hF : σX.ExtendsSmoothly σ F) {n : ℕ} (hn : 8 ≤ n) :
    ∀ j, n ≤ j → ∀ t y, σ.inclusion j n (σX.smoothExtension σ j F t y) = σX.smoothExtension σ n F t (σX.inclusion j n y) := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => intro t y; rw [inclusion_self_apply_eq hS, inclusion_self_apply_eq hS]
  | succ j hj ih =>
    intro t y
    rw [← inclusion_trans hS σ hj (Nat.le_succ j), ((hL SX σX S σ S σ S σ).1 F hF j (hn.trans hj)).2.2 t y, ih,
      inclusion_trans hS σX hj (Nat.le_succ j)]

theorem isBoundedLinear_sliceOperator (hS : ContinuousExtensionProperties) (hV : 𝒮.IsAdmissible) (t : ℝ) (c : SX) {j : ℕ} (hj : 6 ≤ j) :
    𝒮.configScale.IsBoundedLinear 𝒮.infinitesimalScale (j + 1) j (𝒮.sliceOperator t c) := by
  have hE : 𝒮.configScale.IsBoundedLinear 𝒮.infinitesimalScale (j + 1) j (𝒮.sliceCorrection c) :=
    isBoundedLinear_mono hS _ _ (isBoundedLinear_of_isBoundedBilinear_left _ _ _ (hV.sliceCorrection_isTameBilinear (j + 1) j (by omega) (by omega)).1 c) (Nat.le_succ j) le_rfl
  exact (continuousExtension_of_add hS _ _ ((hV.smoothFirstOrder_linearGaugeFixingTerm j).1 t) hE).1

theorem exists_section_inclusion_succ_eq_of_operator_eq (hS : ContinuousExtensionProperties) (hI : InclusionProperties) (hL : SmoothLiftCalculus) (hΘ : Θ.IsAdmissible 𝒮) {k : ℕ} (hk : 7 ≤ k)
    (t : ℝ) (x : 𝒮.configScale.CompletedLevel (k + 1)) (ψ : Θ.sectionScale.CompletedLevel (k + 1)) (c' : RealCoordinateSpace N)
    (heq : Θ.sectionScale.continuousExtension Θ.targetScale (k + 1) k (Θ.operator.baseOperator t) ψ =
      ∑ i, c' i • Θ.targetScale.inclusion (k + 1) k (𝒮.configScale.smoothExtension Θ.targetScale (k + 1) (Θ.thickeningSection i) t x) -
        𝒮.configScale.bilinearExtension Θ.sectionScale Θ.targetScale (k + 1) (k + 1) k Θ.operator.coupling x ψ)
    (m : ℕ) (hm : k ≤ m) (a : 𝒮.configScale.CompletedLevel (m + 1)) (b : Θ.sectionScale.CompletedLevel (m + 1))
    (ha : 𝒮.configScale.inclusion (m + 1) (k + 1) a = x) (hb : Θ.sectionScale.inclusion (m + 1) (k + 1) b = ψ) :
    ∃ b' : Θ.sectionScale.CompletedLevel (m + 2), Θ.sectionScale.inclusion (m + 2) (m + 1) b' = b := by
  have hinj := inclusion_injective hI Θ.targetScale hΘ.targetScale_isAdmissible hm
  have bD : ∀ j, Θ.sectionScale.IsBoundedLinear Θ.targetScale (j + 1) j (Θ.operator.baseOperator t) := fun j => (hΘ.operator_isValid.1 j).1 t
  have bβ1 : 𝒮.configScale.IsBoundedBilinear Θ.sectionScale Θ.targetScale (m + 1) (m + 1) (m + 1) Θ.operator.coupling :=
    (hΘ.operator_isValid.2 (m + 1) (m + 1) (by omega) le_rfl).1
  have bβ0 : 𝒮.configScale.IsBoundedBilinear Θ.sectionScale Θ.targetScale (k + 1) (k + 1) k Θ.operator.coupling :=
    isBoundedBilinear_mono hS _ _ _ (hΘ.operator_isValid.2 (k + 1) (k + 1) (by omega) le_rfl).1 le_rfl le_rfl (Nat.le_succ k)
  have hsum : ∀ i, Θ.targetScale.inclusion (m + 1) k (c' i • 𝒮.configScale.smoothExtension Θ.targetScale (m + 1) (Θ.thickeningSection i) t a) =
      c' i • Θ.targetScale.inclusion (k + 1) k (𝒮.configScale.smoothExtension Θ.targetScale (k + 1) (Θ.thickeningSection i) t x) := by
    intro i
    rw [map_smul, ← inclusion_trans hS _ (Nat.le_succ k) (by omega : k + 1 ≤ m + 1),
      inclusion_smoothExtension hS hL _ _ _ (hΘ.correction_lifts i).1 (by omega) (m + 1) (by omega), ha]
  let y : Θ.targetScale.CompletedLevel (m + 1) := ∑ i, c' i • 𝒮.configScale.smoothExtension Θ.targetScale (m + 1) (Θ.thickeningSection i) t a -
    𝒮.configScale.bilinearExtension Θ.sectionScale Θ.targetScale (m + 1) (m + 1) (m + 1) Θ.operator.coupling a b
  have h1 : Θ.sectionScale.continuousExtension Θ.targetScale (m + 1) m (Θ.operator.baseOperator t) b = Θ.targetScale.inclusion (m + 1) m y := by
    apply hinj
    rw [continuousExtension_comm_inclusion hS _ _ (bD k) (bD m) (by omega) hm, hb, heq, inclusion_trans hS _ hm (Nat.le_succ m)]
    simp only [y, map_sub, map_sum, hsum]
    rw [inclusion_bilinearExtension hS _ _ _ bβ0 bβ1 (by omega) (by omega) (by omega), ha, hb]
  obtain ⟨z, hz⟩ := (hΘ.hasEllipticRegularity t).exists_inclusion_eq_of_extension_eq_inclusion m b y h1
  exact ⟨z, hz⟩

end CompletedScaleBilinearExtension
end MonopoleEquations
