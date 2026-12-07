import MonopoleEquations.ThickenedFiniteIndexSystems.ThickeningAugmentation
import MonopoleEquations.ThickenedFiniteIndexSystems.ThickeningCompletionProperties
import MonopoleEquations.ThickenedFiniteIndexSystems.SliceOperatorRegularityGain
open scoped Topology
noncomputable section
namespace MonopoleEquations
namespace AugmentedZeroRegularity
open InnerProductScale CompletedScaleBilinearExtension

variable {SX SY SL SA ST SW SP : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST]
  [AddCommGroup SW] [Module ℝ SW] [AddCommGroup SP] [Module ℝ SP] {N : ℕ}
  {𝒮 : ScaledGaugeSystem SX SY SL SA ST} {Θ : ThickeningData SX SY SA SW SP N}

theorem exists_config_inclusion_succ_eq_of_equation_eq (hS : ContinuousExtensionProperties) (hI : InclusionProperties) (hL : SmoothLiftCalculus) (hB : EllipticRegularityBootstrap) (hV : 𝒮.IsAdmissible)
    (hΘ : Θ.IsAdmissible 𝒮) {k : ℕ} (hk : 7 ≤ k) (σ : ℝ → SX → SY) (hσ : 𝒮.configScale.ExtendsSmoothly 𝒮.equationScale σ)
    (t : ℝ) (c : SX) (x : 𝒮.configScale.CompletedLevel (k + 1)) (ψ : Θ.sectionScale.CompletedLevel (k + 1)) (cF : RealCoordinateSpace N)
    (heq : 𝒮.configScale.continuousExtension 𝒮.equationScale (k + 1) k (𝒮.linearTerm t) x + 𝒮.configScale.bilinearExtension 𝒮.configScale 𝒮.equationScale (k + 1) (k + 1) k (𝒮.quadraticTerm t) x x =
      Θ.sectionScale.continuousExtension 𝒮.equationScale (k + 1) k Θ.sectionInclusion ψ +
        ∑ i, cF i • 𝒮.equationScale.inclusion (k + 1) k (𝒮.configScale.smoothExtension 𝒮.equationScale (k + 1) (Θ.thickeningEquationSection i) t x) -
        𝒮.equationScale.inclusion (k + 1) k (𝒮.configScale.smoothExtension 𝒮.equationScale (k + 1) σ t x) - 𝒮.equationScale.toCompletedLevel k (𝒮.constantTerm t))
    (hδ : 𝒮.configScale.continuousExtension 𝒮.infinitesimalScale (k + 1) k (𝒮.sliceOperator t c) x = 𝒮.infinitesimalScale.toCompletedLevel k (𝒮.sliceOperator t c c))
    (m : ℕ) (hm : k ≤ m) (a : 𝒮.configScale.CompletedLevel (m + 1)) (b : Θ.sectionScale.CompletedLevel (m + 1))
    (ha : 𝒮.configScale.inclusion (m + 1) (k + 1) a = x) (hb : Θ.sectionScale.inclusion (m + 1) (k + 1) b = ψ) :
    ∃ a' : 𝒮.configScale.CompletedLevel (m + 2), 𝒮.configScale.inclusion (m + 2) (m + 1) a' = a := by
  have hm7 : 7 ≤ m := hk.trans hm
  have hinjY := inclusion_injective hI 𝒮.equationScale hV.equation_isAdmissible hm
  have hinjL := inclusion_injective hI 𝒮.infinitesimalScale hV.infinitesimalGauge_isAdmissible hm
  have bP : ∀ j, 𝒮.configScale.IsBoundedLinear 𝒮.equationScale (j + 1) j (𝒮.linearTerm t) := fun j => (hV.smoothFirstOrder_linearEquationTerm j).1 t
  have bQ : ∀ j, 6 ≤ j → 𝒮.configScale.IsBoundedBilinear 𝒮.configScale 𝒮.equationScale (j + 1) (j + 1) j (𝒮.quadraticTerm t) := fun j hj =>
    isBoundedBilinear_mono hS _ _ _ (hV.quadraticTerm_isTameBilinear t (j + 1) j (by omega) (by omega)).1 le_rfl (Nat.le_succ j) le_rfl
  have biM : ∀ j, Θ.sectionScale.IsBoundedLinear 𝒮.equationScale (j + 1) j Θ.sectionInclusion := fun j =>
    isBoundedLinear_mono hS _ _ (hΘ.isBoundedLinear_embedding j) (Nat.le_succ j) le_rfl
  have hsum : ∀ i, 𝒮.equationScale.inclusion (m + 1) k (cF i • 𝒮.configScale.smoothExtension 𝒮.equationScale (m + 1) (Θ.thickeningEquationSection i) t a) =
      cF i • 𝒮.equationScale.inclusion (k + 1) k (𝒮.configScale.smoothExtension 𝒮.equationScale (k + 1) (Θ.thickeningEquationSection i) t x) := by
    intro i
    rw [map_smul, ← inclusion_trans hS _ (Nat.le_succ k) (by omega : k + 1 ≤ m + 1),
      inclusion_smoothExtension hS hL _ _ _ (hΘ.correction_lifts i).2 (by omega) (m + 1) (by omega), ha]
  have hsσ : 𝒮.equationScale.inclusion (m + 1) k (𝒮.configScale.smoothExtension 𝒮.equationScale (m + 1) σ t a) =
      𝒮.equationScale.inclusion (k + 1) k (𝒮.configScale.smoothExtension 𝒮.equationScale (k + 1) σ t x) := by
    rw [← inclusion_trans hS _ (Nat.le_succ k) (by omega : k + 1 ≤ m + 1),
      inclusion_smoothExtension hS hL _ _ _ hσ (by omega) (m + 1) (by omega), ha]
  let y : 𝒮.equationScale.CompletedLevel (m + 1) := Θ.sectionScale.continuousExtension 𝒮.equationScale (m + 1) (m + 1) Θ.sectionInclusion b +
    ∑ i, cF i • 𝒮.configScale.smoothExtension 𝒮.equationScale (m + 1) (Θ.thickeningEquationSection i) t a - 𝒮.configScale.smoothExtension 𝒮.equationScale (m + 1) σ t a -
      𝒮.equationScale.toCompletedLevel (m + 1) (𝒮.constantTerm t)
  have h1 : 𝒮.configScale.continuousExtension 𝒮.equationScale (m + 1) m (𝒮.linearTerm t) a + 𝒮.configScale.bilinearExtension 𝒮.configScale 𝒮.equationScale (m + 1) (m + 1) m (𝒮.quadraticTerm t) a a =
      𝒮.equationScale.inclusion (m + 1) m y := by
    apply hinjY
    rw [map_add, continuousExtension_comm_inclusion hS _ _ (bP k) (bP m) (by omega) hm,
      inclusion_bilinearExtension hS _ _ _ (bQ k (by omega)) (bQ m (by omega)) (by omega) (by omega) hm, ha, heq,
      inclusion_trans hS _ hm (Nat.le_succ m)]
    simp only [y, map_sub, map_add, map_sum, hsum, hsσ]
    rw [continuousExtension_comm_inclusion hS _ _ (biM k) (hΘ.isBoundedLinear_embedding (m + 1)) (by omega) (by omega), hb, inclusion_comp_toCompletedLevel hS _ (by omega)]
  have h2 : 𝒮.configScale.continuousExtension 𝒮.infinitesimalScale (m + 1) m (𝒮.sliceOperator t c) a = 𝒮.infinitesimalScale.inclusion (m + 1) m (𝒮.infinitesimalScale.toCompletedLevel (m + 1) (𝒮.sliceOperator t c c)) := by
    apply hinjL
    rw [continuousExtension_comm_inclusion hS _ _ (isBoundedLinear_sliceOperator hS hV t c (by omega)) (isBoundedLinear_sliceOperator hS hV t c (by omega)) (by omega) hm, ha, hδ,
      inclusion_trans hS _ hm (Nat.le_succ m), inclusion_comp_toCompletedLevel hS _ (by omega)]
  exact (hB SX SY SL SA ST 𝒮 hV m hm7 Set.univ).1 t c a y _ h1 h2

end AugmentedZeroRegularity
end MonopoleEquations
