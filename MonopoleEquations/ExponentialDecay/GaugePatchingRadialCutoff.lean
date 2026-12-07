import Mathlib
import MonopoleEquations.ExponentialDecay.ExteriorUnitaryGaugeDecay
import MonopoleEquations.BubblingCompactness.GaugeFixingStatements
open scoped Quaternion Topology ContDiff
open Filter Metric Set
noncomputable section
namespace MonopoleEquations
namespace AnnulusGaugePatching
open PlanarFieldEquations

theorem exists_bound_forall_le_of_monotone (P : ℕ → ℝ → Prop) (hP : ∀ i C C', C ≤ C' → P i C → P i C') (j : ℕ)
    (h : ∀ i ≤ j, ∃ C, P i C) : ∃ C, ∀ i ≤ j, P i C := by
  induction j with
  | zero =>
    obtain ⟨C, hC⟩ := h 0 le_rfl
    exact ⟨C, fun i hi => by rw [Nat.le_zero.1 hi]; exact hC⟩
  | succ j ih =>
    obtain ⟨C₁, h₁⟩ := ih (fun i hi => h i (by omega))
    obtain ⟨C₂, h₂⟩ := h (j + 1) le_rfl
    refine ⟨max C₁ C₂, fun i hi => ?_⟩
    rcases Nat.lt_or_ge i (j + 1) with hlt | hge
    · exact hP i _ _ (le_max_left _ _) (h₁ i (by omega))
    · obtain rfl : i = j + 1 := by omega
      exact hP _ _ _ (le_max_right _ _) h₂

theorem imaginaryUnitGauge_mem_unitary : imaginaryUnitGauge ∈ unitary (GaugeAmbientAlgebra 2 2) := by
  rw [Unitary.mem_iff]
  constructor <;> (refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> fin_cases i <;>
    simp [imaginaryUnitGauge, imaginaryUnits, Quaternion.ext_iff])

theorem star_mul_imaginaryUnitGauge_eq {a b : GaugeAmbientAlgebra 2 2} (ha : a ∈ unitary (GaugeAmbientAlgebra 2 2)) (hb : b ∈ unitary (GaugeAmbientAlgebra 2 2))
    (h : a * imaginaryUnitGauge = imaginaryUnitGauge * b) : star a * imaginaryUnitGauge = imaginaryUnitGauge * star b := by
  calc star a * imaginaryUnitGauge = star a * imaginaryUnitGauge * (b * star b) := by rw [Unitary.mul_star_self_of_mem hb, mul_one]
    _ = star a * (imaginaryUnitGauge * b) * star b := by simp only [mul_assoc]
    _ = star a * (a * imaginaryUnitGauge) * star b := by rw [h]
    _ = imaginaryUnitGauge * star b := by rw [← mul_assoc (star a), Unitary.star_mul_self_of_mem ha, one_mul]

theorem mul_mul_imaginaryUnitGauge_eq {a b a' b' : GaugeAmbientAlgebra 2 2} (ha : a * imaginaryUnitGauge = imaginaryUnitGauge * a') (hb : b * imaginaryUnitGauge = imaginaryUnitGauge * b') :
    a * b * imaginaryUnitGauge = imaginaryUnitGauge * (a' * b') := by
  rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]

def radialCutoff (a b : ℝ) (z : ℂ) : ℝ := Real.smoothTransition ((‖z‖ ^ 2 - a ^ 2) / (b ^ 2 - a ^ 2))

theorem radialCutoff_contDiff (a b : ℝ) : ContDiff ℝ ∞ (radialCutoff a b) :=
  Real.smoothTransition.contDiff.comp (((contDiff_norm_sq ℝ).sub contDiff_const).div_const _)

theorem radialCutoff_eq_zero {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {z : ℂ} (hz : ‖z‖ ≤ a) : radialCutoff a b z = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  apply div_nonpos_of_nonpos_of_nonneg
  · nlinarith [norm_nonneg z]
  · nlinarith

theorem radialCutoff_eq_one {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {z : ℂ} (hz : b ≤ ‖z‖) : radialCutoff a b z = 1 := by
  apply Real.smoothTransition.one_of_one_le
  rw [le_div_iff₀ (by nlinarith)]
  nlinarith

theorem radialCutoff_neg (a b : ℝ) (z : ℂ) : radialCutoff a b (-z) = radialCutoff a b z := by simp [radialCutoff]

theorem radialCutoff_nonneg (a b : ℝ) (z : ℂ) : 0 ≤ radialCutoff a b z := Real.smoothTransition.nonneg _
theorem radialCutoff_le_one (a b : ℝ) (z : ℂ) : radialCutoff a b z ≤ 1 := Real.smoothTransition.le_one _

theorem IsGaugeTransformOn.mono {U V : Set ℂ} {g : ℂ → GaugeAmbientAlgebra 2 2} (h : IsSmoothUnitaryGauge U g) (hVU : V ⊆ U) : IsSmoothUnitaryGauge V g :=
  ⟨h.contDiffOn.mono hVU, fun z hz => h.mem_unitary z (hVU hz)⟩

theorem norm_iteratedFDeriv_id_le_one (i : ℕ) (hi : 1 ≤ i) (z : ℂ) : ‖iteratedFDeriv ℝ i (fun x : ℂ => x) z‖ ≤ 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
  rw [← norm_iteratedFDeriv_fderiv]
  have : fderiv ℝ (fun x : ℂ => x) = fun _ => ContinuousLinearMap.id ℝ ℂ := by
    funext x; exact fderiv_fun_id
  rw [this]
  rcases m with _ | m
  · simp only [norm_iteratedFDeriv_zero]; exact ContinuousLinearMap.norm_id_le
  · rw [iteratedFDeriv_const_of_ne (by omega)]; simp

theorem norm_iteratedFDerivWithin_graph_le_max {h : ℂ → GaugeAmbientAlgebra 2 2} {s : Set ℂ} (hs : IsOpen s) (hh : ContDiffOn ℝ ∞ h s) {z : ℂ}
    (hz : z ∈ s) (i : ℕ) (hi : 1 ≤ i) :
    ‖iteratedFDerivWithin ℝ i (fun x => (x, h x)) s z‖ ≤ max 1 ‖iteratedFDeriv ℝ i h z‖ := by
  have hid : ContDiffAt ℝ ∞ (fun x : ℂ => x) z := contDiffAt_id
  rw [iteratedFDerivWithin_of_isOpen i hs hz,
    iteratedFDeriv_prodMk hid (hh.contDiffAt (hs.mem_nhds hz)) (by exact_mod_cast le_top)]
  rw [ContinuousMultilinearMap.opNorm_prod]
  exact max_le_max (norm_iteratedFDeriv_id_le_one i hi z) le_rfl

end AnnulusGaugePatching
end MonopoleEquations
