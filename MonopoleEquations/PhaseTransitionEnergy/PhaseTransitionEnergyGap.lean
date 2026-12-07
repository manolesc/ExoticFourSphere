import MonopoleEquations.PhaseTransitionEnergy.SignReversingLineFamily
import Mathlib
open scoped ContDiff Topology ENNReal
open MeasureTheory Set
noncomputable section
namespace MonopoleEquations.PhaseTransitionEnergyGap

theorem lintegral_comp_le_of_map_le_smul {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    {χ : α → β} {c : ℝ} (hχ : AEMeasurable χ μ) (hw : Measure.map χ μ ≤ ENNReal.ofReal c • ν)
    {F : β → ℝ≥0∞} (hF : AEMeasurable F (Measure.map χ μ)) :
    ∫⁻ x, F (χ x) ∂μ ≤ ENNReal.ofReal c * ∫⁻ y, F y ∂ν := by
  rw [← lintegral_map' hF hχ]
  calc ∫⁻ y, F y ∂Measure.map χ μ ≤ ∫⁻ y, F y ∂(ENNReal.ofReal c • ν) := lintegral_mono' hw le_rfl
    _ = _ := by rw [lintegral_smul_measure]; rfl

theorem ofReal_abs_sub_le_lintegral_of_norm_fderiv_le {u G : ℝ → ℝ} {H h1 h2 : ℝ} (hu : ContDiffOn ℝ 1 u (Ioo 0 H))
    (hG : ContinuousOn G (Ioo 0 H)) (hd : ∀ h ∈ Ioo 0 H, ‖fderiv ℝ u h‖ ≤ G h)
    (h1m : h1 ∈ Ioo 0 H) (h2m : h2 ∈ Ioo 0 H) (h12 : h1 ≤ h2) :
    ENNReal.ofReal |u h2 - u h1| ≤ ∫⁻ h in Ioo 0 H, ENNReal.ofReal (G h) := by
  have hsub : uIcc h1 h2 ⊆ Ioo 0 H := by
    rw [uIcc_of_le h12]; exact Icc_subset_Ioo h1m.1 h2m.2
  have hdiff : ∀ x ∈ Ioo 0 H, HasDerivAt u (deriv u x) x := fun x hx =>
    (((hu.differentiableOn (by norm_num)) x hx).differentiableAt (isOpen_Ioo.mem_nhds hx)).hasDerivAt
  have hcd : ContinuousOn (deriv u) (Ioo 0 H) := hu.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl
  have hint : ∫ x in h1..h2, deriv u x = u h2 - u h1 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => hdiff x (hsub hx))
      ((hcd.mono hsub).intervalIntegrable)
  have hGi : IntervalIntegrable G volume h1 h2 := (hG.mono hsub).intervalIntegrable
  have hIoc : Ioc h1 h2 ⊆ Ioo 0 H := fun t ht => hsub (by rw [uIcc_of_le h12]; exact Ioc_subset_Icc_self ht)
  have hle : |u h2 - u h1| ≤ ∫ x in h1..h2, G x := by
    rw [← hint, ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le h12 (ae_of_all _ fun t ht => ?_) hGi
    rw [norm_deriv_eq_norm_fderiv]; exact hd t (hIoc ht)
  have hG0 : ∀ x ∈ Ioo 0 H, 0 ≤ G x := fun x hx => (norm_nonneg _).trans (hd x hx)
  calc ENNReal.ofReal |u h2 - u h1| ≤ ENNReal.ofReal (∫ x in h1..h2, G x) := ENNReal.ofReal_le_ofReal hle
    _ = ∫⁻ x in Ioc h1 h2, ENNReal.ofReal (G x) := by
      rw [intervalIntegral.integral_of_le h12, ofReal_integral_eq_lintegral_ofReal hGi.1]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx using hG0 x (hIoc hx)
    _ ≤ _ := lintegral_mono_set hIoc

theorem two_le_setLIntegral_add_setLIntegral_add_of_forall {f1 f2 : ℝ → ℝ≥0∞} {A : ℝ≥0∞} {H : ℝ}
    (h : ∀ h1 ∈ Ioo (0 : ℝ) 1, ∀ h2 ∈ Ioo (H - 1) H, 2 ≤ f1 h1 + f2 h2 + A) :
    2 ≤ (∫⁻ x in Ioo (0 : ℝ) 1, f1 x) + (∫⁻ x in Ioo (H - 1) H, f2 x) + A := by
  have step1 : ∀ h2 ∈ Ioo (H - 1) H, 2 ≤ (∫⁻ x in Ioo (0 : ℝ) 1, f1 x) + (f2 h2 + A) := by
    intro h2 hh2
    calc (2 : ℝ≥0∞) = ∫⁻ _ in Ioo (0 : ℝ) 1, 2 := by simp [Real.volume_Ioo]
      _ ≤ ∫⁻ x in Ioo (0 : ℝ) 1, (f1 x + (f2 h2 + A)) :=
        setLIntegral_mono' measurableSet_Ioo fun x hx => by rw [← add_assoc]; exact h x hx h2 hh2
      _ = _ := by rw [lintegral_add_right _ measurable_const]; simp [Real.volume_Ioo]
  calc (2 : ℝ≥0∞) = ∫⁻ _ in Ioo (H - 1) H, 2 := by simp [Real.volume_Ioo]
    _ ≤ ∫⁻ x in Ioo (H - 1) H, (f2 x + ((∫⁻ x in Ioo (0 : ℝ) 1, f1 x) + A)) :=
      setLIntegral_mono' measurableSet_Ioo fun x hx => by
        have := step1 x hx
        calc (2 : ℝ≥0∞) ≤ _ := this
          _ = _ := by ring
    _ = _ := by
      rw [lintegral_add_right _ measurable_const]; simp [Real.volume_Ioo]; ring

theorem two_le_lintegral_endpoints_add_of_forall {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν] {H C : ℝ}
    (F : EuclideanSpace ℝ (Fin 4) → ℝ≥0∞) (hF : ∀ μ : Measure (EuclideanSpace ℝ (Fin 4)), AEMeasurable F μ)
    (χ₁ χ₂ : ℝ × Y → EuclideanSpace ℝ (Fin 4))
    (mχ₁ : AEMeasurable χ₁ ((volume.restrict (Ioo 0 1)).prod ν))
    (mχ₂ : AEMeasurable χ₂ ((volume.restrict (Ioo (H - 1) H)).prod ν))
    (wt₁ : Measure.map χ₁ ((volume.restrict (Ioo 0 1)).prod ν) ≤ ENNReal.ofReal C • volume)
    (wt₂ : Measure.map χ₂ ((volume.restrict (Ioo (H - 1) H)).prod ν) ≤ ENNReal.ofReal C • volume)
    (Λ : ℝ × Y → ℝ≥0∞) (hΛ : AEMeasurable Λ ((volume.restrict (Ioo 0 H)).prod ν)) (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (hpt : ∀ y, ∀ h1 ∈ Ioo (0 : ℝ) 1, ∀ h2 ∈ Ioo (H - 1) H,
      2 ≤ F (χ₁ (h1, y)) + F (χ₂ (h2, y)) + c * ∫⁻ h in Ioo 0 H, Λ (h, y)) :
    2 ≤ ENNReal.ofReal C * (∫⁻ x, F x) + ENNReal.ofReal C * (∫⁻ x, F x) +
      c * ∫⁻ p, Λ p ∂((volume.restrict (Ioo 0 H)).prod ν) := by
  have m1 : AEMeasurable (fun p => F (χ₁ p)) ((volume.restrict (Ioo 0 1)).prod ν) :=
    (hF _).comp_aemeasurable mχ₁
  have m2 : AEMeasurable (fun p => F (χ₂ p)) ((volume.restrict (Ioo (H - 1) H)).prod ν) :=
    (hF _).comp_aemeasurable mχ₂
  have ha := m1.lintegral_prod_left'
  have hb := m2.lintegral_prod_left'
  have hpt' : ∀ y, 2 ≤ (∫⁻ x in Ioo (0 : ℝ) 1, F (χ₁ (x, y))) + (∫⁻ x in Ioo (H - 1) H, F (χ₂ (x, y))) +
      c * ∫⁻ h in Ioo 0 H, Λ (h, y) := fun y => two_le_setLIntegral_add_setLIntegral_add_of_forall (hpt y)
  calc (2 : ℝ≥0∞) = ∫⁻ _, 2 ∂ν := by simp
    _ ≤ ∫⁻ y, ((∫⁻ x in Ioo (0 : ℝ) 1, F (χ₁ (x, y))) + (∫⁻ x in Ioo (H - 1) H, F (χ₂ (x, y))) +
      c * ∫⁻ h in Ioo 0 H, Λ (h, y)) ∂ν := lintegral_mono hpt'
    _ = (∫⁻ p, F (χ₁ p) ∂((volume.restrict (Ioo 0 1)).prod ν)) +
        (∫⁻ p, F (χ₂ p) ∂((volume.restrict (Ioo (H - 1) H)).prod ν)) +
        c * ∫⁻ p, Λ p ∂((volume.restrict (Ioo 0 H)).prod ν) := by
      have hab : AEMeasurable (fun y => (∫⁻ x in Ioo (0 : ℝ) 1, F (χ₁ (x, y))) +
          ∫⁻ x in Ioo (H - 1) H, F (χ₂ (x, y))) ν := ha.add hb
      rw [lintegral_add_left' hab, lintegral_add_left' ha, lintegral_const_mul' _ _ hc,
        lintegral_prod_symm _ m1, lintegral_prod_symm _ m2, lintegral_prod_symm _ hΛ]
    _ ≤ _ := by
      gcongr
      · exact lintegral_comp_le_of_map_le_smul mχ₁ wt₁ (hF _)
      · exact lintegral_comp_le_of_map_le_smul mχ₂ wt₂ (hF _)

end MonopoleEquations.PhaseTransitionEnergyGap
