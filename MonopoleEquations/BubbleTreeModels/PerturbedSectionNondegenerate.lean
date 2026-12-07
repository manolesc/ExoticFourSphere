import MonopoleEquations.BubbleTreeModels.PerturbedZerosInPlateau
open scoped ContDiff Topology
open Metric Filter Set MeasureTheory
noncomputable section
namespace MonopoleEquations.SignedZeroCountHomotopy
namespace ChartBumpFamily

variable {r : ℕ} {Y : Type} [TopologicalSpace Y] {K : FibredBundleSection r Y} {O : Set Y} (D : ChartBumpFamily K O) {a : ℝ}

theorem perturbedSectionInChart_eventuallyEq_update_add (hB : ChartIndependentSignAndContinuity) (b : Fin D.card) (w : Fin D.card → StandardInnerSpace r) {u0 : StandardInnerSpace r}
    (hu0 : u0 ∈ D.chartSliceDomain a b) (hP : (K.chart (D.chartIndex b)).symm (a, u0) ∈ D.plateau b) :
    D.perturbedSectionInChart a b w =ᶠ[𝓝 u0] fun u => D.perturbedSectionInChart a b (Function.update w b 0) u + w b := by
  have ho : IsOpen (D.chartSliceDomain a b ∩ (fun u => (K.chart (D.chartIndex b)).symm (a, u)) ⁻¹' D.plateau b) :=
    ((K.chart (D.chartIndex b)).continuousOn_symm.comp (continuous_const.prodMk continuous_id).continuousOn
      fun u hu => hu).isOpen_inter_preimage (D.isOpen_chartSliceDomain a b) (D.isOpen_plateau b)
  filter_upwards [ho.mem_nhds ⟨hu0, hP⟩] with u hu
  obtain ⟨-, hz⟩ := hu
  set z := (K.chart (D.chartIndex b)).symm (a, u)
  have hzs : z ∈ (K.chart (D.chartIndex b)).source := D.plateau_subset_chart_source b hz
  have e := D.perturbation_add (Function.update w b 0) (Pi.single b (w b)) (D.chartIndex b) z
  rw [← D.eq_update_zero_add_single w b, D.perturbation_single, D.bump_eq_one_of_mem_plateau b z hz, ((hB r Y K).2.2.1 _ z hzs).1] at e
  rw [one_smul, ContinuousLinearMap.one_apply] at e
  show K.localSection (D.chartIndex b) z + D.perturbation w (D.chartIndex b) z =
    K.localSection (D.chartIndex b) z + D.perturbation (Function.update w b 0) (D.chartIndex b) z + w b
  rw [e, add_assoc]

theorem det_fderiv_perturbedSectionInChart_ne_zero (hB : ChartIndependentSignAndContinuity) (w : Fin D.card → StandardInnerSpace r) (hgood : ∀ b, w ∉ D.badParameterMap a b '' D.criticalSet a b)
    (b : Fin D.card) (y : Y) (ht : K.time y = a) (hyP : y ∈ D.plateau b)
    (h0 : D.perturbedSectionInChart a b w (K.chart (D.chartIndex b) y).2 = 0) :
    (fderiv ℝ (D.perturbedSectionInChart a b w) (K.chart (D.chartIndex b) y).2).det ≠ 0 := by
  intro hdet
  set i := D.chartIndex b
  set u0 := (K.chart i y).2
  have hys : y ∈ (K.chart i).source := D.plateau_subset_chart_source b hyP
  have hy : K.chart i y = (a, u0) := chart_eq_mk_of_time_eq K a i hys ht
  have hu0 : u0 ∈ D.chartSliceDomain a b := by
    show (a, u0) ∈ (K.chart i).target
    rw [← hy]; exact (K.chart i).map_source hys
  have hsy : (K.chart i).symm (a, u0) = y := by rw [← hy, (K.chart i).left_inv hys]
  have hP : (K.chart i).symm (a, u0) ∈ D.plateau b := by rw [hsy]; exact hyP
  have hn := D.perturbedSectionInChart_eventuallyEq_update_add hB b w hu0 hP
  have hfd : fderiv ℝ (D.perturbedSectionInChart a b w) u0 = fderiv ℝ (D.perturbedSectionInChart a b (Function.update w b 0)) u0 := by
    rw [hn.fderiv_eq, fderiv_add_const]
  have hval : D.perturbedSectionInChart a b w u0 = D.perturbedSectionInChart a b (Function.update w b 0) u0 + w b := hn.self_of_nhds
  apply hgood b
  refine ⟨Function.update w b u0, ⟨by simpa using hu0, by simpa using hP, ?_⟩, ?_⟩
  · simp only [Function.update_idem, Function.update_self]
    rw [← hfd]; exact hdet
  · have e1 : -(D.perturbedSectionInChart a b (Function.update w b 0) u0) = w b := by
      rw [h0] at hval; rw [eq_neg_of_add_eq_zero_left hval.symm, neg_neg]
    simp only [badParameterMap, Function.update_idem, Function.update_self, e1]
    funext c
    by_cases h : c = b
    · subst h; simp
    · simp [Function.update_of_ne h, h]

end ChartBumpFamily
end MonopoleEquations.SignedZeroCountHomotopy
