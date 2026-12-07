import MonopoleEquations.BubbleTreeModels.ChartBumpFamily
open scoped ContDiff Topology
open Metric Filter Set MeasureTheory
noncomputable section
namespace MonopoleEquations.SignedZeroCountHomotopy
namespace ChartBumpFamily

variable {r : ℕ} {Y : Type} [TopologicalSpace Y] {K : FibredBundleSection r Y} {O : Set Y} (D : ChartBumpFamily K O) (a : ℝ)

def perturbedSectionInChart (b : Fin D.card) (w : Fin D.card → StandardInnerSpace r) (u : StandardInnerSpace r) : StandardInnerSpace r :=
  K.localSection (D.chartIndex b) ((K.chart (D.chartIndex b)).symm (a, u)) + D.perturbation w (D.chartIndex b) ((K.chart (D.chartIndex b)).symm (a, u))

def chartSliceDomain (b : Fin D.card) : Set (StandardInnerSpace r) := {u | (a, u) ∈ (K.chart (D.chartIndex b)).target}

theorem isOpen_chartSliceDomain (b : Fin D.card) : IsOpen (D.chartSliceDomain a b) :=
  (K.chart _).open_target.preimage (continuous_const.prodMk continuous_id)

theorem differentiableAt_localSection_chart_symm (b : Fin D.card) {u : StandardInnerSpace r} (hu : u ∈ D.chartSliceDomain a b) :
    DifferentiableAt ℝ (fun u => K.localSection (D.chartIndex b) ((K.chart (D.chartIndex b)).symm (a, u))) u := by
  have h : ContDiffOn ℝ ∞ (fun u => K.localSection (D.chartIndex b) ((K.chart (D.chartIndex b)).symm (a, u))) (D.chartSliceDomain a b) :=
    (K.contDiffOn_localSection _).comp (contDiff_const.prodMk contDiff_id).contDiffOn fun u hu => hu
  exact (h.differentiableOn (by simp)).differentiableAt ((D.isOpen_chartSliceDomain a b).mem_nhds hu)

theorem differentiableAt_bump_smul_transition_chart_symm (b c : Fin D.card) {u : StandardInnerSpace r} (hu : u ∈ D.chartSliceDomain a b) :
    DifferentiableAt ℝ (fun u => D.bump c ((K.chart (D.chartIndex b)).symm (a, u)) •
      K.transition (D.chartIndex b) (D.chartIndex c) ((K.chart (D.chartIndex b)).symm (a, u))) u := by
  have h : ContDiffOn ℝ ∞ (fun u => D.bump c ((K.chart (D.chartIndex b)).symm (a, u)) •
      K.transition (D.chartIndex b) (D.chartIndex c) ((K.chart (D.chartIndex b)).symm (a, u))) (D.chartSliceDomain a b) :=
    (ChartDeterminantStabilization.contDiffOn_smul_comp_chart_symm K (D.bump c) (D.isSmoothFamily_bump c) (D.chartIndex b) (D.chartIndex c) (D.tsupport_bump_subset_chart_source c) _
      (ChartDeterminantStabilization.contDiffOn_transition_comp_chart_symm K _ _)).comp (contDiff_const.prodMk contDiff_id).contDiffOn fun u hu => hu
  exact (h.differentiableOn (by simp)).differentiableAt ((D.isOpen_chartSliceDomain a b).mem_nhds hu)

theorem differentiableAt_perturbedSectionInChart (b : Fin D.card) (w : Fin D.card → StandardInnerSpace r) {u : StandardInnerSpace r} (hu : u ∈ D.chartSliceDomain a b) :
    DifferentiableAt ℝ (D.perturbedSectionInChart a b w) u := by
  have h := (D.differentiableAt_localSection_chart_symm a b hu).add (DifferentiableAt.sum (u := Finset.univ)
    (A := fun c u => (D.bump c ((K.chart (D.chartIndex b)).symm (a, u)) •
      K.transition (D.chartIndex b) (D.chartIndex c) ((K.chart (D.chartIndex b)).symm (a, u))) (w c))
    fun c _ => (D.differentiableAt_bump_smul_transition_chart_symm a b c hu).clm_apply (differentiableAt_const _))
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun u => by simp [perturbedSectionInChart, perturbation])

theorem differentiableAt_perturbedSectionInChart_update (b : Fin D.card) {x : Fin D.card → StandardInnerSpace r} (hx : x b ∈ D.chartSliceDomain a b) :
    DifferentiableAt ℝ (fun x => D.perturbedSectionInChart a b (Function.update x b 0) (x b)) x := by
  have hp : DifferentiableAt ℝ (fun x : Fin D.card → StandardInnerSpace r => x b) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin D.card => StandardInnerSpace r) b).differentiableAt
  have hu : ∀ c, DifferentiableAt ℝ (fun x : Fin D.card → StandardInnerSpace r => Function.update x b 0 c) x := by
    intro c
    by_cases h : c = b
    · subst h; simp
    · simp only [Function.update_of_ne h]
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin D.card => StandardInnerSpace r) c).differentiableAt
  have h := ((D.differentiableAt_localSection_chart_symm a b hx).comp x hp).add (DifferentiableAt.sum (u := Finset.univ)
    (A := fun c x => (D.bump c ((K.chart (D.chartIndex b)).symm (a, x b)) •
      K.transition (D.chartIndex b) (D.chartIndex c) ((K.chart (D.chartIndex b)).symm (a, x b))) (Function.update x b 0 c))
    fun c _ => ((D.differentiableAt_bump_smul_transition_chart_symm a b c hx).comp x hp).clm_apply (hu c))
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun u => by simp [perturbedSectionInChart, perturbation])

def badParameterMap (b : Fin D.card) (x : Fin D.card → StandardInnerSpace r) : Fin D.card → StandardInnerSpace r :=
  x + Pi.single b (-(D.perturbedSectionInChart a b (Function.update x b 0) (x b)) - x b)

theorem differentiableAt_badParameterMap (b : Fin D.card) {x : Fin D.card → StandardInnerSpace r} (hx : x b ∈ D.chartSliceDomain a b) :
    DifferentiableAt ℝ (D.badParameterMap a b) x := by
  have hp : DifferentiableAt ℝ (fun x : Fin D.card → StandardInnerSpace r => x b) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin D.card => StandardInnerSpace r) b).differentiableAt
  have hs := (ContinuousLinearMap.single ℝ (fun _ : Fin D.card => StandardInnerSpace r) b).differentiableAt.comp x
    ((D.differentiableAt_perturbedSectionInChart_update a b hx).neg.sub hp)
  exact differentiableAt_id.add hs

def criticalSet (b : Fin D.card) : Set (Fin D.card → StandardInnerSpace r) :=
  {x | x b ∈ D.chartSliceDomain a b ∧ (K.chart (D.chartIndex b)).symm (a, x b) ∈ D.plateau b ∧
    (fderiv ℝ (D.perturbedSectionInChart a b (Function.update x b 0)) (x b)).det = 0}

end ChartBumpFamily
end MonopoleEquations.SignedZeroCountHomotopy
