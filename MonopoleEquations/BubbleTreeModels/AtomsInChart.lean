import MonopoleEquations.BubbleTreeModels.ChartCutoffSupportAndDeterminant
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace SampleFunctionalConvergence

section
variable {ι E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem contDiffOn_iteratedFDeriv_param {U : Set E} (hU : IsOpen U) {F : ℝ → E → W}
    (hF : ContDiffOn ℝ ∞ (fun z : ℝ × E => F z.1 z.2) (univ ×ˢ U)) (j : ℕ) :
    ContDiffOn ℝ ∞ (fun z : ℝ × E => iteratedFDeriv ℝ j (F z.1) z.2) (univ ×ˢ U) := by
  induction j with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    exact (continuousMultilinearCurryFin0 ℝ E W).symm.contDiff.comp_contDiffOn hF
  | succ j ih =>
    simp only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
    refine (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E) W).symm.contDiff.comp_contDiffOn ?_
    intro z hz
    have h1 := ih.contDiffAt ((isOpen_univ.prod hU).mem_nhds hz)
    have h2 : ContDiffAt ℝ ∞ (Function.uncurry fun (w : ℝ × E) (y : E) => iteratedFDeriv ℝ j (F w.1) y)
        (z, z.2) :=
      ContDiffAt.comp (g := fun z : ℝ × E => iteratedFDeriv ℝ j (F z.1) z.2) (f := fun w : (ℝ × E) × E => (w.1.1, w.2))
        (z, z.2) h1 (by fun_prop)
    exact (ContDiffAt.fderiv (m := ∞) h2 contDiffAt_snd (by simp)).contDiffWithinAt

theorem tendstoSmoothLocally_of_tendsto_param [FiniteDimensional ℝ E] {l : Filter ι} {U : Set E} (hU : IsOpen U) {F : ℝ → E → W}
    (hF : ContDiffOn ℝ ∞ (fun z : ℝ × E => F z.1 z.2) (univ ×ˢ U)) {t : ι → ℝ} {t₀ : ℝ}
    (ht : Tendsto t l (𝓝 t₀)) : TendstoSmoothLocally l U (fun n => F (t n)) (F t₀) := by
  have hs : ∀ τ, ContDiffOn ℝ ∞ (F τ) U := fun τ =>
    hF.comp (f := fun x : E => (τ, x)) (by fun_prop) fun x hx => ⟨mem_univ _, hx⟩
  refine ⟨hU, hs _, fun x hx k => ?_⟩
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 hU x hx
  have hK : closedBall x (δ / 2) ⊆ U := (closedBall_subset_ball (by linarith)).trans hδU
  refine ⟨δ / 2, by linarith, fun ε hε => ?_⟩
  have : ∀ j : ℕ, ∀ᶠ n in l, ∀ y ∈ ball x (δ / 2),
      ‖iteratedFDeriv ℝ j (F (t n)) y - iteratedFDeriv ℝ j (F t₀) y‖ ≤ ε := by
    intro j
    obtain ⟨v, hv, H⟩ := (isCompact_closedBall x (δ / 2)).mem_uniformity_of_prod
      (f := fun τ y => iteratedFDeriv ℝ j (F τ) y) (s := univ) (q := t₀)
      ((contDiffOn_iteratedFDeriv_param hU hF j).continuousOn.mono (prod_mono subset_rfl hK)) (mem_univ _)
      (dist_mem_uniformity hε)
    rw [nhdsWithin_univ] at hv
    filter_upwards [ht hv] with n hn y hy
    have := H _ hn y (ball_subset_closedBall hy)
    simp only [mem_ofPred_eq, dist_eq_norm] at this
    exact this.le
  have h2 : ∀ᶠ n in l, ∀ j ∈ Iic k, ∀ y ∈ ball x (δ / 2),
      ‖iteratedFDeriv ℝ j (F (t n)) y - iteratedFDeriv ℝ j (F t₀) y‖ ≤ ε :=
    (eventually_all_finite (finite_Iic k)).2 fun j _ => this j
  filter_upwards [h2] with n hn
  exact ⟨(hs _).mono (ball_subset_closedBall.trans hK), fun j hj => hn j hj⟩
end

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}

open Classical in
def atomsInChart (𝒜 : FiniteAtlas X) (a : Fin 𝒜.numCharts) (S : Finset X) : Finset RealFourSpace :=
  (S.filter fun x => x ∈ (𝒜.chart a).source).image (𝒜.chart a)

theorem restrictedChartTarget_compl_eq_sdiff_atomsInChart (a : Fin 𝒜.numCharts) (S : Finset X) : 𝒜.chartTargetOver (↑S)ᶜ a = 𝒜.chartTarget a \ ↑(atomsInChart 𝒜 a S) := by
  classical
  ext w
  simp only [FiniteAtlas.chartTargetOver, FiniteAtlas.chartTarget, atomsInChart, mem_inter_iff, mem_preimage, mem_compl_iff, Finset.mem_coe, mem_diff,
    Finset.mem_image, Finset.mem_filter, not_exists, not_and]
  constructor
  · rintro ⟨hw, hS⟩
    refine ⟨hw, fun x hx hxw => hS ?_⟩
    rw [← hxw, (𝒜.chart a).left_inv hx.2]; exact hx.1
  · rintro ⟨hw, h⟩
    refine ⟨hw, fun hS => h _ ⟨hS, (𝒜.chart a).map_target hw⟩ ((𝒜.chart a).right_inv hw)⟩

theorem not_mem_atomsInChart_of_not_mem_atoms {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}
    {B : LiftedPrincipalBundle P 𝒜} {N k : ℕ} (T : BubbleTree B N k) (a : Fin 𝒜.numCharts) (S : Finset X)
    (hS : ∀ x, x ∈ S ↔ ∃ v, T.basePoint v = x) {y : RealFourSpace} (hy : y ∉ T.atoms a none) : y ∉ atomsInChart 𝒜 a S := by
  classical
  intro h
  simp only [atomsInChart, Finset.mem_image, Finset.mem_filter] at h
  obtain ⟨x, ⟨hxS, hxs⟩, rfl⟩ := h
  obtain ⟨v, rfl⟩ := (hS x).1 hxS
  exact hy ⟨v, hxs, rfl⟩

end SampleFunctionalConvergence
end MonopoleEquations
