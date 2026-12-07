import MonopoleEquations.LinearizationLimits.SolutionFamilyOpenConditions
import MonopoleEquations.BubblingCompactness.RemovableSingularityAndBubbling
import Mathlib.Topology.Algebra.Module.Cardinality
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ChartwiseGaugeLimit

section
variable {ι E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem tendstoSmoothLocally_mono {l : Filter ι} {U O : Set E} {f : ι → E → W} {g : E → W} (h : TendstoSmoothLocally l U f g)
    (hO : IsOpen O) (hs : O ⊆ U) : TendstoSmoothLocally l O f g :=
  ⟨hO, h.contDiffOn.mono hs, fun x hx => h.tendsto_iteratedFDeriv x (hs hx)⟩

theorem tendsto_of_tendstoSmoothLocally {l : Filter ι} {U : Set E} {f : ι → E → W} {g : E → W} (h : TendstoSmoothLocally l U f g)
    {x₀ : E} (hx₀ : x₀ ∈ U) : Tendsto (fun n => f n x₀) l (𝓝 (g x₀)) := by
  obtain ⟨ρ, hρ, H⟩ := h.tendsto_iteratedFDeriv x₀ hx₀ 0
  rw [tendsto_iff_norm_sub_tendsto_zero, NormedAddGroup.tendsto_nhds_zero]
  intro ε hε
  filter_upwards [H (ε / 2) (by linarith)] with n hn
  have := hn.2 0 le_rfl x₀ (mem_ball_self hρ)
  rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp] at this
  simp only [Function.comp_apply, ← map_sub, LinearIsometryEquiv.norm_map] at this
  rw [norm_norm]; linarith

theorem tendstoSmoothLocally_congr_of_eventuallyEq_near {l : Filter ι} {U : Set E} {f f' : ι → E → W} {g : E → W} (h : TendstoSmoothLocally l U f g)
    (H : ∀ x ∈ U, ∃ ρ > 0, ∀ᶠ n in l, Set.EqOn (f n) (f' n) (ball x ρ)) : TendstoSmoothLocally l U f' g := by
  refine ⟨h.isOpen, h.contDiffOn, fun x hx k => ?_⟩
  obtain ⟨ρ₁, hρ₁, H₁⟩ := H x hx
  obtain ⟨ρ₂, hρ₂, H₂⟩ := h.tendsto_iteratedFDeriv x hx k
  refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, fun ε hε => ?_⟩
  filter_upwards [H₁, H₂ ε hε] with n h1 h2
  have s1 : ball x (min ρ₁ ρ₂) ⊆ ball x ρ₁ := ball_subset_ball (min_le_left _ _)
  have s2 : ball x (min ρ₁ ρ₂) ⊆ ball x ρ₂ := ball_subset_ball (min_le_right _ _)
  refine ⟨(h2.1.mono s2).congr fun y hy => (h1 (s1 hy)).symm, fun j hj y hy => ?_⟩
  have hev : f' n =ᶠ[𝓝 y] f n :=
    Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds (s1 hy)) fun z hz => (h1 hz).symm
  rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds]
  exact h2.2 j hj y (s2 hy)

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

theorem eqOn_of_eq_off_finite {α : Type} [TopologicalSpace α] [T2Space α] {O F : Set RealFourSpace} (hO : IsOpen O)
    (hF : F.Finite) {f g : RealFourSpace → α} (hf : ContinuousOn f O) (hg : ContinuousOn g O)
    (h : ∀ x ∈ O, x ∉ F → f x = g x) : Set.EqOn f g O := by
  refine Set.EqOn.of_subset_closure (s := O \ F) (fun x hx => h x hx.1 hx.2) hf hg diff_subset ?_
  intro x hx
  have hd : Dense Fᶜ := hF.countable.dense_compl ℝ
  exact hO.inter_closure ⟨hx, hd.closure_eq ▸ mem_univ x⟩

theorem isSmoothOn_mono {e : Frame} {U U' : Set RealFourSpace} (h : e.IsSmoothOn U) (hU' : IsOpen U') (hs : U' ⊆ U) :
    e.IsSmoothOn U' :=
  ⟨hU', h.contDiffOn.mono hs, fun x hx => h.isInvertible x (hs hx)⟩

theorem gaugeTransform_apply_congr {r s : ℕ} (e : Frame) (g : RealFourSpace → GaugeAmbientAlgebra r s) {A A' : GaugePotential r s} {x : RealFourSpace} (h : A x = A' x) :
    gaugeTransform e g A x = gaugeTransform e g A' x := by
  simp only [gaugeTransform, h]

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] (𝒜 : FiniteAtlas X)

theorem isOpen_chartTarget (a : Fin 𝒜.numCharts) : IsOpen (𝒜.chartTarget a) := (𝒜.chart a).open_target

theorem isOpen_overlap (a b : Fin 𝒜.numCharts) : IsOpen (𝒜.overlap a b) :=
  (𝒜.chart a).isOpen_inter_preimage_symm (𝒜.chart b).open_source

theorem chartTargetOver_subset (S : Set X) (a : Fin 𝒜.numCharts) : 𝒜.chartTargetOver S a ⊆ 𝒜.chartTarget a := inter_subset_left

theorem chartTargetOver_finite {S : Set X} (hS : S.Finite) (a : Fin 𝒜.numCharts) : (𝒜.chartTargetOver S a).Finite := by
  refine (hS.image (𝒜.chart a)).subset fun x hx => ⟨(𝒜.chart a).symm x, hx.2, (𝒜.chart a).right_inv hx.1⟩

theorem chartTargetOver_compl (S : Set X) (a : Fin 𝒜.numCharts) : 𝒜.chartTargetOver Sᶜ a = 𝒜.chartTarget a \ 𝒜.chartTargetOver S a := by
  ext x; simp only [FiniteAtlas.chartTargetOver, mem_inter_iff, mem_preimage, mem_compl_iff, mem_diff]; tauto

theorem isOpen_chartTargetOver_compl {S : Set X} (hS : S.Finite) (a : Fin 𝒜.numCharts) : IsOpen (𝒜.chartTargetOver Sᶜ a) := by
  rw [chartTargetOver_compl]; exact (isOpen_chartTarget 𝒜 a).sdiff (chartTargetOver_finite 𝒜 hS a).isClosed

theorem mem_chartTargetOver_compl {S : Set X} {a : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a) (hS : x ∉ 𝒜.chartTargetOver S a) :
    x ∈ 𝒜.chartTargetOver Sᶜ a := by
  rw [chartTargetOver_compl]; exact ⟨hx, hS⟩

theorem transition_mem_chartTargetOver {S : Set X} {a b : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a b) (hS : x ∈ 𝒜.chartTargetOver S a) :
    𝒜.transition a b x ∈ 𝒜.chartTargetOver S b := by
  refine ⟨(𝒜.chart b).map_source hx.2, ?_⟩
  simp only [mem_preimage, FiniteAtlas.transition, Function.comp_apply, (𝒜.chart b).left_inv hx.2]
  exact hS.2

theorem continuousOn_transition (a b : Fin 𝒜.numCharts) : ContinuousOn (𝒜.transition a b) (𝒜.overlap a b) :=
  (𝒜.chart b).continuousOn.comp ((𝒜.chart a).continuousOn_symm.mono inter_subset_left) fun _ hx => hx.2

theorem transition_mem_chartTarget {a b : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a b) : 𝒜.transition a b x ∈ 𝒜.chartTarget b :=
  (𝒜.chart b).map_source hx.2

theorem exists_mem_chartTargetOver_compl [Nonempty X] {S : Set X} (hS : S.Finite) : ∃ a, ∃ x, x ∈ 𝒜.chartTargetOver Sᶜ a := by
  obtain ⟨p⟩ := ‹Nonempty X›
  obtain ⟨a, ha⟩ := 𝒜.exists_mem_chart_source p
  have hne : (𝒜.chartTarget a).Nonempty := ⟨_, (𝒜.chart a).map_source ha⟩
  obtain ⟨x, hx⟩ := ((chartTargetOver_finite 𝒜 hS a).countable.dense_compl ℝ).inter_open_nonempty _ (isOpen_chartTarget 𝒜 a) hne
  exact ⟨a, x, mem_chartTargetOver_compl 𝒜 hx.1 hx.2⟩
end

end ChartwiseGaugeLimit
end MonopoleEquations
