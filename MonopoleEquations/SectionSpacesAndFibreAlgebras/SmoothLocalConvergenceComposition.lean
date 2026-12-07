import MonopoleEquations.SectionSpacesAndFibreAlgebras.SmoothLocalConvergence
open scoped ContDiff Topology
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace SmoothLocalConvergenceCalculus

section
variable {ι W W' : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [NormedSpace ℝ W'] [FiniteDimensional ℝ W']
  {l : Ultrafilter ι} {U : Set RealFourSpace}

theorem tendstoSmoothLocally_of_eventually_eqOn {f f' : ι → RealFourSpace → W} {g : RealFourSpace → W} (h : TendstoSmoothLocally (l : Filter ι) U f' g)
    (hl : ∀ x ∈ U, ∃ ρ > 0, ∀ᶠ n in (l : Filter ι), EqOn (f n) (f' n) (ball x ρ)) :
    TendstoSmoothLocally (l : Filter ι) U f g := by
  refine ⟨h.isOpen, h.contDiffOn, fun x hx k => ?_⟩
  obtain ⟨ρ, hρ, H⟩ := h.tendsto_iteratedFDeriv x hx k
  obtain ⟨ρ', hρ', H'⟩ := hl x hx
  refine ⟨min ρ ρ', lt_min hρ hρ', fun ε hε => ?_⟩
  filter_upwards [H ε hε, H'] with n hn hn'
  have hb : ball x (min ρ ρ') ⊆ ball x ρ := ball_subset_ball (min_le_left _ _)
  have hb' : ball x (min ρ ρ') ⊆ ball x ρ' := ball_subset_ball (min_le_right _ _)
  have hev : ∀ y ∈ ball x (min ρ ρ'), f n =ᶠ[𝓝 y] f' n := fun y hy =>
    Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds (hb' hy)) hn'
  refine ⟨(hn.1.mono hb).congr fun y hy => hn' (hb' hy), fun j hj y hy => ?_⟩
  rw [((hev y hy).iteratedFDeriv ℝ j).eq_of_nhds]
  exact hn.2 j hj y (hb hy)

variable [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp]

theorem tendstoSmoothLocally_comp_contDiffOn {O : Set W} {φ : W → W'} (hO : IsOpen O) (hφ : ContDiffOn ℝ ∞ φ O)
    {f : ι → RealFourSpace → W} {g : RealFourSpace → W} (hf : TendstoSmoothLocally (l : Filter ι) U f g) (hgO : MapsTo g U O) :
    TendstoSmoothLocally (l : Filter ι) U (fun n x => φ (f n x)) (fun x => φ (g x)) := by
  refine tendstoSmoothLocally_of_locallyBounded_of_tendsto hf.isOpen (fun x hx k => ?_) (fun x hx =>
    ((hφ.continuousOn.continuousAt (hO.mem_nhds (hgO hx))).tendsto).comp (tendsto_apply_of_tendstoSmoothLocally hf x hx))
  obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.1 hO (g x) (hgO hx)
  have hgc : ContinuousAt g x := hf.contDiffOn.continuousOn.continuousAt (hf.isOpen.mem_nhds hx)
  obtain ⟨δ, hδ, hδg⟩ := Metric.continuousAt_iff.1 hgc (ε / 4) (by positivity)
  obtain ⟨ρ₁, h₁, u₁⟩ := locallyUniformContDiffBounded_of_tendstoSmoothLocally hf x hx k
  obtain ⟨ρ₂, h₂, hc⟩ := hf.tendsto_iteratedFDeriv x hx 0
  have hev := hc (ε / 4) (by positivity)
  have hρ : 0 < min (min ρ₁ ρ₂) δ := lt_min (lt_min h₁ h₂) hδ
  refine ⟨_, hρ, ?_⟩
  have hK : closedBall (g x) (ε / 2) ⊆ O :=
    (closedBall_subset_ball (by linarith)).trans hεO
  refine ((Fact.out : UniformContDiffBoundComp) ι RealFourSpace W W' (l : Filter ι) (fun _ => ball x (min (min ρ₁ ρ₂) δ)) k f).2.1
    O (closedBall (g x) (ε / 2)) φ hO (isCompact_closedBall _ _) hK hφ
    (uniformContDiffBound_ball_mono u₁ ((min_le_left _ _).trans (min_le_left _ _))) (hev.mono fun n hn y hy => ?_)
  have hy' : dist y x < min (min ρ₁ ρ₂) δ := mem_ball.1 hy
  have hy2 : y ∈ ball x ρ₂ := mem_ball.2 (lt_of_lt_of_le hy' ((min_le_left _ _).trans (min_le_right _ _)))
  have h1 : ‖f n y - g y‖ ≤ ε / 4 := by
    have := hn.2 0 le_rfl y hy2
    rwa [norm_iteratedFDeriv_zero_sub] at this
  have h2 : dist (g y) (g x) < ε / 4 := hδg (lt_of_lt_of_le hy' (min_le_right _ _))
  rw [mem_closedBall]
  calc dist (f n y) (g x) ≤ dist (f n y) (g y) + dist (g y) (g x) := dist_triangle _ _ _
    _ ≤ ε / 2 := by rw [dist_eq_norm]; linarith

theorem tendstoSmoothLocally_neg {f : ι → RealFourSpace → W} {g : RealFourSpace → W} (hf : TendstoSmoothLocally (l : Filter ι) U f g) :
    TendstoSmoothLocally (l : Filter ι) U (fun n x => -f n x) (fun x => -g x) :=
  tendstoSmoothLocally_congr (tendstoSmoothLocally_clm_comp (-ContinuousLinearMap.id ℝ W) hf) (fun _ _ => by simp) (fun _ => by simp)

theorem tendstoSmoothLocally_sub {f f' : ι → RealFourSpace → W} {g g' : RealFourSpace → W} (hf : TendstoSmoothLocally (l : Filter ι) U f g)
    (hg : TendstoSmoothLocally (l : Filter ι) U f' g') :
    TendstoSmoothLocally (l : Filter ι) U (fun n x => f n x - f' n x) (fun x => g x - g' x) :=
  tendstoSmoothLocally_congr (tendstoSmoothLocally_add hf (tendstoSmoothLocally_neg hg)) (fun _ _ => (sub_eq_add_neg _ _).symm)
    (fun _ => (sub_eq_add_neg _ _).symm)
end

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

end SmoothLocalConvergenceCalculus
end MonopoleEquations
