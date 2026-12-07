import MonopoleEquations.CuspNeckDensities.ModulusChangeSpecification
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.DensityPositivity
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

theorem traceSecondDeriv_comp_add_const (u : ℂ → ℝ) (c z : ℂ) : traceSecondDeriv (fun y => u (y + c)) z = traceSecondDeriv u (z + c) := by
  unfold traceSecondDeriv
  rw [iteratedFDeriv_comp_add_right]

theorem isSmoothNear_comp_add_const {u : ℂ → ℝ} {c z : ℂ} (h : IsSmoothNear u (z + c)) : IsSmoothNear (fun y => u (y + c)) z := by
  have ht : Tendsto (fun y : ℂ => y + c) (𝓝 z) (𝓝 (z + c)) :=
    (continuous_id.add continuous_const).continuousAt
  filter_upwards [ht.eventually h] with y hy
  exact hy.comp y (contDiffAt_id.add contDiffAt_const)

theorem gradNormSq_const (c : ℝ) (z : ℂ) : gradNormSq (fun _ => c) z = 0 := by
  simp [gradNormSq]

theorem SmoothAt.contDiffAt {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
    [NormedSpace ℝ B] {f : A → B} {x : A} (h : IsSmoothNear f x) : ContDiffAt ℝ ∞ f x := h.self_of_nhds

theorem SmoothAt.continuousAt {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
    [NormedSpace ℝ B] {f : A → B} {x : A} (h : IsSmoothNear f x) : ContinuousAt f x :=
  h.self_of_nhds.continuousAt

theorem SmoothAt.congr_of_eventuallyEq {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
    [NormedSpace ℝ B] {f g : A → B} {x : A} (h : IsSmoothNear f x) (e : f =ᶠ[𝓝 x] g) : IsSmoothNear g x := by
  have e' := e.eventuallyEq_nhds
  filter_upwards [h, e'] with y hy ey
  exact hy.congr_of_eventuallyEq ey.symm

theorem SmoothAt.comp {A B C : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
    [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C] {f : B → C} {u : A → B} {x : A}
    (hf : IsSmoothNear f (u x)) (hu : IsSmoothNear u x) : IsSmoothNear (fun y => f (u y)) x := by
  have ht : Tendsto u (𝓝 x) (𝓝 (u x)) := SmoothAt.continuousAt hu
  filter_upwards [ht.eventually hf, hu] with y hy hy'
  exact hy.comp y hy'

theorem SmoothAt.add {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {f g : A → ℝ} {x : A}
    (hf : IsSmoothNear f x) (hg : IsSmoothNear g x) : IsSmoothNear (fun y => f y + g y) x := by
  filter_upwards [hf, hg] with y a b
  exact a.add b

theorem SmoothAt.sub {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {f g : A → ℝ} {x : A}
    (hf : IsSmoothNear f x) (hg : IsSmoothNear g x) : IsSmoothNear (fun y => f y - g y) x := by
  filter_upwards [hf, hg] with y a b
  exact a.sub b

theorem SmoothAt.mul {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {f g : A → ℝ} {x : A}
    (hf : IsSmoothNear f x) (hg : IsSmoothNear g x) : IsSmoothNear (fun y => f y * g y) x := by
  filter_upwards [hf, hg] with y a b
  exact a.mul b

theorem isSmoothNear_const {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
    [NormedSpace ℝ B] (c : B) (x : A) : IsSmoothNear (fun _ : A => c) x :=
  Eventually.of_forall fun _ => contDiffAt_const

theorem isSmoothNear_of_contDiffOn {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
    [NormedSpace ℝ B] {f : A → B} {s : Set A} (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) {x : A} (hx : x ∈ s) :
    IsSmoothNear f x := by
  filter_upwards [hs.mem_nhds hx] with y hy
  exact hf.contDiffAt (hs.mem_nhds hy)

theorem continuousAt_traceSecondDeriv_of_isSmoothNear (hL : TraceSecondDerivRules) {u : ℂ → ℝ} {z : ℂ} (h : IsSmoothNear u z) : ContinuousAt (traceSecondDeriv u) z := by
  have h1 : IsSmoothNear (fun q : ℝ × ℂ => u q.2) ((0 : ℝ), z) := by
    have : IsSmoothNear (fun q : ℝ × ℂ => q.2) ((0 : ℝ), z) := Eventually.of_forall fun _ => contDiffAt_snd
    exact SmoothAt.comp (u := fun q : ℝ × ℂ => q.2) h this
  have h2 := SmoothAt.continuousAt (hL.isSmoothNear_traceSecondDeriv h1)
  have h3 : ContinuousAt (fun y : ℂ => ((0 : ℝ), y)) z := by fun_prop
  exact h2.comp (x := z) h3

theorem min_traceSecondDeriv_le_of_frequently {F A1 A2 : ℂ → ℝ} {z0 : ℂ} (hF : ContinuousAt (traceSecondDeriv F) z0)
    (h1 : ContinuousAt (traceSecondDeriv A1) z0) (h2 : ContinuousAt (traceSecondDeriv A2) z0) (S : ℂ → Prop)
    (hfr : ∃ᶠ z in 𝓝 z0, S z) (hev : ∀ᶠ z in 𝓝 z0, S z → min (traceSecondDeriv A1 z) (traceSecondDeriv A2 z) ≤ traceSecondDeriv F z) :
    min (traceSecondDeriv A1 z0) (traceSecondDeriv A2 z0) ≤ traceSecondDeriv F z0 := by
  by_contra hc
  push Not at hc
  have hm : ContinuousAt (fun z => min (traceSecondDeriv A1 z) (traceSecondDeriv A2 z)) z0 := h1.min h2
  have hlt : ∀ᶠ z in 𝓝 z0, traceSecondDeriv F z < min (traceSecondDeriv A1 z) (traceSecondDeriv A2 z) := hF.eventually_lt hm hc
  obtain ⟨z, hS, hz1, hz2⟩ := (hfr.and_eventually (hev.and hlt)).exists
  exact absurd (hz1 hS) (not_le.2 hz2)

end MonopoleEquations.DensityPositivity
