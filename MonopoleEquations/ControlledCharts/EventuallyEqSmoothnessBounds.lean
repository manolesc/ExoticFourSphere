import MonopoleEquations.ControlledCharts.CornerExpChartMultiplicity
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.CornerChartEstimates
open MonopoleEquations MonopoleEquations.BubbleGluing

lemma isSmoothNear_congr_of_eventuallyEq {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {f g : RealFourSpace → A} {x : RealFourSpace}
    (hf : IsSmoothNear f x) (h : g =ᶠ[𝓝 x] f) : IsSmoothNear g x := by
  filter_upwards [hf, h.eventuallyEq_nhds] with y hy hy2
  exact hy.congr_of_eventuallyEq hy2

lemma norm_iteratedFDeriv_le_zero_of_eventuallyEq_zero {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {f : RealFourSpace → A} {x : RealFourSpace}
    (h : f =ᶠ[𝓝 x] fun _ => 0) (j : ℕ) : ‖iteratedFDeriv ℝ j f x‖ ≤ 0 := by
  rw [(h.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_fun_zero]; simp

lemma eventually_nhds_of_forall_mem_ball {P : RealFourSpace → Prop} {x : RealFourSpace} (hx : x ∈ ball (0 : RealFourSpace) 1) (h : ∀ y ∈ ball (0 : RealFourSpace) 1, P y) :
    ∀ᶠ y in 𝓝 x, P y :=
  Filter.mem_of_superset (isOpen_ball.mem_nhds hx) h

lemma isSmoothNear_and_norm_fderiv_le_of_sub_const_eq (F G : RealFourSpace → ℝ) (a C0 : ℝ) (hFG : ∀ y ∈ ball (0 : RealFourSpace) 1, F y - a = G y)
    (hG : ∀ y ∈ ball (0 : RealFourSpace) 1, ContDiffAt ℝ ∞ G y) (hGd : ∀ y ∈ ball (0 : RealFourSpace) 1, ‖fderiv ℝ G y‖ ≤ 1 / 10 ^ 5)
    (hGi : ∀ y ∈ ball (0 : RealFourSpace) 1, ∀ j ≤ 12, ‖iteratedFDeriv ℝ j G y‖ ≤ C0) :
    ∀ x ∈ ball (0 : RealFourSpace) 1, IsSmoothNear F x ∧ ‖fderiv ℝ F x‖ ≤ 1 / 10 ^ 5 ∧
      ∀ j ≤ 12, ‖iteratedFDeriv ℝ j (fun y => F y - a) x‖ ≤ C0 := by
  intro x hx
  have h1 : F =ᶠ[𝓝 x] fun y => G y + a := eventually_nhds_of_forall_mem_ball hx fun y hy => by linarith [hFG y hy]
  have h2 : (fun y => F y - a) =ᶠ[𝓝 x] G := eventually_nhds_of_forall_mem_ball hx hFG
  refine ⟨isSmoothNear_congr_of_eventuallyEq (eventually_nhds_of_forall_mem_ball hx fun y hy => (hG y hy).add contDiffAt_const) h1, ?_, fun j hj => ?_⟩
  · rw [h1.fderiv_eq, fderiv_add_const]; exact hGd x hx
  · rw [(h2.iteratedFDeriv ℝ j).eq_of_nhds]; exact hGi x hx j hj

lemma mul_le_prod_of_one_le (f : TubeFace → ℝ) (hf : ∀ E, 1 ≤ f E) (D E : TubeFace) (hne : E ≠ D) : f D * f E ≤ ∏ F, f F := by
  rw [← Finset.mul_prod_erase _ f (Finset.mem_univ D),
    ← Finset.mul_prod_erase _ f (Finset.mem_erase.2 ⟨hne, Finset.mem_univ E⟩)]
  have h1 : (1 : ℝ) ≤ ∏ F ∈ ((Finset.univ.erase D).erase E), f F := by
    have := Finset.prod_le_prod (s := (Finset.univ.erase D).erase E) (f := fun _ => (1 : ℝ)) (g := f)
      (fun _ _ => zero_le_one) (fun i _ => hf i)
    simpa using this
  have hD := hf D; have hE := hf E
  have : 0 ≤ f D * f E := by positivity
  nlinarith

end MonopoleEquations.CornerChartEstimates
