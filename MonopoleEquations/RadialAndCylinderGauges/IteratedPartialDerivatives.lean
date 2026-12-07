import MonopoleEquations.RadialAndCylinderGauges.DbarEstimatesAndGauges
open scoped ContDiff Topology
open MeasureTheory Filter Metric Set
noncomputable section
namespace MonopoleEquations
namespace NonlinearDbarRegularity
open PlanarFieldEquations

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def partialDeriv (w : ℂ) (g : ℂ → E) (z : ℂ) : E := fderiv ℝ g z w

noncomputable def iteratedPartialDeriv : (n : ℕ) → (Fin n → ℂ) → (ℂ → E) → ℂ → E
  | 0, _, f => f
  | n + 1, τ, f => partialDeriv (τ 0) (iteratedPartialDeriv n (Fin.tail τ) f)

theorem eqOn_partialDeriv_of_eqOn {U : Set ℂ} (hU : IsOpen U) {g h : ℂ → E} (w : ℂ) (hgh : EqOn g h U) :
    EqOn (partialDeriv w g) (partialDeriv w h) U := by
  intro z hz
  have : g =ᶠ[𝓝 z] h := Filter.eventually_of_mem (hU.mem_nhds hz) hgh
  simp only [partialDeriv, this.fderiv_eq]

theorem contDiffOn_partialDeriv {U : Set ℂ} (hU : IsOpen U) {g : ℂ → E} (w : ℂ) (hg : ContDiffOn ℝ ∞ g U) :
    ContDiffOn ℝ ∞ (partialDeriv w g) U := by
  have h1 : ContDiffOn ℝ ∞ (fun z => fderiv ℝ g z) U := hg.fderiv_of_isOpen hU (by simp)
  exact h1.clm_apply contDiffOn_const

theorem contDiffOn_iteratedPartialDeriv {U : Set ℂ} (hU : IsOpen U) {f : ℂ → E} (hf : ContDiffOn ℝ ∞ f U) :
    ∀ (n : ℕ) (τ : Fin n → ℂ), ContDiffOn ℝ ∞ (iteratedPartialDeriv n τ f) U
  | 0, _ => hf
  | n + 1, τ => contDiffOn_partialDeriv hU _ (contDiffOn_iteratedPartialDeriv hU hf n (Fin.tail τ))

theorem differentiableAt_iteratedFDeriv {U : Set ℂ} (hU : IsOpen U) {f : ℂ → E} (hf : ContDiffOn ℝ ∞ f U) (n : ℕ)
    {z : ℂ} (hz : z ∈ U) : DifferentiableAt ℝ (iteratedFDeriv ℝ n f) z := by
  have h1 := hf.differentiableOn_iteratedFDerivWithin (m := n) (by exact_mod_cast WithTop.coe_lt_top _)
    hU.uniqueDiffOn
  have h2 : DifferentiableAt ℝ (iteratedFDerivWithin ℝ n f U) z := h1.differentiableAt (hU.mem_nhds hz)
  exact h2.congr_of_eventuallyEq (Filter.eventually_of_mem (hU.mem_nhds hz)
    (fun y hy => (iteratedFDerivWithin_of_isOpen n hU hy).symm))

theorem iteratedPartialDeriv_eq_iteratedFDeriv {U : Set ℂ} (hU : IsOpen U) {f : ℂ → E} (hf : ContDiffOn ℝ ∞ f U) :
    ∀ (n : ℕ) (τ : Fin n → ℂ), ∀ z ∈ U, iteratedPartialDeriv n τ f z = iteratedFDeriv ℝ n f z τ
  | 0, τ, z, _ => by simp [iteratedPartialDeriv]
  | n + 1, τ, z, hz => by
    have ih : iteratedPartialDeriv n (Fin.tail τ) f =ᶠ[𝓝 z] fun y => iteratedFDeriv ℝ n f y (Fin.tail τ) :=
      Filter.eventually_of_mem (hU.mem_nhds hz) (fun y hy => iteratedPartialDeriv_eq_iteratedFDeriv hU hf n _ y hy)
    show fderiv ℝ (iteratedPartialDeriv n (Fin.tail τ) f) z (τ 0) = _
    rw [ih.fderiv_eq, fderiv_continuousMultilinear_apply_const_apply (differentiableAt_iteratedFDeriv hU hf n hz),
      iteratedFDeriv_succ_apply_left]

end
end NonlinearDbarRegularity
end MonopoleEquations
