import MonopoleEquations.ThickenedFiniteIndexSystems.FiniteIndexRelativeSign
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace StabilizedGaugeSystem

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem eventually_nhds_surjective (T : E →L[ℝ] F) (hT : Function.Surjective T) :
    ∀ᶠ S : E →L[ℝ] F in 𝓝 T, Function.Surjective S := by
  obtain ⟨fs, hfs⟩ := ContinuousLinearMap.exists_nonlinearRightInverse_of_surjective T
    (LinearMap.range_eq_top.2 hT)
  have hN : (0 : ℝ) < (fs.nnnorm : ℝ)⁻¹ := by positivity
  filter_upwards [Metric.ball_mem_nhds T hN] with S hS
  rw [Metric.mem_ball, dist_eq_norm] at hS
  intro y
  have happ : ApproximatesLinearOn (S : E → F) T univ ‖S - T‖₊ := by
    intro a _ b _
    have : S a - S b - T (a - b) = (S - T) (a - b) := by
      simp [map_sub]; abel
    rw [this]
    exact (S - T).le_opNorm _
  set c : ℝ := (fs.nnnorm : ℝ)⁻¹ - ‖S - T‖ with hc
  have hcpos : 0 < c := by rw [hc]; linarith
  have hsurj := happ.surjOn_closedBall_of_nonlinearRightInverse fs (b := 0) (ε := ‖y‖ / c)
    (by positivity) (subset_univ _)
  have hy : y ∈ Metric.closedBall (S 0) (((fs.nnnorm : ℝ)⁻¹ - ((‖S - T‖₊ : NNReal) : ℝ)) * (‖y‖ / c)) := by
    rw [coe_nnnorm, ← hc, map_zero, Metric.mem_closedBall, dist_zero_right]
    rw [mul_div_cancel₀ _ hcpos.ne']
  obtain ⟨a, -, ha⟩ := hsurj hy
  exact ⟨a, ha⟩
end

section
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem hasFDerivAt_comp_mk_right (f : E × F → G) (p : E × F) (hf : DifferentiableAt ℝ f p) :
    HasFDerivAt (fun y => f (p.1, y)) (fderiv ℝ f p ∘L ContinuousLinearMap.inr ℝ E F) p.2 := by
  have h := hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2
  have hf' : HasFDerivAt f (fderiv ℝ f p) (p.1, p.2) := hf.hasFDerivAt
  exact hf'.comp p.2 h

theorem differentiableAt_comp_mk_right (f : E × F → G) (a : E) (b : F) (hf : DifferentiableAt ℝ f (a, b)) :
    DifferentiableAt ℝ (fun y => f (a, y)) b :=
  (hasFDerivAt_comp_mk_right f (a, b) hf).differentiableAt

theorem fderiv_apply_const {c : E → F →L[ℝ] G} {x : E} (hc : DifferentiableAt ℝ c x) (ξ : F) (v : E) :
    fderiv ℝ (fun y => c y ξ) x v = fderiv ℝ c x v ξ := by
  have h := hc.hasFDerivAt.clm_apply (hasFDerivAt_const ξ x)
  rw [h.fderiv]
  simp
end

end StabilizedGaugeSystem
end MonopoleEquations
