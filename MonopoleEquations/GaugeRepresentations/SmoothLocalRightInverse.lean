import Mathlib
open scoped ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace SliceMap

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem exists_contDiffOn_rightInverse_injOn_ball {f : E → F} (hf : ContDiff ℝ ∞ f) {f' : E ≃L[ℝ] F}
    (hf' : HasFDerivAt f (f' : E →L[ℝ] F) 0) :
    ∃ (ε : ℝ) (g : F → E), 0 < ε ∧ ContDiffOn ℝ ∞ g (Metric.ball (f 0) ε) ∧ g (f 0) = 0 ∧
      (∀ y ∈ Metric.ball (f 0) ε, f (g y) = y) ∧ Set.InjOn f (Metric.ball 0 ε) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hdf : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  set U : Set E := fderiv ℝ f ⁻¹' Set.range ((↑) : (E ≃L[ℝ] F) → E →L[ℝ] F) with hU
  have hUo : IsOpen U := ContinuousLinearEquiv.isOpen.preimage hdf
  have h0U : (0 : E) ∈ U := ⟨f', hf'.fderiv.symm⟩
  set Φ := (hf.contDiffAt (x := 0)).toOpenPartialHomeomorph f hf' hn
  set Ψ := Φ.restrOpen U hUo
  have hΨc : (Ψ : E → F) = f := rfl
  have hsrc : Ψ.source = Φ.source ∩ U := Φ.restrOpen_source U hUo
  have h0s : (0 : E) ∈ Ψ.source := by
    rw [hsrc]; exact ⟨(hf.contDiffAt).mem_toOpenPartialHomeomorph_source hf' hn, h0U⟩
  have h0t : f 0 ∈ Ψ.target := by rw [← hΨc]; exact Ψ.map_source h0s
  obtain ⟨ε₁, hε₁, hb₁⟩ := Metric.isOpen_iff.1 Ψ.open_target _ h0t
  obtain ⟨ε₂, hε₂, hb₂⟩ := Metric.isOpen_iff.1 Ψ.open_source _ h0s
  refine ⟨min ε₁ ε₂, Ψ.symm, lt_min hε₁ hε₂, ?_, ?_, ?_, ?_⟩
  · intro y hy
    have hyt : y ∈ Ψ.target := hb₁ (Metric.ball_subset_ball (min_le_left _ _) hy)
    have hs : Ψ.symm y ∈ U := (hsrc ▸ Ψ.map_target hyt).2
    obtain ⟨e, he⟩ := hs
    have hd : HasFDerivAt f (e : E →L[ℝ] F) (Ψ.symm y) := by
      rw [he]; exact ((hf.differentiable (by simp)) _).hasFDerivAt
    exact (Ψ.contDiffAt_symm hyt hd hf.contDiffAt).contDiffWithinAt
  · have := Ψ.left_inv h0s
    rw [hΨc] at this; exact this
  · intro y hy
    have hyt : y ∈ Ψ.target := hb₁ (Metric.ball_subset_ball (min_le_left _ _) hy)
    have := Ψ.right_inv hyt
    rw [hΨc] at this; exact this
  · have := Ψ.injOn.mono ((Metric.ball_subset_ball (x := (0 : E)) (min_le_right ε₁ ε₂)).trans hb₂)
    rwa [hΨc] at this

end SliceMap
end MonopoleEquations
