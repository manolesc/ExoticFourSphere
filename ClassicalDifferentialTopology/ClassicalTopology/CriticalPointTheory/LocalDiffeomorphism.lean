import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

open Set

namespace ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem exists_openPartialHomeomorph_contDiffOn_symm_fderiv_equiv {f : E → F} {U : Set E} {a : E}
    {n : WithTop ℕ∞} (hU : IsOpen U) (ha : a ∈ U) (hf : ContDiffOn ℝ n f U) (hn : 1 ≤ n)
    (f' : E ≃L[ℝ] F) (hf' : HasFDerivAt f (f' : E →L[ℝ] F) a) :
    ∃ φ : OpenPartialHomeomorph E F, (φ : E → F) = f ∧ a ∈ φ.source ∧ φ.source ⊆ U ∧
      ContDiffOn ℝ n φ φ.source ∧ ContDiffOn ℝ n φ.symm φ.target ∧
      ∀ x ∈ φ.source, ∃ e : E ≃L[ℝ] F, HasFDerivAt f (e : E →L[ℝ] F) x := by
  have hn0 : n ≠ 0 := ENat.one_le_iff_ne_zero_withTop.mp hn
  have hfa : ContDiffAt ℝ n f a := hf.contDiffAt (hU.mem_nhds ha)
  set U' : Set E := U ∩ fderiv ℝ f ⁻¹' range ((↑) : (E ≃L[ℝ] F) → E →L[ℝ] F) with hU'def
  have hU' : IsOpen U' :=
    (hf.continuousOn_fderiv_of_isOpen hU hn).isOpen_inter_preimage hU
      ContinuousLinearEquiv.isOpen
  have hderiv : ∀ x ∈ U', ∃ e : E ≃L[ℝ] F, HasFDerivAt f (e : E →L[ℝ] F) x := by
    rintro x ⟨hxU, e, he⟩
    refine ⟨e, ?_⟩
    rw [he]
    exact ((hf.contDiffAt (hU.mem_nhds hxU)).differentiableAt hn0).hasFDerivAt
  set φ₀ := hfa.toOpenPartialHomeomorph f hf' hn0 with hφ₀def
  refine ⟨φ₀.restrOpen U' hU', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · rw [OpenPartialHomeomorph.restrOpen_source]
    exact ⟨hfa.mem_toOpenPartialHomeomorph_source hf' hn0, ha, f', hf'.fderiv.symm⟩
  · rw [OpenPartialHomeomorph.restrOpen_source]
    exact fun x hx => hx.2.1
  · rw [OpenPartialHomeomorph.restrOpen_source]
    exact hf.mono fun x hx => hx.2.1
  · intro y hy
    have hx : (φ₀.restrOpen U' hU').symm y ∈ U' := by
      have := (φ₀.restrOpen U' hU').map_target hy
      rw [OpenPartialHomeomorph.restrOpen_source] at this
      exact this.2
    obtain ⟨e, he⟩ := hderiv _ hx
    exact ((φ₀.restrOpen U' hU').contDiffAt_symm hy he
      (hf.contDiffAt (hU.mem_nhds hx.1))).contDiffWithinAt
  · rw [OpenPartialHomeomorph.restrOpen_source]
    exact fun x hx => hderiv x hx.2

theorem exists_openPartialHomeomorph_contDiffOn_symm {f : E → F} {U : Set E} {a : E}
    {n : WithTop ℕ∞} (hU : IsOpen U) (ha : a ∈ U) (hf : ContDiffOn ℝ n f U) (hn : 1 ≤ n)
    (f' : E ≃L[ℝ] F) (hf' : HasFDerivAt f (f' : E →L[ℝ] F) a) :
    ∃ φ : OpenPartialHomeomorph E F, (φ : E → F) = f ∧ a ∈ φ.source ∧ φ.source ⊆ U ∧
      ContDiffOn ℝ n φ φ.source ∧ ContDiffOn ℝ n φ.symm φ.target := by
  obtain ⟨φ, h₁, h₂, h₃, h₄, h₅, -⟩ :=
    exists_openPartialHomeomorph_contDiffOn_symm_fderiv_equiv hU ha hf hn f' hf'
  exact ⟨φ, h₁, h₂, h₃, h₄, h₅⟩

end ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory
