import MonopoleEquations.ThickenedFiniteIndexSystems.FiniteIndexRelativeSign
open scoped Topology
noncomputable section
namespace MonopoleEquations
namespace ThickeningRealizationConditions

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem exists_rightInverse_of_surjective (T : E →L[ℝ] F) (hT : Function.Surjective T) (hk : FiniteDimensional ℝ T.ker) :
    ∃ R : F →L[ℝ] E, ∀ y, T (R y) = y := by
  obtain ⟨p, hp⟩ := Submodule.ClosedComplemented.of_finiteDimensional (𝕜 := ℝ) T.ker
  set C : Submodule ℝ E := (p : E →L[ℝ] T.ker).ker with hCdef
  have hC : IsClosed (C : Set E) := p.isClosed_ker
  have : CompleteSpace C := hC.completeSpace_coe
  let Tc : C →L[ℝ] F := T.comp C.subtypeL
  have hinj : LinearMap.ker (Tc : C →ₗ[ℝ] F) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    have hxk : (x : E) ∈ T.ker := hx
    have h1 : p (x : E) = ⟨x, hxk⟩ := hp ⟨x, hxk⟩
    have h2 : p (x : E) = 0 := x.2
    rw [h2] at h1
    ext
    have := congrArg Subtype.val h1
    simpa using this.symm
  have hsurj : LinearMap.range (Tc : C →ₗ[ℝ] F) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro y
    obtain ⟨x, rfl⟩ := hT y
    have hpx : T ((p x : T.ker) : E) = 0 := (p x).2
    refine ⟨⟨x - (p x : E), ?_⟩, ?_⟩
    · show p (x - (p x : E)) = 0
      rw [map_sub, hp (p x), sub_self]
    · show T (x - (p x : E)) = T x
      rw [map_sub, hpx, sub_zero]
  let e := ContinuousLinearEquiv.ofBijective Tc hinj hsurj
  refine ⟨C.subtypeL.comp (e.symm : F →L[ℝ] C), fun y => ?_⟩
  show Tc (e.symm y) = y
  exact e.apply_symm_apply y

theorem isOpen_setOf_surjective_of_finiteDimensional_ker {Z : Type} [TopologicalSpace Z] (P : Z → E →L[ℝ] F) (hP : Continuous P)
    (hfin : ∀ z, FiniteDimensional ℝ (P z).ker) : IsOpen {z | Function.Surjective (P z)} := by
  rw [isOpen_iff_mem_nhds]
  intro z₀ hz₀
  obtain ⟨R, hR⟩ := exists_rightInverse_of_surjective (P z₀) hz₀ (hfin z₀)
  have hc : Continuous fun z => (P z).comp R := hP.clm_comp continuous_const
  have hU : IsOpen {z | IsUnit ((P z).comp R)} := (Units.isOpen).preimage hc
  have h1 : (P z₀).comp R = 1 := by ext y; simp [hR]
  refine Filter.mem_of_superset (hU.mem_nhds (by simp [h1])) ?_
  intro z hz y
  obtain ⟨u, hu⟩ := hz
  refine ⟨R (((u⁻¹ : (F →L[ℝ] F)ˣ) : F →L[ℝ] F) y), ?_⟩
  have : ((u : F →L[ℝ] F) * ((u⁻¹ : (F →L[ℝ] F)ˣ) : F →L[ℝ] F)) y = y := by simp
  rw [hu] at this
  simpa using this

theorem index_eq_finrank_ker_of_surjective (T : E →L[ℝ] F) (hT : Function.Surjective T) :
    index T = (Module.finrank ℝ T.ker : ℤ) := by
  unfold index
  have h : LinearMap.range (T : E →ₗ[ℝ] F) = ⊤ := LinearMap.range_eq_top.mpr hT
  have : Module.finrank ℝ (F ⧸ LinearMap.range (T : E →ₗ[ℝ] F)) = 0 := by
    rw [h]
    have : Subsingleton (F ⧸ (⊤ : Submodule ℝ F)) := Submodule.Quotient.subsingleton_iff.mpr rfl
    exact Module.finrank_zero_of_subsingleton
  simp only [this]
  simp

end ThickeningRealizationConditions
end MonopoleEquations
