import Mathlib
import MonopoleEquations.BubbleTreeModels.EquivariantMultisection
import MonopoleEquations.BubbleTreeModels.DeterminantDerivativeIntegral

namespace MonopoleEquations.DeterminantDerivativeIntegral
open MeasureTheory Metric Set Filter Topology

theorem det_eq_zero_of_apply_coord_eq_zero {n : ℕ} (A : StandardInnerSpace n →L[ℝ] StandardInnerSpace n) (i : Fin n) (h : ∀ v, A v i = 0) :
    A.det = 0 := by
  by_contra hd
  have hu : IsUnit (A : StandardInnerSpace n →ₗ[ℝ] StandardInnerSpace n) :=
    (LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hd)
  obtain ⟨v, hv⟩ := ((Module.End.isUnit_iff _).1 hu).2 (EuclideanSpace.single i 1)
  have := h v
  rw [show A v = EuclideanSpace.single i 1 from hv] at this
  simp at this

end MonopoleEquations.DeterminantDerivativeIntegral

namespace MonopoleEquations
open MeasureTheory Metric Set Filter Topology MonopoleEquations.DeterminantDerivativeIntegral
open scoped Manifold ContDiff

theorem determinant_isNullLagrangian : DeterminantIsNullLagrangian := by
  intro n U F f i hU hF hf hfc hfU
  have hn : 0 < n := i.pos
  obtain ⟨L, hLc, hfL, hLU⟩ := exists_compact_between hfc.isCompact hU hfU
  obtain ⟨χ, hχ1, hχ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, StandardInnerSpace n)
    (n := 1) (isClosed_tsupport f) hfL
  have hχ : ContDiff ℝ 1 (χ : StandardInnerSpace n → ℝ) := contMDiff_iff_contDiff.1 χ.contMDiff
  have hLcl : IsClosed L := hLc.isClosed
  have hF1 : ContDiffOn ℝ 1 F U := hF.of_le (by exact_mod_cast le_top)
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast le_top)
  set Φ : StandardInnerSpace n → StandardInnerSpace n := fun y => F y + (f y - F y i) • EuclideanSpace.single i (1:ℝ) with hΦ
  set G : StandardInnerSpace n → StandardInnerSpace n := fun y => (χ y) • Φ y with hGdef
  have hFi : ContDiffOn ℝ 1 (fun y => F y i) U := by
    have := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hF1
    simpa [Function.comp_def] using this
  have hΦU : ContDiffOn ℝ 1 Φ U := hF1.add ((hf1.contDiffOn.sub hFi).smul contDiffOn_const)
  have hG : ContDiff ℝ 1 G := by
    refine contDiff_iff_contDiffAt.2 fun x => ?_
    by_cases hx : x ∈ U
    · exact hχ.contDiffAt.smul (hΦU.contDiffAt (hU.mem_nhds hx))
    · have hxL : x ∉ L := fun h => hx (hLU h)
      have : G =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [hLcl.isOpen_compl.mem_nhds hxL] with y hy
        simp [hGdef, hχ0 y hy]
      exact contDiffAt_const.congr_of_eventuallyEq this
  have hGsupp : tsupport G ⊆ L := by
    refine closure_minimal ?_ hLcl
    intro y hy
    by_contra hyL
    exact hy (by simp [hGdef, hχ0 y hyL])
  have hGc : HasCompactSupport G := hLc.of_isClosed_subset (isClosed_tsupport _) hGsupp
  obtain ⟨R, hR⟩ := hLc.isBounded.subset_closedBall (0 : StandardInnerSpace n)
  have hfL' : tsupport f ⊆ L := hfL.trans interior_subset
  have hGi : ∀ y, G y i = f y := by
    intro y
    by_cases hy : f y = 0
    · simp [hGdef, hΦ, hy]
    · have := hχ1.self_of_nhdsSet y (subset_tsupport _ hy)
      simp [hGdef, hΦ, this]
  have hzero : ∀ x ∉ tsupport f, (fderiv ℝ G x).det = 0 := by
    intro x hx
    apply det_eq_zero_of_apply_coord_eq_zero _ i
    intro v
    have h1 : HasFDerivAt (⇑(EuclideanSpace.proj (𝕜 := ℝ) i) ∘ G)
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ G x)) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x
        ((hG.differentiable one_ne_zero) x).hasFDerivAt
    have h2 : HasFDerivAt (⇑(EuclideanSpace.proj (𝕜 := ℝ) i) ∘ G) (0 : StandardInnerSpace n →L[ℝ] ℝ) x := by
      have hf0 : f =ᶠ[𝓝 x] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 hx
      refine (hasFDerivAt_const (0:ℝ) x).congr_of_eventuallyEq ?_
      filter_upwards [hf0] with y hy
      have := hGi y
      simp only [Function.comp_apply] at this ⊢
      simp [this, hy]
    have := congrArg (fun L => L v) (h1.unique h2)
    simpa using this
  have heq : ∀ x ∈ tsupport f, (fderiv ℝ Φ x).det = (fderiv ℝ G x).det := by
    intro x hx
    have : G =ᶠ[𝓝 x] Φ := by
      filter_upwards [hχ1.filter_mono (nhds_le_nhdsSet hx)] with y hy
      simp [hGdef, hy]
    rw [this.fderiv_eq]
  rw [setIntegral_congr_fun (isClosed_tsupport f).measurableSet heq]
  rw [← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (measurableSet_closedBall (x := (0 : StandardInnerSpace n)) (ε := R + 1))
    (fun x hx => closedBall_subset_closedBall (by linarith) (hR (hfL' hx)))
    (fun x hx => hzero x hx.2)]
  exact integral_det_fderiv_eq_zero hn G hG hGc R (hGsupp.trans hR)

instance instFactDeterminantIsNullLagrangian : Fact DeterminantIsNullLagrangian := ⟨determinant_isNullLagrangian⟩

end MonopoleEquations
