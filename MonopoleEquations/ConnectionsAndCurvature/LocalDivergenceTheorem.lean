import MonopoleEquations.ConnectionsAndCurvature.ProductRuleIdentities
import MonopoleEquations.ConnectionsAndCurvature.FrameStructureCoefficients
open scoped RealInnerProductSpace ContDiff Topology
open MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace CompactSupportDivergence

theorem integral_fderiv_eq_zero_of_hasCompactSupport {F : RealFourSpace → ℝ} (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F)
    (v : RealFourSpace) : ∫ x, fderiv ℝ F x v = 0 := by
  have hd : Differentiable ℝ F := hF.differentiable one_ne_zero
  have hcont : Continuous fun x => fderiv ℝ F x v :=
    (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hcs : HasCompactSupport fun x => fderiv ℝ F x v :=
    (hc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : RealFourSpace →L[ℝ] ℝ => L v) (by simp)
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure RealFourSpace))
    (f := F) (g := fun _ => (1 : ℝ)) (v := v)
    (by simpa using hcont.integrable_of_hasCompactSupport hcs)
    (by simp) (by simpa using hF.continuous.integrable_of_hasCompactSupport hc)
    (fun x _ => hd x) (fun x _ => differentiableAt_const _)
  simp at h
  linarith

end CompactSupportDivergence
open CompactSupportDivergence

theorem localDivergenceTheorem_of_coordinateFormula [Fact DivergenceCoordinateFormula] : LocalDivergenceTheorem := by
  have hDC : DivergenceCoordinateFormula := @Fact.out DivergenceCoordinateFormula _
  intro e U K w he hK hKU hw hw0
  have hU := he.isOpen
  set G : Fin 4 → RealFourSpace → ℝ := fun m y => e.volumeDensity y * e y (w y) m with hG
  set F : Fin 4 → RealFourSpace → ℝ := fun m => U.indicator (G m) with hF
  have hGs : ∀ m, ContDiffOn ℝ 1 (G m) U := by
    intro m
    have h1 : ContDiffOn ℝ 1 e.volumeDensity U := he.contDiffOn_volumeDensity.of_le (by exact_mod_cast le_top)
    have h2 : ContDiffOn ℝ 1 e U := he.contDiffOn.of_le (by exact_mod_cast le_top)
    have h3 : ContDiffOn ℝ 1 (fun y => e y (w y)) U := h2.clm_apply hw
    have h4 : ContDiffOn ℝ 1 (fun y => e y (w y) m) U :=
      ((piLpProj ℝ m).contDiff.comp_contDiffOn h3 :)
    exact h1.mul h4
  have hFK : ∀ m, ∀ y, y ∉ K → F m y = 0 := by
    intro m y hy
    by_cases hyU : y ∈ U
    · simp [hF, hG, Set.indicator_of_mem hyU, hw0 y hyU hy]
    · simp [hF, Set.indicator_of_notMem hyU]
  have hFU : ∀ m, ∀ x ∈ U, F m =ᶠ[𝓝 x] G m := fun m x hx =>
    Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy => by simp [hF, Set.indicator_of_mem hy]
  have hFK' : ∀ m, ∀ x, x ∉ K → F m =ᶠ[𝓝 x] fun _ => 0 := fun m x hx =>
    Filter.eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hx) fun y hy => hFK m y hy
  have hFs : ∀ m, ContDiff ℝ 1 (F m) := by
    intro m
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ U
    · exact ((hGs m).contDiffAt (hU.mem_nhds hx)).congr_of_eventuallyEq (hFU m x hx)
    · have hxK : x ∉ K := fun h => hx (hKU h)
      exact contDiffAt_const.congr_of_eventuallyEq (hFK' m x hxK)
  have hFc : ∀ m, HasCompactSupport (F m) := fun m =>
    HasCompactSupport.intro hK fun y hy => hFK m y hy
  have hpt : ∀ x, U.indicator (fun x => divergence e (0 : Connection ℝ) w x * e.volumeDensity x) x =
      ∑ m, fderiv ℝ (F m) x (EuclideanSpace.single m 1) := by
    intro x
    by_cases hx : x ∈ U
    · rw [Set.indicator_of_mem hx, mul_comm]
      have hwd : DifferentiableAt ℝ w x :=
        (hw.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
      rw [hDC he x hx hwd]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [(hFU m x hx).fderiv_eq]
    · rw [Set.indicator_of_notMem hx]
      have hxK : x ∉ K := fun h => hx (hKU h)
      symm
      refine Finset.sum_eq_zero fun m _ => ?_
      rw [(hFK' m x hxK).fderiv_eq]
      simp
  rw [← integral_indicator hU.measurableSet]
  simp_rw [hpt]
  rw [integral_finsetSum]
  · exact Finset.sum_eq_zero fun m _ => integral_fderiv_eq_zero_of_hasCompactSupport (hFs m) (hFc m) _
  · intro m _
    exact ((hFs m).continuous_fderiv one_ne_zero |>.clm_apply continuous_const).integrable_of_hasCompactSupport
      (((hFc m).fderiv (𝕜 := ℝ)).comp_left (g := fun L : RealFourSpace →L[ℝ] ℝ => L _) (by simp))

instance instFactLocalDivergenceTheoremOfDivergenceCoordinateFormula [Fact DivergenceCoordinateFormula] : Fact LocalDivergenceTheorem := ⟨localDivergenceTheorem_of_coordinateFormula⟩

end MonopoleEquations
