import MonopoleEquations.BubblingCompactness.TopologicalChargeIntegrality
import MonopoleEquations.BubblingCompactness.DeterminantColumnUpdateDerivative
open scoped ContDiff Topology
open MeasureTheory Set Filter Function
noncomputable section
namespace MonopoleEquations
namespace CofactorDivergence

def indicatorCompMulDetUpdateColumn (Ω : Set RealFourSpace) (G : RealFourSpace → RealFourSpace) (ψ : RealFourSpace → ℝ) (v : RealFourSpace) (i : Fin 4) : RealFourSpace → ℝ :=
  Ω.indicator fun y => ψ (G y) * detUpdateColumn G v i y

theorem contDiffAt_detUpdateColumn (G : RealFourSpace → RealFourSpace) (v : RealFourSpace) (i : Fin 4) (x : RealFourSpace) (hG : ContDiffAt ℝ ∞ G x) :
    ContDiffAt ℝ 1 (detUpdateColumn G v i) x := by
  have hB : ContDiffAt ℝ 1 (fun y => update (fderivColumn G y) i v) x := by
    rw [contDiffAt_pi]
    intro j
    by_cases hj : j = i
    · subst hj; simpa using contDiffAt_const (c := v)
    · simp only [update_of_ne hj]
      exact (hG.fderiv_right (m := 1) one_add_one_le_infty).clm_apply contDiffAt_const
  exact detMultilinear.contDiff.contDiffAt.comp x hB

end CofactorDivergence

open CofactorDivergence in
theorem integral_fderiv_comp_mul_det_eq_zero : IntegralFDerivCompMulDetEqZero := by
  intro Ω K G ψ v hΩ hK hKΩ hG hψ hout
  have hGat : ∀ x ∈ Ω, ContDiffAt ℝ ∞ G x := fun x hx => hG.contDiffAt (hΩ.mem_nhds hx)
  have hzero : ∀ x ∈ Ω, x ∉ K → ψ (G x) = 0 := fun x hx hxK =>
    image_eq_zero_of_notMem_tsupport (hout x ⟨hx, hxK⟩)
  set F := indicatorCompMulDetUpdateColumn Ω G ψ v with hFdef
  have hFK : ∀ i, ∀ x ∉ K, F i =ᶠ[𝓝 x] 0 := by
    intro i x hx
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy
    by_cases hyΩ : y ∈ Ω
    · simp [F, indicatorCompMulDetUpdateColumn, indicator_of_mem hyΩ, hzero y hyΩ hy]
    · simp [F, indicatorCompMulDetUpdateColumn, indicator_of_notMem hyΩ]
  have hFΩ : ∀ i, ∀ x ∈ Ω, F i =ᶠ[𝓝 x] fun y => ψ (G y) * detUpdateColumn G v i y := by
    intro i x hx
    filter_upwards [hΩ.mem_nhds hx] with y hy
    simp [F, indicatorCompMulDetUpdateColumn, indicator_of_mem hy]
  have hF1 : ∀ i, ContDiff ℝ 1 (F i) := by
    intro i
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ Ω
    · have h1 : ContDiffAt ℝ 1 (fun y => ψ (G y)) x :=
        ((hψ.contDiffAt).comp x (hGat x hx)).of_le (by exact_mod_cast le_top)
      exact (h1.mul (contDiffAt_detUpdateColumn G v i x (hGat x hx))).congr_of_eventuallyEq (hFΩ i x hx)
    · exact contDiffAt_const.congr_of_eventuallyEq (hFK i x fun h => hx (hKΩ h))
  have hFs : ∀ i, HasCompactSupport (F i) := fun i =>
    HasCompactSupport.intro hK fun x hx => (hFK i x hx).eq_of_nhds
  have hI2 : ∀ i, Integrable fun x => fderiv ℝ (F i) x (EuclideanSpace.single i 1) := fun i =>
    (((hF1 i).continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      ((hFs i).fderiv_apply (𝕜 := ℝ) _)
  have hint : ∀ i, ∫ x, fderiv ℝ (F i) x (EuclideanSpace.single i 1) = 0 := by
    intro i
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (f := fun _ : RealFourSpace => (1 : ℝ)) (g := F i) (v := EuclideanSpace.single i 1)
      (by simp) (by simpa using hI2 i)
      (by simpa using (hF1 i).continuous.integrable_of_hasCompactSupport (hFs i))
      (fun _ _ => differentiableAt_const _) (fun x _ => (hF1 i).differentiable one_ne_zero x)
    simpa using h
  have hpt : EqOn (fun x => fderiv ℝ ψ (G x) v * (fderiv ℝ G x).det)
      (fun x => ∑ i, fderiv ℝ (F i) x (EuclideanSpace.single i 1)) Ω := by
    intro x hx
    simp only
    rw [← sum_fderiv_comp_mul_detUpdateColumn_eq_fderiv_mul_det G ψ v x (hGat x hx) hψ]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(hFΩ i x hx).fderiv_eq]
  have hoff : ∀ x ∉ Ω, ∑ i, fderiv ℝ (F i) x (EuclideanSpace.single i 1) = 0 := by
    intro x hx
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [(hFK i x fun h => hx (hKΩ h)).fderiv_eq]
    simp
  rw [setIntegral_congr_fun hΩ.measurableSet hpt, setIntegral_eq_integral_of_forall_compl_eq_zero hoff,
    integral_finsetSum _ fun i _ => hI2 i]
  exact Finset.sum_eq_zero fun i _ => hint i

instance instFactCofactorDivergenceFree : Fact IntegralFDerivCompMulDetEqZero := ⟨integral_fderiv_comp_mul_det_eq_zero⟩

end MonopoleEquations
