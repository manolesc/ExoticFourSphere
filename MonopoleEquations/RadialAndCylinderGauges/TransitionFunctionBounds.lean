import MonopoleEquations.RadialAndCylinderGauges.IteratedDerivProductBounds
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Filter Metric
noncomputable section
namespace MonopoleEquations
namespace GaugeIteratedDerivBounds
open PlanarFieldEquations

def reSmulRightCLM : GaugeAmbientAlgebra 2 2 →L[ℝ] ℂ →L[ℝ] GaugeAmbientAlgebra 2 2 := ContinuousLinearMap.smulRightL ℝ ℂ (GaugeAmbientAlgebra 2 2) Complex.reCLM
def imSmulRightCLM : GaugeAmbientAlgebra 2 2 →L[ℝ] ℂ →L[ℝ] GaugeAmbientAlgebra 2 2 := ContinuousLinearMap.smulRightL ℝ ℂ (GaugeAmbientAlgebra 2 2) Complex.imCLM

theorem reSmulRightCLM_apply (v : GaugeAmbientAlgebra 2 2) : reSmulRightCLM v = Complex.reCLM.smulRight v := by
  first | rfl | exact ContinuousLinearMap.ext fun x => by simp [reSmulRightCLM]
theorem imSmulRightCLM_apply (v : GaugeAmbientAlgebra 2 2) : imSmulRightCLM v = Complex.imCLM.smulRight v := by
  first | rfl | exact ContinuousLinearMap.ext fun x => by simp [imSmulRightCLM]

def gaugeIntertwiningDefect (g : ℂ → GaugeAmbientAlgebra 2 2) (c : ℂ → GaugeAlgebra) (v : ℂ) (w : ℂ) : GaugeAmbientAlgebra 2 2 :=
  g w * InfinitesimalGaugeAlgebra.toGaugeAlgebra (c w) - InfinitesimalGaugeAlgebra.toGaugeAlgebra (gaugeTransformComponent g c v w) * g w

def toGaugeAlgebraNormMulAbs (K : ℝ) : ℝ := ‖(InfinitesimalGaugeAlgebra.toGaugeAlgebra : GaugeAlgebra →L[ℝ] GaugeAmbientAlgebra 2 2)‖ * |K|

variable {U : Set ℂ} {g : ℂ → GaugeAmbientAlgebra 2 2} {z : ℂ}

theorem fderiv_eventuallyEq_gaugeIntertwiningDefect (hU : IsOpen U) (hg : IsSmoothUnitaryGauge U g) (hz : z ∈ U) (a b : ℂ → GaugeAlgebra) :
    fderiv ℝ g =ᶠ[𝓝 z] fun w => reSmulRightCLM (gaugeIntertwiningDefect g a 1 w) + imSmulRightCLM (gaugeIntertwiningDefect g b Complex.I w) := by
  filter_upwards [hU.mem_nhds hz] with w hw
  rw [eq_reCLM_smulRight_add_imCLM_smulRight (fderiv ℝ g w), reSmulRightCLM_apply, imSmulRightCLM_apply, gaugeIntertwiningDefect, gaugeIntertwiningDefect, fderiv_apply_eq_mul_sub_gaugeTransformComponent_mul hU hg hw a 1,
    fderiv_apply_eq_mul_sub_gaugeTransformComponent_mul hU hg hw b Complex.I]

theorem contDiffOn_toGaugeAlgebra_comp {c : ℂ → GaugeAlgebra} (hc : ContDiffOn ℝ ∞ c U) :
    ContDiffOn ℝ ∞ (fun w => InfinitesimalGaugeAlgebra.toGaugeAlgebra (c w)) U :=
  InfinitesimalGaugeAlgebra.toGaugeAlgebra.contDiff.comp_contDiffOn hc

theorem contDiffOn_gaugeIntertwiningDefect (hU : IsOpen U) (hg : IsSmoothUnitaryGauge U g) {c : ℂ → GaugeAlgebra} (hc : ContDiffOn ℝ ∞ c U) (v : ℂ) :
    ContDiffOn ℝ ∞ (gaugeIntertwiningDefect g c v) U :=
  (hg.contDiffOn.mul (contDiffOn_toGaugeAlgebra_comp hc)).sub ((contDiffOn_toGaugeAlgebra_comp (contDiffOn_gaugeTransformComponent hU hg hc v)).mul hg.contDiffOn)

theorem contDiffAt_of_contDiffOn_of_isOpen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℂ → E}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hz : z ∈ U) (n : ℕ) : ContDiffAt ℝ n f z :=
  (hf.contDiffAt (hU.mem_nhds hz)).of_le (natCast_le_top n)

theorem norm_iteratedFDeriv_toGaugeAlgebra_comp_le {c : ℂ → GaugeAlgebra} (hU : IsOpen U) (hc : ContDiffOn ℝ ∞ c U) (hz : z ∈ U) {n : ℕ}
    {K : ℝ} (hb : ∀ i ≤ n, ‖iteratedFDeriv ℝ i c z‖ ≤ K) :
    ∀ i ≤ n, ‖iteratedFDeriv ℝ i (fun w => InfinitesimalGaugeAlgebra.toGaugeAlgebra (c w)) z‖ ≤ toGaugeAlgebraNormMulAbs K := fun i hi =>
  (norm_iteratedFDeriv_clm_comp_le _ (contDiffAt_of_contDiffOn_of_isOpen hU hc hz i)).trans
    (mul_le_mul_of_nonneg_left ((hb i hi).trans (le_abs_self K)) (norm_nonneg _))

theorem norm_iteratedFDeriv_gaugeIntertwiningDefect_le (hU : IsOpen U) (hg : IsSmoothUnitaryGauge U g) (hz : z ∈ U) {c : ℂ → GaugeAlgebra} (hc : ContDiffOn ℝ ∞ c U)
    (v : ℂ) (n : ℕ) {α K : ℝ} (hα : 0 ≤ α) (hgb : ∀ i ≤ n, ‖iteratedFDeriv ℝ i g z‖ ≤ α)
    (hcb : ∀ i ≤ n, ‖iteratedFDeriv ℝ i c z‖ ≤ K)
    (hcb' : ∀ i ≤ n, ‖iteratedFDeriv ℝ i (gaugeTransformComponent g c v) z‖ ≤ K) :
    ‖iteratedFDeriv ℝ n (gaugeIntertwiningDefect g c v) z‖ ≤ 2 * (2 ^ n * α * toGaugeAlgebraNormMulAbs K) := by
  have hM : 0 ≤ toGaugeAlgebraNormMulAbs K := mul_nonneg (norm_nonneg _) (abs_nonneg K)
  have e : gaugeIntertwiningDefect g c v = (fun w => g w * InfinitesimalGaugeAlgebra.toGaugeAlgebra (c w)) - fun w => InfinitesimalGaugeAlgebra.toGaugeAlgebra (gaugeTransformComponent g c v w) * g w := rfl
  have h1 := norm_iteratedFDeriv_mul_le_two_pow_mul hU hg.contDiffOn (contDiffOn_toGaugeAlgebra_comp hc) hz n hα hM hgb (norm_iteratedFDeriv_toGaugeAlgebra_comp_le hU hc hz hcb)
  have h2 := norm_iteratedFDeriv_mul_le_two_pow_mul hU (contDiffOn_toGaugeAlgebra_comp (contDiffOn_gaugeTransformComponent hU hg hc v)) hg.contDiffOn hz n hM hα
    (norm_iteratedFDeriv_toGaugeAlgebra_comp_le hU (contDiffOn_gaugeTransformComponent hU hg hc v) hz hcb') hgb
  rw [e, iteratedFDeriv_sub_apply (contDiffAt_of_contDiffOn_of_isOpen hU (hg.contDiffOn.mul (contDiffOn_toGaugeAlgebra_comp hc)) hz n)
    (contDiffAt_of_contDiffOn_of_isOpen hU ((contDiffOn_toGaugeAlgebra_comp (contDiffOn_gaugeTransformComponent hU hg hc v)).mul hg.contDiffOn) hz n)]
  refine (norm_sub_le _ _).trans ?_
  linarith

theorem norm_iteratedFDeriv_succ_le_of_gaugeTransformComponent (hU : IsOpen U) (hg : IsSmoothUnitaryGauge U g) (hz : z ∈ U) {a b : ℂ → GaugeAlgebra}
    (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U) (n : ℕ) {α K : ℝ} (hα : 0 ≤ α)
    (hgb : ∀ i ≤ n, ‖iteratedFDeriv ℝ i g z‖ ≤ α)
    (hab : ∀ i ≤ n, ‖iteratedFDeriv ℝ i a z‖ ≤ K) (hbb : ∀ i ≤ n, ‖iteratedFDeriv ℝ i b z‖ ≤ K)
    (hab' : ∀ i ≤ n, ‖iteratedFDeriv ℝ i (gaugeTransformComponent g a 1) z‖ ≤ K)
    (hbb' : ∀ i ≤ n, ‖iteratedFDeriv ℝ i (gaugeTransformComponent g b Complex.I) z‖ ≤ K) :
    ‖iteratedFDeriv ℝ (n + 1) g z‖ ≤ (‖reSmulRightCLM‖ + ‖imSmulRightCLM‖) * 2 * toGaugeAlgebraNormMulAbs K * 2 ^ n * α := by
  have hc1 : ContDiffAt ℝ n (fun w => reSmulRightCLM (gaugeIntertwiningDefect g a 1 w)) z :=
    contDiffAt_of_contDiffOn_of_isOpen hU (reSmulRightCLM.contDiff.comp_contDiffOn (contDiffOn_gaugeIntertwiningDefect hU hg ha 1)) hz n
  have hc2 : ContDiffAt ℝ n (fun w => imSmulRightCLM (gaugeIntertwiningDefect g b Complex.I w)) z :=
    contDiffAt_of_contDiffOn_of_isOpen hU (imSmulRightCLM.contDiff.comp_contDiffOn (contDiffOn_gaugeIntertwiningDefect hU hg hb Complex.I)) hz n
  rw [← norm_iteratedFDeriv_fderiv, ((fderiv_eventuallyEq_gaugeIntertwiningDefect hU hg hz a b).iteratedFDeriv ℝ n).eq_of_nhds,
    show (fun w => reSmulRightCLM (gaugeIntertwiningDefect g a 1 w) + imSmulRightCLM (gaugeIntertwiningDefect g b Complex.I w)) =
      (fun w => reSmulRightCLM (gaugeIntertwiningDefect g a 1 w)) + fun w => imSmulRightCLM (gaugeIntertwiningDefect g b Complex.I w) from rfl,
    iteratedFDeriv_add_apply hc1 hc2]
  have h1 := (norm_iteratedFDeriv_clm_comp_le reSmulRightCLM (contDiffAt_of_contDiffOn_of_isOpen hU (contDiffOn_gaugeIntertwiningDefect hU hg ha 1) hz n)).trans
    (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_gaugeIntertwiningDefect_le hU hg hz ha 1 n hα hgb hab hab') (norm_nonneg reSmulRightCLM))
  have h2 := (norm_iteratedFDeriv_clm_comp_le imSmulRightCLM (contDiffAt_of_contDiffOn_of_isOpen hU (contDiffOn_gaugeIntertwiningDefect hU hg hb Complex.I) hz n)).trans
    (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_gaugeIntertwiningDefect_le hU hg hz hb Complex.I n hα hgb hbb hbb') (norm_nonneg imSmulRightCLM))
  refine (norm_add_le _ _).trans ?_
  nlinarith

end GaugeIteratedDerivBounds
open GaugeIteratedDerivBounds

theorem transitionFunctionBounds_holds : TransitionFunctionBounds := by
  intro j K
  set Q := (‖reSmulRightCLM‖ + ‖imSmulRightCLM‖) * 2 * toGaugeAlgebraNormMulAbs K with hQdef
  have hQ : 0 ≤ Q := mul_nonneg (mul_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_two)
    (mul_nonneg (norm_nonneg _) (abs_nonneg K))
  refine ⟨dyadicProductConstant Q (j + 1), ?_⟩
  intro U g a b z hU hz hg ha hb hKa hKb hKa' hKb'
  have key : ∀ n ≤ j + 1, ∀ i ≤ n, ‖iteratedFDeriv ℝ i g z‖ ≤ dyadicProductConstant Q n := by
    intro n
    induction n with
    | zero =>
      intro _ i hi
      rw [Nat.le_zero.1 hi, norm_iteratedFDeriv_zero]
      simpa [dyadicProductConstant] using norm_le_one_of_mem_unitary (hg.mem_unitary z hz)
    | succ n ih =>
      intro hn i hi
      have ih' := ih (by omega)
      rcases Nat.lt_or_ge i (n + 1) with h | h
      · exact (ih' i (by omega)).trans (dyadicProductConstant_le_succ hQ n)
      · have hi' : i = n + 1 := by omega
        subst hi'
        have hs := norm_iteratedFDeriv_succ_le_of_gaugeTransformComponent hU hg hz ha hb n (dyadicProductConstant_nonneg hQ n) ih'
          (fun i hi => hKa i (by omega) z rfl) (fun i hi => hKb i (by omega) z rfl)
          (fun i hi => hKa' i (by omega) z rfl) (fun i hi => hKb' i (by omega) z rfl)
        have := dyadicProductConstant_nonneg hQ n
        simp only [dyadicProductConstant]
        rw [← hQdef] at hs
        linarith
  intro i hi x hx
  rw [Set.mem_singleton_iff.1 hx]
  exact key (j + 1) le_rfl i hi

instance instFactTransitionFunctionBounds : Fact TransitionFunctionBounds := ⟨transitionFunctionBounds_holds⟩

end MonopoleEquations
