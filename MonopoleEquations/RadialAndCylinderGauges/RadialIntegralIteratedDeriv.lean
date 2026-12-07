import MonopoleEquations.RadialAndCylinderGauges.DbarEstimatesAndGauges
import ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory.ParametricIntervalIntegral
open scoped ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace RadialIntegralDerivBounds
open PlanarFieldEquations

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def radialIntegrandIteratedFDeriv (z₀ : ℂ) (G : ℂ → E) (j : ℕ) (p : ℂ × ℝ) : ContinuousMultilinearMap ℝ (fun _ : Fin j => ℂ) E :=
  (p.2 ^ (j + 1)) • iteratedFDeriv ℝ j G (z₀ + p.2 • (p.1 - z₀))

lemma contDiff_iteratedFDeriv_of_contDiff {G : ℂ → E} (hG : ContDiff ℝ ∞ G) (j : ℕ) : ContDiff ℝ ∞ (iteratedFDeriv ℝ j G) :=
  hG.iteratedFDeriv_right (by exact_mod_cast le_of_eq (top_add (j : ℕ∞)))

lemma contDiff_radialIntegrandIteratedFDeriv {G : ℂ → E} (hG : ContDiff ℝ ∞ G) (z₀ : ℂ) (j : ℕ) : ContDiff ℝ ∞ (radialIntegrandIteratedFDeriv z₀ G j) := by
  unfold radialIntegrandIteratedFDeriv
  exact (contDiff_snd.pow _).smul ((contDiff_iteratedFDeriv_of_contDiff hG j).comp
    (contDiff_const.add (contDiff_snd.smul (contDiff_fst.sub contDiff_const))))

lemma hasFDerivAt_radialIntegrandIteratedFDeriv {G : ℂ → E} (hG : ContDiff ℝ ∞ G) (z₀ : ℂ) (j : ℕ) (z : ℂ) (s : ℝ) :
    HasFDerivAt (fun x => radialIntegrandIteratedFDeriv z₀ G j (x, s))
      ((s ^ (j + 1)) • (fderiv ℝ (iteratedFDeriv ℝ j G) (z₀ + s • (z - z₀))).comp
        (s • ContinuousLinearMap.id ℝ ℂ)) z := by
  have hd : Differentiable ℝ (iteratedFDeriv ℝ j G) := (contDiff_iteratedFDeriv_of_contDiff hG j).differentiable (by simp)
  have ha : HasFDerivAt (fun x : ℂ => z₀ + s • (x - z₀)) (s • ContinuousLinearMap.id ℝ ℂ) z := by
    have := (((hasFDerivAt_id (𝕜 := ℝ) z).sub_const z₀).const_smul s).const_add z₀
    simpa using this
  exact ((hd _).hasFDerivAt.comp z ha).const_smul (s ^ (j + 1))

lemma curryLeftEquiv_symm_smul_fderiv_iteratedFDeriv (G : ℂ → E) (j : ℕ) (s : ℝ) (w : ℂ) :
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => ℂ) E).symm
      ((s ^ (j + 1)) • (fderiv ℝ (iteratedFDeriv ℝ j G) w).comp (s • ContinuousLinearMap.id ℝ ℂ))
      = s ^ (j + 1 + 1) • iteratedFDeriv ℝ (j + 1) G w := by
  ext m
  simp [iteratedFDeriv_succ_apply_left, smul_smul, pow_succ]

lemma continuous_radialIntegrandIteratedFDeriv_param {G : ℂ → E} (hG : ContDiff ℝ ∞ G) (z₀ z : ℂ) (j : ℕ) :
    Continuous fun s : ℝ => radialIntegrandIteratedFDeriv z₀ G j (z, s) :=
  (contDiff_radialIntegrandIteratedFDeriv hG z₀ j).continuous.comp (Continuous.prodMk_right z)

theorem iteratedFDeriv_radialIntegral {G : ℂ → E} (hG : ContDiff ℝ ∞ G) (z₀ : ℂ) (j : ℕ) :
    iteratedFDeriv ℝ j (radialIntegral z₀ G) = fun z => ∫ s in (0 : ℝ)..1, radialIntegrandIteratedFDeriv z₀ G j (z, s) := by
  induction j with
  | zero =>
    ext z m
    rw [iteratedFDeriv_zero_apply]
    have := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => ℂ) E m).intervalIntegral_comp_comm
      ((continuous_radialIntegrandIteratedFDeriv_param hG z₀ z 0).intervalIntegrable (μ := volume) 0 1)
    simp only [ContinuousMultilinearMap.apply_apply] at this
    rw [← this]
    simp [radialIntegrandIteratedFDeriv, radialIntegral]
  | succ j ih =>
    ext1 z
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, ih]
    have hΦ : ContDiff ℝ 1 (radialIntegrandIteratedFDeriv z₀ G j) := (contDiff_radialIntegrandIteratedFDeriv hG z₀ j).of_le (by simp)
    rw [(ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory.hasFDerivAt_intervalIntegral_of_contDiff_one hΦ 0 1 z).fderiv]
    set e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => ℂ) E
    have key : ∀ s : ℝ, e.symm ((fderiv ℝ (radialIntegrandIteratedFDeriv z₀ G j) (z, s)).comp (ContinuousLinearMap.inl ℝ ℂ ℝ))
        = radialIntegrandIteratedFDeriv z₀ G (j + 1) (z, s) := by
      intro s
      have h1 : HasFDerivAt (fun x => radialIntegrandIteratedFDeriv z₀ G j (x, s))
          ((fderiv ℝ (radialIntegrandIteratedFDeriv z₀ G j) (z, s)).comp (ContinuousLinearMap.inl ℝ ℂ ℝ)) z :=
        HasFDerivAt.comp (f := fun e : ℂ => (e, s)) z ((hΦ.differentiable one_ne_zero) (z, s)).hasFDerivAt
          (hasFDerivAt_prodMk_left (𝕜 := ℝ) z s)
      rw [h1.unique (hasFDerivAt_radialIntegrandIteratedFDeriv hG z₀ j z s), curryLeftEquiv_symm_smul_fderiv_iteratedFDeriv]
      rfl
    have := e.symm.toLinearIsometry.intervalIntegral_comp_comm
      (fun s : ℝ => (fderiv ℝ (radialIntegrandIteratedFDeriv z₀ G j) (z, s)).comp (ContinuousLinearMap.inl ℝ ℂ ℝ)) (a := 0) (b := 1) (μ := volume)
    simp only [LinearIsometryEquiv.coe_toLinearIsometry] at this
    rw [← this]
    simp only [key]

lemma contDiff_radialIntegral {G : ℂ → E} (hG : ContDiff ℝ ∞ G) (z₀ : ℂ) : ContDiff ℝ ∞ (radialIntegral z₀ G) := by
  have h : ContDiff ℝ ∞ (fun p : ℂ × ℝ => p.2 • G (z₀ + p.2 • (p.1 - z₀))) :=
    contDiff_snd.smul (hG.comp (contDiff_const.add (contDiff_snd.smul (contDiff_fst.sub contDiff_const))))
  exact ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory.contDiff_intervalIntegral h 0 1

theorem iteratedFDerivNorm_radialIntegral_le {G : ℂ → E} (hG : ContDiff ℝ ∞ G) (z₀ z : ℂ) (j : ℕ) :
    iteratedFDerivNorm j (radialIntegral z₀ G) z ≤ ∫ s in (0 : ℝ)..1, s * iteratedFDerivNorm j G (z₀ + s • (z - z₀)) := by
  show ‖iteratedFDeriv ℝ j (radialIntegral z₀ G) z‖ ≤ _
  rw [iteratedFDeriv_radialIntegral hG z₀ j]
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
  have hc : Continuous fun s : ℝ => iteratedFDerivNorm j G (z₀ + s • (z - z₀)) :=
    ((contDiff_iteratedFDeriv_of_contDiff hG j).continuous.norm).comp (continuous_const.add (continuous_id.smul continuous_const))
  apply intervalIntegral.integral_mono_on zero_le_one
    ((continuous_radialIntegrandIteratedFDeriv_param hG z₀ z j).norm.intervalIntegrable 0 1)
    ((continuous_id.mul hc).intervalIntegrable 0 1)
  intro s hs
  simp only [radialIntegrandIteratedFDeriv, norm_smul, Real.norm_eq_abs, abs_pow, abs_of_nonneg hs.1]
  exact mul_le_mul_of_nonneg_right (pow_le_of_le_one hs.1 hs.2 (Nat.succ_ne_zero j)) (norm_nonneg _)

end RadialIntegralDerivBounds
end MonopoleEquations
