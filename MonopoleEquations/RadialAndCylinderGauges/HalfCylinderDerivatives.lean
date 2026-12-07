import MonopoleEquations.RadialAndCylinderGauges.RemovableSingularities
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace HalfCylinderDbarDecay
open PlanarFieldEquations

lemma top_add_one_le_top : (∞ : WithTop ℕ∞) + 1 ≤ ∞ := by simp

section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

lemma contDiffAt_of_contDiffOn_isOpen {F : ℂ → A} {U : Set ℂ} (hF : ContDiffOn ℝ ∞ F U) (hU : IsOpen U) {z : ℂ} (hz : z ∈ U) :
    ContDiffAt ℝ ∞ F z := hF.contDiffAt (hU.mem_nhds hz)

lemma contDiffOn_fderiv_apply {F : ℂ → A} {U : Set ℂ} (hF : ContDiffOn ℝ ∞ F U) (hU : IsOpen U) (v : ℂ) :
    ContDiffOn ℝ ∞ (fun z => fderiv ℝ F z v) U :=
  (hF.fderiv_of_isOpen hU top_add_one_le_top).clm_apply contDiffOn_const

lemma contDiffOn_derivAlongReal {F : ℂ → A} {U : Set ℂ} (hF : ContDiffOn ℝ ∞ F U) (hU : IsOpen U) :
    ContDiffOn ℝ ∞ (derivAlongReal F) U := contDiffOn_fderiv_apply hF hU 1

lemma contDiffOn_derivAlongImag {F : ℂ → A} {U : Set ℂ} (hF : ContDiffOn ℝ ∞ F U) (hU : IsOpen U) :
    ContDiffOn ℝ ∞ (derivAlongImag F) U := contDiffOn_fderiv_apply hF hU Complex.I

lemma fderiv_fderiv_apply_comm {F : ℂ → A} {U : Set ℂ} (hF : ContDiffOn ℝ ∞ F U) (hU : IsOpen U) {z : ℂ} (hz : z ∈ U)
    (v w : ℂ) : fderiv ℝ (fun y => fderiv ℝ F y v) z w = fderiv ℝ (fun y => fderiv ℝ F y w) z v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ F) z :=
    ((hF.fderiv_of_isOpen hU top_add_one_le_top).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  rw [fderiv_clm_apply hd (differentiableAt_const v), fderiv_clm_apply hd (differentiableAt_const w)]
  simp
  exact ((contDiffAt_of_contDiffOn_isOpen hF hU hz).isSymmSndFDerivAt (by simp; norm_cast)) w v

lemma fderiv_apply_add_of_periodic {F : ℂ → A} {U : Set ℂ} (hU : IsOpen U) (c : ℂ) (hper : ∀ w ∈ U, F (w + c) = F w)
    {w : ℂ} (hw : w ∈ U) (v : ℂ) : fderiv ℝ F (w + c) v = fderiv ℝ F w v := by
  have h : (fun y => F (y + c)) =ᶠ[𝓝 w] F := Filter.eventually_of_mem (hU.mem_nhds hw) hper
  rw [← fderiv_comp_add_right, h.fderiv_eq]

lemma iteratedFDerivNorm_succ_le {F : ℂ → A} {U : Set ℂ} (hF : ContDiffOn ℝ ∞ F U) (hU : IsOpen U) (j : ℕ) {z : ℂ}
    (hz : z ∈ U) : iteratedFDerivNorm (j + 1) F z ≤ iteratedFDerivNorm j (derivAlongReal F) z + iteratedFDerivNorm j (derivAlongImag F) z := by
  have hfd : ContDiffAt ℝ ∞ (fderiv ℝ F) z :=
    (hF.fderiv_of_isOpen hU top_add_one_le_top).contDiffAt (hU.mem_nhds hz)
  have key : ∀ v : ℂ, iteratedFDeriv ℝ j (fun y => fderiv ℝ F y v) z =
      (ContinuousLinearMap.apply ℝ A v).compContinuousMultilinearMap
        (iteratedFDeriv ℝ j (fderiv ℝ F) z) := fun v =>
    (ContinuousLinearMap.apply ℝ A v).iteratedFDeriv_comp_left hfd (by exact_mod_cast le_top)
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro m
  rw [iteratedFDeriv_succ_apply_right]
  have hv : m (Fin.last j) = (m (Fin.last j)).re • (1 : ℂ) + (m (Fin.last j)).im • Complex.I := by
    apply Complex.ext <;> simp
  have h1 : iteratedFDeriv ℝ j (fun y => fderiv ℝ F y) z (Fin.init m) 1 =
      iteratedFDeriv ℝ j (derivAlongReal F) z (Fin.init m) := by
    show _ = iteratedFDeriv ℝ j (fun y => fderiv ℝ F y 1) z (Fin.init m)
    rw [key]; rfl
  have h2 : iteratedFDeriv ℝ j (fun y => fderiv ℝ F y) z (Fin.init m) Complex.I =
      iteratedFDeriv ℝ j (derivAlongImag F) z (Fin.init m) := by
    show _ = iteratedFDeriv ℝ j (fun y => fderiv ℝ F y Complex.I) z (Fin.init m)
    rw [key]; rfl
  rw [hv, map_add, map_smul, map_smul, h1, h2]
  have e1 := (iteratedFDeriv ℝ j (derivAlongReal F) z).le_opNorm (Fin.init m)
  have e2 := (iteratedFDeriv ℝ j (derivAlongImag F) z).le_opNorm (Fin.init m)
  have r1 : |(m (Fin.last j)).re| ≤ ‖m (Fin.last j)‖ := Complex.abs_re_le_norm _
  have r2 : |(m (Fin.last j)).im| ≤ ‖m (Fin.last j)‖ := Complex.abs_im_le_norm _
  have hp : ∏ i, ‖m i‖ = (∏ i : Fin j, ‖Fin.init m i‖) * ‖m (Fin.last j)‖ := by
    rw [Fin.prod_univ_castSucc]; rfl
  rw [hp]
  calc ‖(m (Fin.last j)).re • iteratedFDeriv ℝ j (derivAlongReal F) z (Fin.init m) +
        (m (Fin.last j)).im • iteratedFDeriv ℝ j (derivAlongImag F) z (Fin.init m)‖
      ≤ |(m (Fin.last j)).re| * ‖iteratedFDeriv ℝ j (derivAlongReal F) z (Fin.init m)‖ +
        |(m (Fin.last j)).im| * ‖iteratedFDeriv ℝ j (derivAlongImag F) z (Fin.init m)‖ := by
        refine (norm_add_le _ _).trans (le_of_eq ?_)
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ ‖m (Fin.last j)‖ * (iteratedFDerivNorm j (derivAlongReal F) z * ∏ i : Fin j, ‖Fin.init m i‖) +
        ‖m (Fin.last j)‖ * (iteratedFDerivNorm j (derivAlongImag F) z * ∏ i : Fin j, ‖Fin.init m i‖) := by
        gcongr
    _ = (iteratedFDerivNorm j (derivAlongReal F) z + iteratedFDerivNorm j (derivAlongImag F) z) * ((∏ i : Fin j, ‖Fin.init m i‖) * ‖m (Fin.last j)‖) := by
        ring

lemma integral_derivAlongImag_eq_zero [CompleteSpace A] {F : ℂ → A} {s₁ : ℝ} (hF : ContDiffOn ℝ ∞ F {w : ℂ | w.re < s₁})
    (hper : ∀ w : ℂ, w.re < s₁ → F (w + 2 * Real.pi * Complex.I) = F w) {s : ℝ} (hs : s < s₁) :
    ∫ φ in (0 : ℝ)..2 * Real.pi, derivAlongImag F (s + φ * Complex.I) = 0 := by
  have hU : IsOpen {w : ℂ | w.re < s₁} := isOpen_lt Complex.continuous_re continuous_const
  have hmem : ∀ φ : ℝ, ((s : ℂ) + φ * Complex.I) ∈ {w : ℂ | w.re < s₁} := fun φ => by simp [hs]
  have hl : ∀ φ : ℝ, HasDerivAt (fun φ : ℝ => (s : ℂ) + φ * Complex.I) Complex.I φ := fun φ => by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := φ)).mul_const Complex.I).const_add (s : ℂ)
  have hd : ∀ φ : ℝ, HasDerivAt (fun φ : ℝ => F (s + φ * Complex.I)) (derivAlongImag F (s + φ * Complex.I)) φ :=
    fun φ => ((contDiffAt_of_contDiffOn_isOpen hF hU (hmem φ)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt φ (hl φ)
  have hc : Continuous fun φ : ℝ => derivAlongImag F (s + φ * Complex.I) :=
    (contDiffOn_derivAlongImag hF hU).continuousOn.comp_continuous (by fun_prop) hmem
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun φ _ => hd φ) (hc.intervalIntegrable _ _)]
  have := hper ((s : ℂ) + (0 : ℝ) * Complex.I) (by simp [hs])
  simp only [Complex.ofReal_zero, zero_mul, add_zero] at this ⊢
  rw [sub_eq_zero, ← this]; congr 1; push_cast; ring

end
end HalfCylinderDbarDecay
end MonopoleEquations
