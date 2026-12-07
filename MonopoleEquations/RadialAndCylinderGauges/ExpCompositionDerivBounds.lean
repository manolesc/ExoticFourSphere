import MonopoleEquations.RadialAndCylinderGauges.CylinderChartDecay
open scoped ContDiff Topology Nat
open Set Metric
noncomputable section
namespace MonopoleEquations
namespace ExpCompositionDerivBounds
open PlanarFieldEquations

def mulCLM (c : ℂ) : ℂ →L[ℝ] ℂ := c • ContinuousLinearMap.id ℝ ℂ

lemma mulCLM_apply (c y : ℂ) : mulCLM c y = c * y := by simp [mulCLM]

lemma norm_mulCLM_le (c : ℂ) : ‖mulCLM c‖ ≤ ‖c‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg c) (fun y => by rw [mulCLM_apply, norm_mul])

lemma isOpen_puncturedPlane : IsOpen puncturedPlane := isOpen_compl_singleton

lemma mem_puncturedPlane {z : ℂ} : z ∈ puncturedPlane ↔ z ≠ 0 := by simp [puncturedPlane]

lemma preimage_mulCLM_puncturedPlane (c : ℂ) (hc : c ≠ 0) : mulCLM c ⁻¹' puncturedPlane = puncturedPlane := by
  ext y; simp [puncturedPlane, mulCLM_apply, hc]

lemma natCast_le_top (n : ℕ) : ((n : ℕ) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top

lemma norm_iteratedFDeriv_comp_mul_le {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (f : ℂ → A)
    (hf : ContDiffOn ℝ ∞ f puncturedPlane) (c : ℂ) (hc : c ≠ 0) (y : ℂ) (hy : y ≠ 0) (i : ℕ) :
    ‖iteratedFDeriv ℝ i (fun x => f (c * x)) y‖ ≤ ‖c‖ ^ i * ‖iteratedFDeriv ℝ i f (c * y)‖ := by
  have hcy : c * y ∈ puncturedPlane := mem_puncturedPlane.2 (mul_ne_zero hc hy)
  have hy' : y ∈ puncturedPlane := mem_puncturedPlane.2 hy
  have h1 := (mulCLM c).iteratedFDerivWithin_comp_right hf isOpen_puncturedPlane.uniqueDiffOn
    (by rw [preimage_mulCLM_puncturedPlane c hc]; exact isOpen_puncturedPlane.uniqueDiffOn) (x := y)
    (by rw [mulCLM_apply]; exact hcy) (i := i) (natCast_le_top i)
  rw [preimage_mulCLM_puncturedPlane c hc] at h1
  have e1 : (f ∘ mulCLM c) = fun x => f (c * x) := by funext x; simp [mulCLM_apply]
  have e2 : iteratedFDerivWithin ℝ i (f ∘ mulCLM c) puncturedPlane y = iteratedFDeriv ℝ i (fun x => f (c * x)) y := by
    rw [e1]; exact iteratedFDerivWithin_of_isOpen i isOpen_puncturedPlane hy'
  have e3 : iteratedFDerivWithin ℝ i f puncturedPlane (mulCLM c y) = iteratedFDeriv ℝ i f (c * y) := by
    rw [mulCLM_apply]; exact iteratedFDerivWithin_of_isOpen i isOpen_puncturedPlane hcy
  rw [e2, e3] at h1
  rw [h1]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [mul_comm]
  gcongr
  calc ∏ _j : Fin i, ‖mulCLM c‖ ≤ ∏ _j : Fin i, ‖c‖ :=
        Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun _ _ => norm_mulCLM_le c)
    _ = ‖c‖ ^ i := by simp

def powerBoundConst (a : ℕ → ℝ) (n : ℕ) : ℝ := 1 + ∑ k ∈ Finset.range (n + 1), |a k|

lemma one_le_powerBoundConst (a : ℕ → ℝ) (n : ℕ) : 1 ≤ powerBoundConst a n := by
  unfold powerBoundConst; have := Finset.sum_nonneg (fun k (_ : k ∈ Finset.range (n + 1)) => abs_nonneg (a k)); linarith

lemma le_powerBoundConst_pow (a : ℕ → ℝ) (n i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ n) : a i ≤ powerBoundConst a n ^ i := by
  refine le_trans ?_ (le_self_pow₀ (one_le_powerBoundConst a n) (by omega))
  have : |a i| ≤ ∑ k ∈ Finset.range (n + 1), |a k| :=
    Finset.single_le_sum (f := fun k => |a k|) (fun k _ => abs_nonneg (a k)) (Finset.mem_range.2 (by omega))
  unfold powerBoundConst; linarith [le_abs_self (a i)]

def expDerivPowerBound (n : ℕ) : ℝ := powerBoundConst (fun i => ‖iteratedFDeriv ℝ i Complex.exp 0‖) n
def logDerivPowerBound (n : ℕ) : ℝ := powerBoundConst (fun i => ‖iteratedFDeriv ℝ i Complex.log 1‖) n

lemma contDiff_complexExp : ContDiff ℝ ∞ Complex.exp := Complex.contDiff_exp

lemma contDiffOn_complexLog_slitPlane : ContDiffOn ℝ ∞ Complex.log Complex.slitPlane := fun _ hx =>
  ((Complex.contDiffAt_log hx).restrict_scalars ℝ).contDiffWithinAt

lemma norm_iteratedFDeriv_comp_exp_le {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (f : ℂ → A)
    (hf : ContDiffOn ℝ ∞ f puncturedPlane) (j : ℕ) (B : ℝ) (w : ℂ)
    (hB : ∀ i ≤ j, ‖Complex.exp w‖ ^ i * ‖iteratedFDeriv ℝ i f (Complex.exp w)‖ ≤ B) :
    ‖iteratedFDeriv ℝ j (fun x => f (Complex.exp x)) w‖ ≤ j ! * B * expDerivPowerBound j ^ j := by
  set c := Complex.exp w with hc
  have hc0 : c ≠ 0 := Complex.exp_ne_zero w
  have e1 : iteratedFDeriv ℝ j (fun x => f (Complex.exp x)) w =
      iteratedFDeriv ℝ j ((fun y => f (c * y)) ∘ Complex.exp) 0 := by
    have := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := fun x => f (Complex.exp x)) j w 0
    rw [zero_add] at this
    rw [← this]
    congr 1; funext z; simp [hc, Complex.exp_add, mul_comm]
  rw [e1, ← iteratedFDerivWithin_univ]
  have hg : ContDiffOn ℝ ∞ (fun y => f (c * y)) puncturedPlane := by
    have := hf.comp_continuousLinearMap (mulCLM c)
    rw [preimage_mulCLM_puncturedPlane c hc0] at this
    convert this using 1; funext y; simp [mulCLM_apply]
  refine norm_iteratedFDerivWithin_comp_le hg contDiff_complexExp.contDiffOn (natCast_le_top j) isOpen_puncturedPlane.uniqueDiffOn
    uniqueDiffOn_univ (fun x _ => mem_puncturedPlane.2 (Complex.exp_ne_zero x)) (mem_univ 0) ?_ ?_
  · intro i hi
    rw [Complex.exp_zero, iteratedFDerivWithin_of_isOpen i isOpen_puncturedPlane (mem_puncturedPlane.2 one_ne_zero)]
    refine (norm_iteratedFDeriv_comp_mul_le f hf c hc0 1 one_ne_zero i).trans ?_
    rw [mul_one]; exact hB i hi
  · intro i h1 h2
    rw [iteratedFDerivWithin_univ]
    exact le_powerBoundConst_pow (fun i => ‖iteratedFDeriv ℝ i Complex.exp 0‖) j i h1 h2

lemma norm_pow_mul_norm_iteratedFDeriv_le_of_comp_exp {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (f : ℂ → A)
    (hf : ContDiffOn ℝ ∞ f puncturedPlane) (j : ℕ) (B : ℝ) (z : ℂ) (hz : z ≠ 0)
    (hB : ∀ i ≤ j, ‖iteratedFDeriv ℝ i (fun x => f (Complex.exp x)) (Complex.log z)‖ ≤ B) :
    ‖z‖ ^ j * ‖iteratedFDeriv ℝ j f z‖ ≤ j ! * B * logDerivPowerBound j ^ j := by
  set fr : ℂ → A := fun y => f (z * y) with hfr
  have hfr' : ContDiffOn ℝ ∞ fr puncturedPlane := by
    have := hf.comp_continuousLinearMap (mulCLM z)
    rw [preimage_mulCLM_puncturedPlane z hz] at this
    convert this using 1; funext y; simp [hfr, mulCLM_apply]
  have hzi : z⁻¹ ≠ 0 := inv_ne_zero hz
  have s1 := norm_iteratedFDeriv_comp_mul_le fr hfr' z⁻¹ hzi z hz j
  have e1 : (fun x => fr (z⁻¹ * x)) = f := by funext x; simp [hfr, ← mul_assoc, mul_inv_cancel₀ hz]
  rw [e1, inv_mul_cancel₀ hz, norm_inv, inv_pow] at s1
  have hzpos : 0 < ‖z‖ ^ j := pow_pos (norm_pos_iff.2 hz) j
  have s2 : ‖z‖ ^ j * ‖iteratedFDeriv ℝ j f z‖ ≤ ‖iteratedFDeriv ℝ j fr 1‖ := by
    calc ‖z‖ ^ j * ‖iteratedFDeriv ℝ j f z‖ ≤ ‖z‖ ^ j * ((‖z‖ ^ j)⁻¹ * ‖iteratedFDeriv ℝ j fr 1‖) := by gcongr
      _ = _ := by field_simp
  refine s2.trans ?_
  set h : ℂ → A := fun x => f (Complex.exp (x + Complex.log z)) with hh
  have hsl : (1 : ℂ) ∈ Complex.slitPlane := Complex.one_mem_slitPlane
  have eq1 : EqOn fr (h ∘ Complex.log) Complex.slitPlane := by
    intro y hy
    have hy0 : y ≠ 0 := Complex.slitPlane_ne_zero hy
    simp [hfr, hh, Complex.exp_add, Complex.exp_log hy0, Complex.exp_log hz, mul_comm]
  rw [← iteratedFDerivWithin_of_isOpen j Complex.isOpen_slitPlane hsl,
    iteratedFDerivWithin_congr eq1 hsl j]
  have hhs : ContDiff ℝ ∞ h := by
    have h1 : ContDiff ℝ ∞ (fun x => f (Complex.exp x)) :=
      contDiffOn_univ.1 (hf.comp contDiff_complexExp.contDiffOn (fun x _ => mem_puncturedPlane.2 (Complex.exp_ne_zero x)))
    exact h1.comp (contDiff_id.add contDiff_const)
  refine norm_iteratedFDerivWithin_comp_le hhs.contDiffOn contDiffOn_complexLog_slitPlane (natCast_le_top j) uniqueDiffOn_univ
    Complex.isOpen_slitPlane.uniqueDiffOn (mapsTo_univ _ _) hsl ?_ ?_
  · intro i hi
    rw [iteratedFDerivWithin_univ, Complex.log_one]
    have := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := fun x => f (Complex.exp x)) i (Complex.log z) 0
    rw [zero_add] at this
    rw [hh, this]; exact hB i hi
  · intro i h1 h2
    rw [iteratedFDerivWithin_of_isOpen i Complex.isOpen_slitPlane hsl]
    exact le_powerBoundConst_pow (fun i => ‖iteratedFDeriv ℝ i Complex.log 1‖) j i h1 h2

def compositionDerivConst (j : ℕ) : ℝ := j ! * (expDerivPowerBound j ^ j + logDerivPowerBound j ^ j)

theorem scaledDerivBound_iff_expBounded_comp_exp : ∀ a : ℝ, ∃ K : ℕ → ℝ, ∀ (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A]
    (f : ℂ → A) (C : ℕ → ℝ), ContDiffOn ℝ ∞ f puncturedPlane → Monotone C →
    ((∀ j, ScaledDerivBoundNearOrigin a j (C j) f) → ExpBoundedOnLeftHalfPlane a 0 (fun j => K j * C j) fun w => f (Complex.exp w)) ∧
    (ExpBoundedOnLeftHalfPlane a 0 C (fun w => f (Complex.exp w)) → ∀ j, ScaledDerivBoundNearOrigin a j (K j * C j) f) := by
  intro a
  refine ⟨compositionDerivConst, fun A _ _ f C hf hC => ⟨fun hT => ?_, fun hY => ?_⟩⟩
  · intro j w hw
    have hr : ‖Complex.exp w‖ = Real.exp w.re := Complex.norm_exp w
    have hB : ∀ i ≤ j, ‖Complex.exp w‖ ^ i * ‖iteratedFDeriv ℝ i f (Complex.exp w)‖ ≤
        C j * Real.exp (a * w.re) := by
      intro i hi
      refine (hT i (Complex.exp w) (Complex.exp_ne_zero w)
        (by rw [hr]; exact Real.exp_le_one_iff.2 hw)).trans ?_
      rw [hr, ← Real.exp_mul, mul_comm w.re a]
      exact mul_le_mul_of_nonneg_right (hC hi) (Real.exp_pos _).le
    have h0 : 0 ≤ C j * Real.exp (a * w.re) := le_trans (by positivity) (hB j le_rfl)
    have := norm_iteratedFDeriv_comp_exp_le f hf j _ w hB
    show ‖_‖ ≤ compositionDerivConst j * C j * Real.exp (a * w.re)
    refine this.trans ?_
    have hl : 0 ≤ logDerivPowerBound j ^ j := pow_nonneg (le_trans zero_le_one (one_le_powerBoundConst _ _)) j
    calc (j ! : ℝ) * (C j * Real.exp (a * w.re)) * expDerivPowerBound j ^ j
        ≤ (j ! : ℝ) * (C j * Real.exp (a * w.re)) * (expDerivPowerBound j ^ j + logDerivPowerBound j ^ j) := by gcongr; linarith
      _ = _ := by unfold compositionDerivConst; ring
  · intro j z hz hz1
    have hzp : 0 < ‖z‖ := norm_pos_iff.2 hz
    have hre : (Complex.log z).re ≤ 0 := by rw [Complex.log_re]; exact Real.log_nonpos hzp.le hz1
    have hB : ∀ i ≤ j, ‖iteratedFDeriv ℝ i (fun x => f (Complex.exp x)) (Complex.log z)‖ ≤
        C j * ‖z‖ ^ a := by
      intro i hi
      refine (hY i (Complex.log z) hre).trans ?_
      rw [Complex.log_re, Real.rpow_def_of_pos hzp, mul_comm a]
      exact mul_le_mul_of_nonneg_right (hC hi) (Real.exp_pos _).le
    have h0 : 0 ≤ C j * ‖z‖ ^ a := le_trans (norm_nonneg _) (hB 0 (Nat.zero_le _))
    have := norm_pow_mul_norm_iteratedFDeriv_le_of_comp_exp f hf j _ z hz hB
    refine this.trans ?_
    have hl : 0 ≤ expDerivPowerBound j ^ j := pow_nonneg (le_trans zero_le_one (one_le_powerBoundConst _ _)) j
    calc (j ! : ℝ) * (C j * ‖z‖ ^ a) * logDerivPowerBound j ^ j
        ≤ (j ! : ℝ) * (C j * ‖z‖ ^ a) * (expDerivPowerBound j ^ j + logDerivPowerBound j ^ j) := by gcongr; linarith
      _ = _ := by unfold compositionDerivConst; ring

end ExpCompositionDerivBounds
end MonopoleEquations
