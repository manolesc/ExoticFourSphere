import MonopoleEquations.ThinTubeGluing.TipCutoffConfiguration
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions BranchedCoverPerturbedEquations
namespace CutoffModelSolution

section
variable {E W W' W'' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup W'] [NormedSpace ℝ W'] [NormedAddCommGroup W''] [NormedSpace ℝ W'']

theorem norm_iteratedFDeriv_bilinear_le_of_bounds (L : W →L[ℝ] W' →L[ℝ] W'') {f : E → W} {g : E → W'} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (z : E) (n : ℕ) {A B : ℝ} (hA : ∀ i ≤ n, ‖iteratedFDeriv ℝ i f z‖ ≤ A)
    (hB : ∀ i ≤ n, ‖iteratedFDeriv ℝ i g z‖ ≤ B) :
    ∀ i ≤ n, ‖iteratedFDeriv ℝ i (fun x => L (f x) (g x)) z‖ ≤ ‖L‖ * (2 ^ n * A * B) := by
  intro i hi
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 (Nat.zero_le _))
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le _))
  refine (L.norm_iteratedFDeriv_le_of_bilinear hf hg z (n := i) (by exact_mod_cast le_top)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (sum_choose_mul_le_two_pow_mul i _ _ A B (fun j hj => ⟨norm_nonneg _, hA j (hj.trans hi)⟩)
    (fun j hj => ⟨norm_nonneg _, hB j (hj.trans hi)⟩)).trans ?_
  have : (2 : ℝ) ^ i ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hi
  have := mul_le_mul_of_nonneg_right this (mul_nonneg hA0 hB0)
  linarith [mul_assoc ((2 : ℝ) ^ i) A B, mul_assoc ((2 : ℝ) ^ n) A B]

theorem norm_iteratedFDeriv_smul_le_of_bounds {f : E → ℝ} {g : E → W} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (z : E) (n : ℕ)
    {A B : ℝ} (hA : ∀ i ≤ n, ‖iteratedFDeriv ℝ i f z‖ ≤ A) (hB : ∀ i ≤ n, ‖iteratedFDeriv ℝ i g z‖ ≤ B) :
    ∀ i ≤ n, ‖iteratedFDeriv ℝ i (fun x => f x • g x) z‖ ≤ 2 ^ n * A * B := by
  intro i hi
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 (Nat.zero_le _))
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le _))
  refine (norm_iteratedFDeriv_smul_le hf hg z (n := i) (by exact_mod_cast le_top)).trans ?_
  refine (sum_choose_mul_le_two_pow_mul i _ _ A B (fun j hj => ⟨norm_nonneg _, hA j (hj.trans hi)⟩)
    (fun j hj => ⟨norm_nonneg _, hB j (hj.trans hi)⟩)).trans ?_
  have : (2 : ℝ) ^ i ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hi
  have := mul_le_mul_of_nonneg_right this (mul_nonneg hA0 hB0)
  linarith [mul_assoc ((2 : ℝ) ^ i) A B, mul_assoc ((2 : ℝ) ^ n) A B]

theorem norm_iteratedFDeriv_clm_comp_le_of_bounds (L : W →L[ℝ] W') {g : E → W} (hg : ContDiff ℝ ∞ g) (z : E) (n : ℕ) {B : ℝ}
    (hB : ∀ i ≤ n, ‖iteratedFDeriv ℝ i g z‖ ≤ B) :
    ∀ i ≤ n, ‖iteratedFDeriv ℝ i (fun x => L (g x)) z‖ ≤ ‖L‖ * B := by
  intro i hi
  have := L.norm_iteratedFDeriv_comp_left (f := g) (x := z) (N := ∞) (n := i) hg.contDiffAt
    (by exact_mod_cast le_top)
  exact this.trans (mul_le_mul_of_nonneg_left (hB i hi) (norm_nonneg _))

theorem norm_iteratedFDeriv_add_le_of_bounds {f g : E → W} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (z : E) (n : ℕ) {A B : ℝ}
    (hA : ∀ i ≤ n, ‖iteratedFDeriv ℝ i f z‖ ≤ A) (hB : ∀ i ≤ n, ‖iteratedFDeriv ℝ i g z‖ ≤ B) :
    ∀ i ≤ n, ‖iteratedFDeriv ℝ i (fun x => f x + g x) z‖ ≤ A + B := by
  intro i hi
  rw [fun_iteratedFDeriv_add_apply ((hf.of_le (by exact_mod_cast le_top)).contDiffAt)
    ((hg.of_le (by exact_mod_cast le_top)).contDiffAt)]
  exact (norm_add_le _ _).trans (add_le_add (hA i hi) (hB i hi))

theorem norm_iteratedFDeriv_sub_le_of_bounds {f g : E → W} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (z : E) (n : ℕ) {A B : ℝ}
    (hA : ∀ i ≤ n, ‖iteratedFDeriv ℝ i f z‖ ≤ A) (hB : ∀ i ≤ n, ‖iteratedFDeriv ℝ i g z‖ ≤ B) :
    ∀ i ≤ n, ‖iteratedFDeriv ℝ i (fun x => f x - g x) z‖ ≤ A + B := by
  intro i hi
  rw [fun_iteratedFDeriv_sub_apply ((hf.of_le (by exact_mod_cast le_top)).contDiffAt)
    ((hg.of_le (by exact_mod_cast le_top)).contDiffAt)]
  exact (norm_sub_le _ _).trans (add_le_add (hA i hi) (hB i hi))

theorem norm_continuousLinearMap_apply_le (v : E) : ‖ContinuousLinearMap.apply ℝ ℝ v‖ ≤ ‖v‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) (fun L => by
    rw [ContinuousLinearMap.apply_apply, mul_comm]; exact L.le_opNorm v)

theorem norm_iteratedFDeriv_fderiv_apply_le_of_bounds {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (v : E) (z : E) (n : ℕ) {A : ℝ} (hv : ‖v‖ ≤ 1)
    (hA : ∀ i ≤ n + 1, ‖iteratedFDeriv ℝ i f z‖ ≤ A) :
    ∀ i ≤ n, ‖iteratedFDeriv ℝ i (fun x => fderiv ℝ f x v) z‖ ≤ A := by
  intro i hi
  have hd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (m := ∞) le_rfl
  have e : (fun x => fderiv ℝ f x v) = fun x => ContinuousLinearMap.apply ℝ ℝ v (fderiv ℝ f x) := rfl
  rw [e]
  have h := norm_iteratedFDeriv_clm_comp_le_of_bounds (ContinuousLinearMap.apply ℝ ℝ v) hd z n (B := A)
    (fun j hj => by rw [norm_iteratedFDeriv_fderiv]; exact hA (j + 1) (by omega)) i hi
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 (Nat.zero_le _))
  refine h.trans ?_
  calc ‖ContinuousLinearMap.apply ℝ ℝ v‖ * A ≤ 1 * A :=
        mul_le_mul_of_nonneg_right ((norm_continuousLinearMap_apply_le v).trans hv) hA0
    _ = A := one_mul A

theorem contDiff_fderiv_apply {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (v : E) : ContDiff ℝ ∞ (fun x => fderiv ℝ f x v) :=
  (hf.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
end

theorem contDiff_cutoffError (ρ : ℝ) {d : ℂ → FieldSpace} (hd : ContDiff ℝ ∞ d) : ContDiff ℝ ∞ (cutoffError ρ d) := by
  have hb := contDiff_radialCutoff ρ
  unfold cutoffError
  exact (((contDiff_fderiv_apply hb 1).smul (realDirectionSymbol.contDiff.comp hd)).add ((contDiff_fderiv_apply hb Complex.I).smul (imagDirectionSymbol.contDiff.comp hd))).add
    (((hb.pow 2).sub hb).smul ((quadraticBilinear.contDiff.comp hd).clm_apply hd))

theorem exists_norm_iteratedFDeriv_cutoffError_le (n : ℕ) : ∃ K, 0 ≤ K ∧ ∀ ρ, 1 ≤ ρ → ∀ d : ℂ → FieldSpace, ContDiff ℝ ∞ d → ∀ z ε, ε ≤ 1 →
    (∀ i ≤ n, ‖iteratedFDeriv ℝ i d z‖ ≤ ε) → ∀ i ≤ n, ‖iteratedFDeriv ℝ i (cutoffError ρ d) z‖ ≤ K * ε := by
  obtain ⟨Mcut, hMcut₀, hMcut⟩ := exists_bound_iteratedFDeriv_radialCutoff (n + 1)
  set Mq := 2 ^ n * Mcut * Mcut + Mcut
  refine ⟨2 ^ n * Mcut * ‖realDirectionSymbol‖ + 2 ^ n * Mcut * ‖imagDirectionSymbol‖ + 2 ^ n * Mq * (‖quadraticBilinear‖ * (2 ^ n)), by positivity, ?_⟩
  intro ρ hρ d hd z ε hε hdz
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hdz 0 (Nat.zero_le _))
  have hb := contDiff_radialCutoff ρ
  have hbj : ∀ i ≤ n, ‖iteratedFDeriv ℝ i (radialCutoff ρ) z‖ ≤ Mcut := fun i hi => hMcut ρ hρ z i (by omega)
  have h1 := norm_iteratedFDeriv_smul_le_of_bounds (contDiff_fderiv_apply hb 1) (realDirectionSymbol.contDiff.comp hd) z n
    (norm_iteratedFDeriv_fderiv_apply_le_of_bounds hb 1 z n (by simp) (fun i hi => hMcut ρ hρ z i hi)) (norm_iteratedFDeriv_clm_comp_le_of_bounds realDirectionSymbol hd z n hdz)
  have h2 := norm_iteratedFDeriv_smul_le_of_bounds (contDiff_fderiv_apply hb Complex.I) (imagDirectionSymbol.contDiff.comp hd) z n
    (norm_iteratedFDeriv_fderiv_apply_le_of_bounds hb Complex.I z n (by simp) (fun i hi => hMcut ρ hρ z i hi)) (norm_iteratedFDeriv_clm_comp_le_of_bounds imagDirectionSymbol hd z n hdz)
  have hsq := norm_iteratedFDeriv_smul_le_of_bounds hb hb z n hbj hbj
  have hq := norm_iteratedFDeriv_sub_le_of_bounds (f := fun x => radialCutoff ρ x • radialCutoff ρ x) (hb.smul hb) hb z n hsq hbj
  have hQ := norm_iteratedFDeriv_bilinear_le_of_bounds quadraticBilinear hd hd z n hdz hdz
  have h3 := norm_iteratedFDeriv_smul_le_of_bounds ((hb.smul hb).sub hb) ((quadraticBilinear.contDiff.comp hd).clm_apply hd) z n hq hQ
  have h12 := norm_iteratedFDeriv_add_le_of_bounds ((contDiff_fderiv_apply hb 1).smul (realDirectionSymbol.contDiff.comp hd)) ((contDiff_fderiv_apply hb Complex.I).smul (imagDirectionSymbol.contDiff.comp hd))
    z n h1 h2
  have h123 := norm_iteratedFDeriv_add_le_of_bounds (((contDiff_fderiv_apply hb 1).smul (realDirectionSymbol.contDiff.comp hd)).add ((contDiff_fderiv_apply hb Complex.I).smul (imagDirectionSymbol.contDiff.comp hd)))
    ((hb.smul hb).sub hb |>.smul ((quadraticBilinear.contDiff.comp hd).clm_apply hd)) z n h12 h3
  intro i hi
  have e : cutoffError ρ d = fun x => ((fun x => fderiv ℝ (radialCutoff ρ) x 1 • realDirectionSymbol (d x)) x + (fun x => fderiv ℝ (radialCutoff ρ) x Complex.I • imagDirectionSymbol (d x)) x) +
      (fun x => (radialCutoff ρ x • radialCutoff ρ x - radialCutoff ρ x) • quadraticBilinear (d x) (d x)) x := by
    funext x; simp [cutoffError, pow_two, smul_eq_mul]
  rw [e]
  refine (h123 i hi).trans ?_
  have hQn : 0 ≤ ‖quadraticBilinear‖ := norm_nonneg _
  have hp : (0 : ℝ) ≤ 2 ^ n := by positivity
  have hεε : ε * ε ≤ ε := by nlinarith
  have hMq0 : 0 ≤ Mcut + Mcut := by linarith
  have t3 : 2 ^ n * (2 ^ n * Mcut * Mcut + Mcut) * (‖quadraticBilinear‖ * (2 ^ n * ε * ε)) ≤ 2 ^ n * Mq * (‖quadraticBilinear‖ * 2 ^ n) * ε := by
    have : 2 ^ n * ε * ε ≤ 2 ^ n * ε := by nlinarith
    have hMq : 0 ≤ Mq := by positivity
    calc 2 ^ n * (2 ^ n * Mcut * Mcut + Mcut) * (‖quadraticBilinear‖ * (2 ^ n * ε * ε)) ≤ 2 ^ n * Mq * (‖quadraticBilinear‖ * (2 ^ n * ε)) := by
          apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this hQn) (by positivity)
      _ = 2 ^ n * Mq * (‖quadraticBilinear‖ * 2 ^ n) * ε := by ring
  nlinarith [t3]

theorem norm_iteratedFDeriv_comp_clm_le {E W W' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W]
    [NormedSpace ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W'] (g : E →L[ℝ] W) (hg : ‖g‖ ≤ 1) {f : W → W'}
    (hf : ContDiff ℝ ∞ f) (x : E) (i : ℕ) :
    ‖iteratedFDeriv ℝ i (f ∘ g) x‖ ≤ ‖iteratedFDeriv ℝ i f (g x)‖ := by
  rw [g.iteratedFDeriv_comp_right hf x (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have : ∏ _j : Fin i, ‖g‖ ≤ 1 := Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => hg)
  calc ‖iteratedFDeriv ℝ i f (g x)‖ * ∏ _j : Fin i, ‖g‖ ≤ ‖iteratedFDeriv ℝ i f (g x)‖ * 1 :=
        mul_le_mul_of_nonneg_left this (norm_nonneg _)
    _ = _ := mul_one _

theorem exists_bound_iteratedFDeriv_of_eq_zero_outside_ball {Fr : MatterSpace → EquationSpace →L[ℝ] EquationSpace} (hF : ContDiff ℝ ∞ Fr) (h10 : ∀ v, 10 ≤ ‖v‖ → Fr v = 0) (n : ℕ) :
    ∃ M, 0 ≤ M ∧ ∀ v, ∀ i ≤ n, ‖iteratedFDeriv ℝ i Fr v‖ ≤ M := by
  obtain ⟨M0, hM0⟩ := (isCompact_closedBall (0 : MatterSpace) 10).exists_bound_of_continuousOn hF.continuous.continuousOn
  obtain ⟨C, hC⟩ := exists_bound_iteratedFDeriv_of_eventuallyConst hF (isCompact_closedBall (0 : MatterSpace) 10) (fun x hx => ⟨0, by
      simp only [mem_closedBall, dist_zero_right, not_le] at hx
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
      exact h10 y (le_of_lt hy)⟩) (max M0 0) (fun x => by
      by_cases hx : x ∈ closedBall (0 : MatterSpace) 10
      · exact (hM0 x hx).trans (le_max_left _ _)
      · simp only [mem_closedBall, dist_zero_right, not_le] at hx
        rw [h10 x (le_of_lt hx), norm_zero]; exact le_max_right _ _) n
  exact ⟨max C 0, le_max_right _ _, fun v i hi => (hC v i hi).trans (le_max_left _ _)⟩

theorem norm_iteratedFDeriv_prod_apply_le_of_bounds {Fr : MatterSpace → EquationSpace →L[ℝ] EquationSpace} (hF : ContDiff ℝ ∞ Fr) {E : ℂ → EquationSpace} (hE : ContDiff ℝ ∞ E) (n : ℕ)
    {M B : ℝ} (hM : ∀ v, ∀ i ≤ n, ‖iteratedFDeriv ℝ i Fr v‖ ≤ M) (p : ℂ × MatterSpace)
    (hB : ∀ i ≤ n, ‖iteratedFDeriv ℝ i E p.1‖ ≤ B) :
    ∀ i ≤ n, ‖iteratedFDeriv ℝ i (fun p : ℂ × MatterSpace => Fr p.2 (E p.1)) p‖ ≤ 2 ^ n * M * B := by
  have hf : ContDiff ℝ ∞ (fun p : ℂ × MatterSpace => Fr p.2) := hF.comp contDiff_snd
  have hg : ContDiff ℝ ∞ (fun p : ℂ × MatterSpace => E p.1) := hE.comp contDiff_fst
  have hA : ∀ i ≤ n, ‖iteratedFDeriv ℝ i (fun p : ℂ × MatterSpace => Fr p.2) p‖ ≤ M := fun i hi =>
    (norm_iteratedFDeriv_comp_clm_le (ContinuousLinearMap.snd ℝ ℂ MatterSpace) (ContinuousLinearMap.norm_snd_le ℝ ℂ MatterSpace) hF p i).trans (hM _ i hi)
  have hB' : ∀ i ≤ n, ‖iteratedFDeriv ℝ i (fun p : ℂ × MatterSpace => E p.1) p‖ ≤ B := fun i hi =>
    (norm_iteratedFDeriv_comp_clm_le (ContinuousLinearMap.fst ℝ ℂ MatterSpace) (ContinuousLinearMap.norm_fst_le ℝ ℂ MatterSpace) hE p i).trans (hB i hi)
  have h := norm_iteratedFDeriv_bilinear_le_of_bounds (ContinuousLinearMap.id ℝ (EquationSpace →L[ℝ] EquationSpace)) hf hg p n hA hB'
  intro i hi
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM p.2 0 (Nat.zero_le _))
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le _))
  refine (h i hi).trans ?_
  calc ‖ContinuousLinearMap.id ℝ (EquationSpace →L[ℝ] EquationSpace)‖ * (2 ^ n * M * B) ≤ 1 * (2 ^ n * M * B) :=
        mul_le_mul_of_nonneg_right ContinuousLinearMap.norm_id_le (by positivity)
    _ = _ := one_mul _

theorem fderiv_radialCutoff_eq_zero {ρ : ℝ} (hρ : 0 ≤ ρ) {z : ℂ} (h : ‖z‖ < ρ + 1 / 4 ∨ ρ + 3 / 4 < ‖z‖) :
    fderiv ℝ (radialCutoff ρ) z = 0 := by
  rcases h with h | h
  · rw [(radialCutoff_eventuallyEq_one hρ h).fderiv_eq]; simp
  · rw [(radialCutoff_eventuallyEq_zero hρ h).fderiv_eq]; simp

theorem cutoffError_eq_zero {ρ : ℝ} (hρ : 0 ≤ ρ) (d : ℂ → FieldSpace) {z : ℂ} (h : ‖z‖ < ρ + 1 / 4 ∨ ρ + 3 / 4 < ‖z‖) :
    cutoffError ρ d z = 0 := by
  have hb : radialCutoff ρ z ^ 2 - radialCutoff ρ z = 0 := by
    rcases h with h | h
    · rw [radialCutoff_eq_one hρ (le_of_lt h)]; norm_num
    · rw [radialCutoff_eq_zero hρ (le_of_lt h)]; norm_num
  simp [cutoffError, fderiv_radialCutoff_eq_zero hρ h, hb]

theorem cutoffError_eventuallyEq_zero {ρ : ℝ} (hρ : 0 ≤ ρ) (d : ℂ → FieldSpace) {z : ℂ} (h : ‖z‖ < ρ + 1 / 4) :
    cutoffError ρ d =ᶠ[𝓝 z] fun _ => 0 := by
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h] with x hx
  exact cutoffError_eq_zero hρ d (Or.inl hx)

end CutoffModelSolution
end MonopoleEquations
