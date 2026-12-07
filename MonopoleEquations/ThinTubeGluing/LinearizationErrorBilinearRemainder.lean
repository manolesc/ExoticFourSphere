import MonopoleEquations.ThinTubeGluing.ModelSolutionData
import MonopoleEquations.ThinTubeGluing.IteratedDerivIntervalIntegral
import MonopoleEquations.ThinTubeGluing.IteratedDerivCompositionBound
import MonopoleEquations.ThinTubeGluing.LinearizationErrorSecondDerivIntegral
open scoped ContDiff Topology
open Set Filter
noncomputable section
namespace MonopoleEquations
namespace LinearizationErrorBounds
open DeckPeriodicTubeSolutions

variable {W W' : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup W'] [NormedSpace ℝ W'] [CompleteSpace W']

def linearizationErrorIntegrand (N : RealFourSpace → W → W') (Φ φ : RealFourSpace → W) (p : RealFourSpace × ℝ) : W →L[ℝ] W →L[ℝ] W' :=
  (1 - p.2) • restrictBilinToSnd (fderiv ℝ (fderiv ℝ (fun q : RealFourSpace × W => N q.1 q.2)) (p.1, Φ p.1 + p.2 • φ p.1))

theorem contDiffOn_fderiv_fderiv_uncurry {U : Set RealFourSpace} (hU : IsOpen U) {N : RealFourSpace → W → W'}
    (hN : ContDiffOn ℝ ∞ (fun p : RealFourSpace × W => N p.1 p.2) (U ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ (fun q : RealFourSpace × W => N q.1 q.2))) (U ×ˢ univ) := by
  have hO : IsOpen (U ×ˢ (univ : Set W)) := hU.prod isOpen_univ
  have h1 : (∞ : WithTop ℕ∞) + 1 ≤ ∞ := by exact_mod_cast le_top
  exact (hN.fderiv_of_isOpen hO h1).fderiv_of_isOpen hO h1

theorem contDiffOn_graph_add_smul {U : Set RealFourSpace} {Φ φ : RealFourSpace → W} (hΦ : ContDiffOn ℝ ∞ Φ U) (hφ : ContDiffOn ℝ ∞ φ U)
    (t : ℝ) : ContDiffOn ℝ ∞ (fun y => (y, Φ y + t • φ y)) U :=
  contDiffOn_id.prodMk (hΦ.add (hφ.const_smul t))

theorem contDiffOn_linearizationErrorIntegrand {U : Set RealFourSpace} (hU : IsOpen U) {N : RealFourSpace → W → W'} {Φ φ : RealFourSpace → W}
    (hN : ContDiffOn ℝ ∞ (fun p : RealFourSpace × W => N p.1 p.2) (U ×ˢ univ)) (hΦ : ContDiffOn ℝ ∞ Φ U)
    (hφ : ContDiffOn ℝ ∞ φ U) : ContDiffOn ℝ ∞ (linearizationErrorIntegrand N Φ φ) (U ×ˢ univ) := by
  have hmU : MapsTo (fun p : RealFourSpace × ℝ => p.1) (U ×ˢ univ) U := fun p hp => hp.1
  have hFj : ContDiffOn ℝ ∞ (fun p : RealFourSpace × ℝ => (p.1, Φ p.1 + p.2 • φ p.1)) (U ×ˢ univ) :=
    contDiffOn_fst.prodMk ((hΦ.comp contDiffOn_fst hmU).add
      (contDiffOn_snd.smul (hφ.comp contDiffOn_fst hmU)))
  have hmaps : MapsTo (fun p : RealFourSpace × ℝ => (p.1, Φ p.1 + p.2 • φ p.1)) (U ×ˢ univ) (U ×ˢ univ) :=
    fun p hp => ⟨hp.1, mem_univ _⟩
  exact (contDiffOn_const.sub contDiffOn_snd).smul
    ((restrictBilinToSnd (W := W) (W' := W')).contDiff.comp_contDiffOn ((contDiffOn_fderiv_fderiv_uncurry hU hN).comp hFj hmaps))

theorem linearizationError_eq_integral_linearizationErrorIntegrand {U : Set RealFourSpace} (hU : IsOpen U) {N : RealFourSpace → W → W'} {Φ φ : RealFourSpace → W}
    (hN : ContDiffOn ℝ ∞ (fun p : RealFourSpace × W => N p.1 p.2) (U ×ˢ univ)) (hΦ : ContDiffOn ℝ ∞ Φ U)
    (hφ : ContDiffOn ℝ ∞ φ U) {x : RealFourSpace} (hx : x ∈ U) :
    linearizationError N Φ φ x = (∫ t in (0:ℝ)..1, linearizationErrorIntegrand N Φ φ (x, t)) (φ x) (φ x) := by
  have hc : Continuous (fun t : ℝ => linearizationErrorIntegrand N Φ φ (x, t)) :=
    (contDiffOn_linearizationErrorIntegrand hU hN hΦ hφ).continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
      (fun t => ⟨hx, mem_univ _⟩)
  have hc2 : Continuous (fun t : ℝ => linearizationErrorIntegrand N Φ φ (x, t) (φ x)) :=
    (ContinuousLinearMap.apply ℝ (W →L[ℝ] W') (φ x)).continuous.comp hc
  rw [linearizationError_eq_integral_fderiv_fderiv hU hN hx, ContinuousLinearMap.intervalIntegral_apply (hc.intervalIntegrable _ _),
    ContinuousLinearMap.intervalIntegral_apply (hc2.intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp [linearizationErrorIntegrand, restrictBilinToSnd_apply]

theorem norm_iteratedFDeriv_integral_linearizationErrorIntegrand_le {U : Set RealFourSpace} (hU : IsOpen U) {N : RealFourSpace → W → W'} {Φ φ : RealFourSpace → W}
    (hN : ContDiffOn ℝ ∞ (fun p : RealFourSpace × W => N p.1 p.2) (U ×ˢ univ)) (hΦ : ContDiffOn ℝ ∞ Φ U)
    (hφ : ContDiffOn ℝ ∞ φ U) {M : ℝ} {x : RealFourSpace} (hx : x ∈ U)
    (hNb : ∀ v, ∀ j ≤ 10, ‖iteratedFDeriv ℝ j (fun p : RealFourSpace × W => N p.1 p.2) (x, v)‖ ≤ M)
    (hΦb : ∀ j ≤ 8, ‖iteratedFDeriv ℝ j Φ x‖ ≤ M) (hφ4 : jetNormSq 4 φ x ≤ 1) {i : ℕ} (hi : i ≤ 8) :
    ‖iteratedFDeriv ℝ i (fun y => ∫ t in (0:ℝ)..1, linearizationErrorIntegrand N Φ φ (y, t)) x‖ ≤
      (Fintype.card (OrderedFinpartition i) : ℝ) * ((‖restrictBilinToSnd (W := W) (W' := W')‖ * M) *
        ((2 * (‖ContinuousLinearMap.inl ℝ RealFourSpace W‖ + ‖ContinuousLinearMap.inr ℝ RealFourSpace W‖ * (M + 1) + 1)) ^ i *
          (1 + Real.sqrt (jetNormSq i φ x)))) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hΦb 0 (by norm_num))
  have hO : IsOpen (U ×ˢ (univ : Set W)) := hU.prod isOpen_univ
  have hDD := contDiffOn_fderiv_fderiv_uncurry hU hN
  refine norm_iteratedFDeriv_intervalIntegral_le hU (contDiffOn_linearizationErrorIntegrand hU hN hΦ hφ) i hx (fun t ht => ?_)
  set Lt : (RealFourSpace × W →L[ℝ] RealFourSpace × W →L[ℝ] W') →L[ℝ] (W →L[ℝ] W →L[ℝ] W') := (1 - t) • restrictBilinToSnd with hLt
  have heq : (fun y => linearizationErrorIntegrand N Φ φ (y, t)) =
      (⇑Lt ∘ fderiv ℝ (fderiv ℝ (fun q : RealFourSpace × W => N q.1 q.2))) ∘ (fun y => (y, Φ y + t • φ y)) := by
    funext y; simp [linearizationErrorIntegrand, Lt]
  rw [heq]
  have ha := norm_nonneg (ContinuousLinearMap.inl ℝ RealFourSpace W)
  have hb := norm_nonneg (ContinuousLinearMap.inr ℝ RealFourSpace W)
  refine norm_iteratedFDeriv_comp_le_card_orderedFinpartition hU hO (contDiffOn_graph_add_smul hΦ hφ t) (Lt.contDiff.comp_contDiffOn hDD)
    (fun y hy => ⟨hy, mem_univ _⟩) hx hi (fun s => ‖iteratedFDeriv ℝ s φ x‖) ?_ ?_
    (fun s => norm_nonneg _) ?_ ?_ (Real.sqrt_nonneg _) ?_
  · intro k hk
    have hat : ContDiffAt ℝ ∞ (fderiv ℝ (fderiv ℝ (fun q : RealFourSpace × W => N q.1 q.2)))
        (x, Φ x + t • φ x) := hDD.contDiffAt (hO.mem_nhds ⟨hx, mem_univ _⟩)
    refine (Lt.norm_iteratedFDeriv_comp_left hat (WithTop.coe_le_coe.2 le_top)).trans ?_
    rw [norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv]
    have h1 : ‖Lt‖ ≤ ‖restrictBilinToSnd (W := W) (W' := W')‖ := by
      rw [hLt, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.2])]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [ht.1])
    exact mul_le_mul h1 (hNb _ (k + 1 + 1) (by omega)) (norm_nonneg _) (norm_nonneg _)
  · intro s hs1 hsi
    refine (norm_iteratedFDeriv_prodMk_add_smul_le hU hΦ hφ hx ht s hs1).trans ?_
    have h1 := hΦb s (by omega)
    have hy := norm_nonneg (iteratedFDeriv ℝ s φ x)
    nlinarith [mul_le_mul_of_nonneg_left h1 hb, mul_nonneg (mul_nonneg hb hM) hy, mul_nonneg ha hy]
  · intro s hs
    have h : ‖iteratedFDeriv ℝ s φ x‖ ^ 2 ≤ jetNormSq 4 φ x := by
      unfold jetNormSq
      exact Finset.single_le_sum (f := fun j => ‖iteratedFDeriv ℝ j φ x‖ ^ 2)
        (fun _ _ => by positivity) (Finset.mem_range.2 (by omega))
    nlinarith [norm_nonneg (iteratedFDeriv ℝ s φ x)]
  · intro s hs
    have h : ‖iteratedFDeriv ℝ s φ x‖ ^ 2 ≤ jetNormSq i φ x := by
      unfold jetNormSq
      exact Finset.single_le_sum (f := fun j => ‖iteratedFDeriv ℝ j φ x‖ ^ 2)
        (fun _ _ => by positivity) (Finset.mem_range.2 (by omega))
    exact (le_abs_self _).trans (Real.abs_le_sqrt h)
  · have := mul_nonneg hb (by linarith : (0:ℝ) ≤ M + 1)
    linarith

end LinearizationErrorBounds

theorem LinearizationErrorBounds.sq_le_two_mul_sq_mul_one_add_sq {a K T : ℝ} (ha : 0 ≤ a) (h : a ≤ K * (1 + T)) :
    a ^ 2 ≤ 2 * K ^ 2 * (1 + T ^ 2) := by
  have h3 : a ^ 2 ≤ (K * (1 + T)) ^ 2 := pow_le_pow_left₀ ha h 2
  have h4 : (1 + T) ^ 2 ≤ 2 * (1 + T ^ 2) := by nlinarith [sq_nonneg (1 - T)]
  calc a ^ 2 ≤ (K * (1 + T)) ^ 2 := h3
    _ = K ^ 2 * (1 + T) ^ 2 := by ring
    _ ≤ K ^ 2 * (2 * (1 + T ^ 2)) := mul_le_mul_of_nonneg_left h4 (sq_nonneg K)
    _ = 2 * K ^ 2 * (1 + T ^ 2) := by ring

theorem LinearizationErrorBounds.mul_le_mul_pow_eight_of_le {c S L M B T : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ S) (hL : 0 ≤ L) (hM : 0 ≤ M)
    {i : ℕ} (hi : i ≤ 8) (hB1 : 1 ≤ 2 * B) (hT : 0 ≤ T) :
    c * (L * M * ((2 * B) ^ i * (1 + T))) ≤ S * (L * M * (2 * B) ^ 8) * (1 + T) := by
  have hpow : (2 * B) ^ i ≤ (2 * B) ^ 8 := pow_le_pow_right₀ hB1 hi
  have hA : 0 ≤ L * M := mul_nonneg hL hM
  have hp0 : 0 ≤ (2 * B) ^ i := pow_nonneg (by linarith) _
  have e : c * (L * M * ((2 * B) ^ i * (1 + T))) = c * (L * M * (2 * B) ^ i) * (1 + T) := by ring
  rw [e]
  refine mul_le_mul_of_nonneg_right ?_ (by linarith)
  exact mul_le_mul hc (mul_le_mul_of_nonneg_left hpow hA) (mul_nonneg hA hp0) (hc0.trans hc)

open LinearizationErrorBounds in
theorem quadraticRemainderBilinearBound_holds : LinearizationErrorBilinearFactorization := by
  intro W _ _ _ W' _ _ _ M
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = ‖ContinuousLinearMap.inl ℝ RealFourSpace W‖ +
      ‖ContinuousLinearMap.inr ℝ RealFourSpace W‖ * (M + 1) + 1 := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ j ∈ Finset.range 9, (Fintype.card (OrderedFinpartition j) : ℝ) :=
    ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = ‖restrictBilinToSnd (W := W) (W' := W')‖ := ⟨_, rfl⟩
  refine ⟨2 * (S * (L * M * (2 * B) ^ 8)) ^ 2, by positivity, ?_⟩
  intro U N Φ φ hU hN hΦ hφ
  refine ⟨fun x => ∫ t in (0:ℝ)..1, linearizationErrorIntegrand N Φ φ (x, t), contDiffOn_intervalIntegral_param hU (contDiffOn_linearizationErrorIntegrand hU hN hΦ hφ),
    fun x hx => linearizationError_eq_integral_linearizationErrorIntegrand hU hN hΦ hφ hx, ?_⟩
  intro x hx hNb hΦb hφ4 i hi
  have h := norm_iteratedFDeriv_integral_linearizationErrorIntegrand_le hU hN hΦ hφ hx hNb hΦb hφ4 hi
  rw [← hBdef, ← hL] at h
  have hM : 0 ≤ M := (norm_nonneg _).trans (hΦb 0 (by norm_num))
  have hL0 : 0 ≤ L := hL ▸ ContinuousLinearMap.opNorm_nonneg _
  have hB1 : 1 ≤ 2 * B := by
    have := mul_nonneg (norm_nonneg (ContinuousLinearMap.inr ℝ RealFourSpace W)) (by linarith : (0:ℝ) ≤ M + 1)
    have := norm_nonneg (ContinuousLinearMap.inl ℝ RealFourSpace W)
    rw [hBdef]; linarith
  have hj : 0 ≤ jetNormSq i φ x := Finset.sum_nonneg (fun _ _ => by positivity)
  have hTT : Real.sqrt (jetNormSq i φ x) ^ 2 = jetNormSq i φ x := Real.sq_sqrt hj
  have hcard : (Fintype.card (OrderedFinpartition i) : ℝ) ≤ S := by
    rw [hS]
    exact Finset.single_le_sum (f := fun j => (Fintype.card (OrderedFinpartition j) : ℝ))
      (fun _ _ => by positivity) (Finset.mem_range.2 (by omega))
  have h2 := h.trans (mul_le_mul_pow_eight_of_le (Nat.cast_nonneg _) hcard hL0 hM hi hB1 (Real.sqrt_nonneg _))
  have h3 := sq_le_two_mul_sq_mul_one_add_sq (norm_nonneg _) h2
  rw [hTT] at h3
  exact h3

instance instFactQuadraticRemainderBilinearBound : Fact LinearizationErrorBilinearFactorization := ⟨quadraticRemainderBilinearBound_holds⟩

end MonopoleEquations
