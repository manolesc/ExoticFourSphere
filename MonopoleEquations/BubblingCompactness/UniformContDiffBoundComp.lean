import MonopoleEquations.BubblingCompactness.GaugeFixingStatements
open scoped ContDiff Topology
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace IteratedFDerivCompBounds

variable {E W W' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W']

lemma natCast_le_top (n : ℕ) : (n : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top

lemma norm_iteratedFDeriv_comp_le_factorial_mul {s : Set E} {t : Set W} (hs : IsOpen s) (ht : IsOpen t) {φ : W → W'} {f : E → W}
    (hφ : ContDiffOn ℝ ∞ φ t) (hf : ContDiffOn ℝ ∞ f s) (hst : MapsTo f s t) {x : E} (hx : x ∈ s)
    (k : ℕ) {C D : ℝ} (hC : ∀ i ≤ k, ‖iteratedFDeriv ℝ i φ (f x)‖ ≤ C)
    (hD : ∀ i, 1 ≤ i → i ≤ k → ‖iteratedFDeriv ℝ i f x‖ ≤ D) :
    ∀ j ≤ k, ‖iteratedFDeriv ℝ j (fun y => φ (f y)) x‖ ≤ k.factorial * C * max 1 D ^ k := by
  intro j hj
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (Nat.zero_le _))
  have hM : 1 ≤ max 1 D := le_max_left _ _
  have h1 : ‖iteratedFDerivWithin ℝ j (φ ∘ f) s x‖ ≤ j.factorial * C * max 1 D ^ j := by
    apply norm_iteratedFDerivWithin_comp_le hφ hf (natCast_le_top j) ht.uniqueDiffOn hs.uniqueDiffOn
      hst hx
    · intro i hi
      rw [iteratedFDerivWithin_of_isOpen i ht (hst hx)]
      exact hC i (hi.trans hj)
    · intro i hi1 hij
      rw [iteratedFDerivWithin_of_isOpen i hs hx]
      calc ‖iteratedFDeriv ℝ i f x‖ ≤ D := hD i hi1 (hij.trans hj)
        _ ≤ max 1 D := le_max_right _ _
        _ = max 1 D ^ 1 := (pow_one _).symm
        _ ≤ max 1 D ^ i := pow_le_pow_right₀ hM hi1
  rw [iteratedFDerivWithin_of_isOpen j hs hx] at h1
  refine h1.trans ?_
  have e1 : (j.factorial : ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_le hj
  have e2 : max 1 D ^ j ≤ max 1 D ^ k := pow_le_pow_right₀ hM hj
  have e3 : (0:ℝ) ≤ max 1 D ^ j := pow_nonneg (zero_le_one.trans hM) _
  calc (j.factorial : ℝ) * C * max 1 D ^ j ≤ k.factorial * C * max 1 D ^ j := by gcongr
    _ ≤ k.factorial * C * max 1 D ^ k := by gcongr

lemma exists_bound_norm_iteratedFDeriv_of_isCompact {O K : Set W} {φ : W → W'} (hO : IsOpen O) (hK : IsCompact K) (hKO : K ⊆ O)
    (hφ : ContDiffOn ℝ ∞ φ O) (k : ℕ) :
    ∃ C, ∀ i ≤ k, ∀ y ∈ K, ‖iteratedFDeriv ℝ i φ y‖ ≤ C := by
  have hc : ContinuousOn
      (fun y => ∑ i ∈ Finset.range (k+1), ‖iteratedFDerivWithin ℝ i φ O y‖) O :=
    continuousOn_finsetSum _ fun i _ =>
      (hφ.continuousOn_iteratedFDerivWithin (natCast_le_top i) hO.uniqueDiffOn).norm
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hc.mono hKO)
  refine ⟨C, fun i hi y hy => ?_⟩
  rw [← iteratedFDerivWithin_of_isOpen i hO (hKO hy)]
  refine le_trans ?_ ((Real.le_norm_self _).trans (hC y hy))
  exact Finset.single_le_sum (f := fun i => ‖iteratedFDerivWithin ℝ i φ O y‖)
    (fun j _ => norm_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le hi))

end IteratedFDerivCompBounds

open IteratedFDerivCompBounds in
theorem uniformContDiffBoundComp_holds : UniformContDiffBoundComp := by
  intro ι E W W' _ _ _ _ _ _ l V k f
  refine ⟨?_, ?_, ?_⟩
  · intro O φ hf hev hφ
    obtain ⟨Cf, hCf⟩ := hf
    obtain ⟨Cφ, hCφ⟩ := hφ
    refine ⟨(k+1).factorial * Cφ * max 1 Cf ^ (k+1), ?_⟩
    filter_upwards [hCf, hev, hCφ] with n h1 h2 h3
    obtain ⟨hVo, -, hb⟩ := h1
    obtain ⟨hsm, hmap⟩ := h2
    obtain ⟨hOo, hφs, hφb⟩ := h3
    refine ⟨hVo, hφs.comp hsm hmap, fun j hj y hy => ?_⟩
    refine norm_iteratedFDeriv_comp_le_factorial_mul hVo hOo hφs hsm hmap hy (k+1) (fun i hi => hφb i hi _ (hmap hy))
      (fun i hi1 hik => ?_) j hj
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    rw [← norm_iteratedFDeriv_fderiv]
    exact hb m (by omega) y hy
  · intro O K φ hO hK hKO hφ hf hmap
    obtain ⟨Cf, hCf⟩ := hf
    obtain ⟨Cφ, hCφ⟩ := exists_bound_norm_iteratedFDeriv_of_isCompact hO hK hKO hφ k
    refine ⟨k.factorial * Cφ * max 1 Cf ^ k, ?_⟩
    filter_upwards [hCf, hmap] with n h1 h2
    obtain ⟨hVo, hsm, hb⟩ := h1
    have hmapO : MapsTo (f n) (V n) O := fun y hy => hKO (h2 hy)
    refine ⟨hVo, hφ.comp hsm hmapO, fun j hj y hy => ?_⟩
    exact norm_iteratedFDeriv_comp_le_factorial_mul hVo hO hφ hsm hmapO hy k (fun i hi => hCφ i hi _ (h2 hy))
      (fun i _ hik => hb i hik y hy) j hj
  · intro O K φ hO hK hKO hφ hV
    obtain ⟨C, hC⟩ := exists_bound_norm_iteratedFDeriv_of_isCompact hO hK hKO hφ k
    refine ⟨C, ?_⟩
    filter_upwards [hV] with n h
    exact ⟨h.1, hφ.mono (h.2.trans hKO), fun j hj y hy => hC j hj y (h.2 hy)⟩

instance instFactUniformContDiffBoundComp : Fact UniformContDiffBoundComp := ⟨uniformContDiffBoundComp_holds⟩

end MonopoleEquations
