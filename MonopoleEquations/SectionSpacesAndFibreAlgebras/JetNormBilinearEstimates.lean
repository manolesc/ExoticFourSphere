import MonopoleEquations.SectionSpacesAndFibreAlgebras.JetNormLinearEstimates
open scoped Topology ContDiff Nat
open Set MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace JetNormCalculus

variable {W W' W'' : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W']
  [NormedSpace ℝ W'] [NormedAddCommGroup W''] [NormedSpace ℝ W'']
  {K U : Set RealFourSpace} (k : ℕ)

theorem exists_jetNormSq_bilinear_le (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (b : RealFourSpace → W →L[ℝ] W' →L[ℝ] W'') (hb : ContDiffOn ℝ ∞ b U) : ∃ C, ∀ f g,
      ContDiffOn ℝ ∞ f U → ContDiffOn ℝ ∞ g U → ∀ x ∈ K, jetNormSq k (fun y => b y (f y) (g y)) x ≤
        C * ∑ i ∈ Finset.range (k + 1), jetNormSq i f x * jetNormSq (k - i) g x := by
  obtain ⟨M, hM, hbound⟩ := exists_norm_iteratedFDeriv_le_of_isCompact hK hU hKU hb k
  refine ⟨(k + 1) * (2 ^ k * (2 ^ k * M)) ^ 2, fun f g hf hg x hx =>
    jetNormSq_le_of_norm_iteratedFDeriv_le (Finset.sum_nonneg fun i _ => mul_nonneg (jetNormSq_nonneg _ _ _)
      (jetNormSq_nonneg _ _ _)) fun j hj => ?_⟩
  have hxU := hKU hx
  set P := ∑ i ∈ Finset.range (k + 1), jetNormSq i f x * jetNormSq (k - i) g x
  have hs := Real.sqrt_nonneg P
  have hh := hb.clm_apply hf
  have inner : ∀ i ≤ j, ‖iteratedFDeriv ℝ i (fun y => b y (f y)) x‖ *
      ‖iteratedFDeriv ℝ (j - i) g x‖ ≤ 2 ^ k * (M * √P) := by
    intro i hi
    calc _ ≤ (∑ l ∈ Finset.range (i + 1), (i.choose l : ℝ) * ‖iteratedFDeriv ℝ l b x‖ *
            ‖iteratedFDeriv ℝ (i - l) f x‖) * ‖iteratedFDeriv ℝ (j - i) g x‖ :=
          mul_le_mul_of_nonneg_right (norm_iteratedFDeriv_clm_apply_le hU hxU hb hf i) (norm_nonneg _)
      _ = ∑ l ∈ Finset.range (i + 1), (i.choose l : ℝ) * (‖iteratedFDeriv ℝ l b x‖ *
            (‖iteratedFDeriv ℝ (i - l) f x‖ * ‖iteratedFDeriv ℝ (j - i) g x‖)) := by
          rw [Finset.sum_mul]; simp_rw [mul_assoc]
      _ ≤ 2 ^ i * (M * √P) := sum_choose_mul_le_two_pow_mul fun l hl =>
          mul_le_mul (hbound x hx l (by omega)) (norm_mul_norm_iteratedFDeriv_le_sqrt_sum k (by omega))
            (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hM
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega))
          (by positivity)
  have h2j : (2 : ℝ) ^ j ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hj
  calc _ ≤ _ := norm_iteratedFDeriv_clm_apply_le hU hxU hh hg j
    _ = ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
          (‖iteratedFDeriv ℝ i (fun y => b y (f y)) x‖ * ‖iteratedFDeriv ℝ (j - i) g x‖) := by
          simp_rw [mul_assoc]
    _ ≤ 2 ^ j * (2 ^ k * (M * √P)) := sum_choose_mul_le_two_pow_mul inner
    _ ≤ 2 ^ k * (2 ^ k * (M * √P)) := mul_le_mul_of_nonneg_right h2j (by positivity)
    _ = _ := by ring

theorem exists_jetNormSq_comp_le (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (ψ : RealFourSpace → RealFourSpace) (U' : Set RealFourSpace)
    (hU' : IsOpen U') (hψ : ContDiffOn ℝ ∞ ψ U) (hmap : MapsTo ψ U U') : ∃ C, ∀ f : RealFourSpace → W,
      ContDiffOn ℝ ∞ f U' → ∀ x ∈ K, jetNormSq k (f ∘ ψ) x ≤ C * jetNormSq k f (ψ x) := by
  obtain ⟨M, hM, hbound⟩ := exists_norm_iteratedFDeriv_le_of_isCompact hK hU hKU hψ k
  have hD : (1 : ℝ) ≤ max 1 M := le_max_left _ _
  refine ⟨(k + 1) * ((k ! : ℝ) * max 1 M ^ k) ^ 2, fun f hf x hx =>
    jetNormSq_le_of_norm_iteratedFDeriv_le (jetNormSq_nonneg _ _ _) fun j hj => ?_⟩
  have hxU := hKU hx
  have hs := Real.sqrt_nonneg (jetNormSq k f (ψ x))
  have h := norm_iteratedFDerivWithin_comp_le hf hψ (n := j) (mod_cast le_top) hU'.uniqueDiffOn
    hU.uniqueDiffOn hmap hxU (C := √(jetNormSq k f (ψ x))) (D := max 1 M)
    (fun i hi => by rw [iteratedFDerivWithin_eq_of_isOpen hU' (hmap hxU)]; exact norm_iteratedFDeriv_le_sqrt_jetNormSq (hi.trans hj) f _)
    (fun i hi1 hi => by
      rw [iteratedFDerivWithin_eq_of_isOpen hU hxU]
      exact (hbound x hx i (hi.trans hj)).trans ((le_max_right 1 M).trans (le_self_pow₀ hD (by omega))))
  rw [iteratedFDerivWithin_eq_of_isOpen hU hxU] at h
  have h1 : (j ! : ℝ) ≤ k ! := by exact_mod_cast Nat.factorial_le hj
  have h2 : max 1 M ^ j ≤ max 1 M ^ k := pow_le_pow_right₀ hD hj
  calc _ ≤ _ := h
    _ = (j ! : ℝ) * max 1 M ^ j * √(jetNormSq k f (ψ x)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (by positivity) (by positivity)) hs

theorem jetNormSq_add_le (hU : IsOpen U) {f g : RealFourSpace → W} (hf : ContDiffOn ℝ ∞ f U)
    (hg : ContDiffOn ℝ ∞ g U) {x : RealFourSpace} (hx : x ∈ U) :
    jetNormSq k (f + g) x ≤ 2 * jetNormSq k f x + 2 * jetNormSq k g x := by
  unfold jetNormSq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have h := norm_iteratedFDeriv_add_le hU hx hf hg j
  have h0 := norm_nonneg (iteratedFDeriv ℝ j (f + g) x)
  have ha := norm_nonneg (iteratedFDeriv ℝ j f x)
  have hb := norm_nonneg (iteratedFDeriv ℝ j g x)
  nlinarith [mul_le_mul h h h0 (add_nonneg ha hb),
    sq_nonneg (‖iteratedFDeriv ℝ j f x‖ - ‖iteratedFDeriv ℝ j g x‖)]

theorem integrableOn_jetNormSq (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) {f : RealFourSpace → W}
    (hf : ContDiffOn ℝ ∞ f U) : IntegrableOn (jetNormSq k f) K :=
  ((continuousOn_jetNormSq hU hf k).mono hKU).integrableOn_compact hK

theorem continuousOn_jetNormSq_and_integralJetNormSq_bounds (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (f g : RealFourSpace → W)
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) :
    ContinuousOn (jetNormSq k f) U ∧ (∀ x ∈ U, jetNormSq k (f + g) x ≤ 2 * jetNormSq k f x + 2 * jetNormSq k g x) ∧
    integralJetNormSq K k (f + g) ≤ 2 * integralJetNormSq K k f + 2 * integralJetNormSq K k g ∧ 0 ≤ integralJetNormSq K k f ∧ integralJetNormSq K k f ≤ integralJetNormSq K (k + 1) f := by
  have i1 := integrableOn_jetNormSq k hK hU hKU hf
  have i2 := integrableOn_jetNormSq k hK hU hKU hg
  have i3 : IntegrableOn (jetNormSq k (f + g)) K := integrableOn_jetNormSq k hK hU hKU (hf.add hg)
  have i4 := integrableOn_jetNormSq (k + 1) hK hU hKU hf
  refine ⟨continuousOn_jetNormSq hU hf k, fun x hx => jetNormSq_add_le k hU hf hg hx, ?_,
    integral_nonneg fun x => jetNormSq_nonneg _ _ _, ?_⟩
  · unfold integralJetNormSq
    calc ∫ x in K, jetNormSq k (f + g) x ≤ ∫ x in K, (2 * jetNormSq k f x + 2 * jetNormSq k g x) :=
          setIntegral_mono_on i3 ((i1.const_mul 2).add (i2.const_mul 2)) hK.measurableSet
            fun x hx => jetNormSq_add_le k hU hf hg (hKU hx)
      _ = _ := by
          rw [integral_add (i1.const_mul 2) (i2.const_mul 2), integral_const_mul,
            integral_const_mul]
  · exact integral_mono_of_nonneg (ae_of_all _ fun x => jetNormSq_nonneg _ _ _) i4
      (ae_of_all _ fun x => jetNormSq_mono (Nat.le_succ k) f x)

end JetNormCalculus
end MonopoleEquations
