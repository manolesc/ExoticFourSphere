import MonopoleEquations.ExponentialDecay.HalfCylinderSolutions
open scoped RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations
namespace SpinorFieldDecay

variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]

lemma natCast_le_infty (n : ℕ) : (n : ℕ∞ω) ≤ ∞ := by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤)

lemma iteratedFDeriv_eq_of_eqOn {U : Set ℂ} (hU : IsOpen U) {F G : ℂ → A} (h : Set.EqOn F G U) {x : ℂ} (hx : x ∈ U)
    (n : ℕ) : iteratedFDeriv ℝ n F x = iteratedFDeriv ℝ n G x := by
  have : F =ᶠ[𝓝 x] G := Filter.eventually_of_mem (hU.mem_nhds hx) h
  exact (this.iteratedFDeriv ℝ n).eq_of_nhds

lemma iteratedFDerivNorm_eq_of_eqOn {U : Set ℂ} (hU : IsOpen U) {F G : ℂ → A} (h : Set.EqOn F G U) {x : ℂ} (hx : x ∈ U)
    (n : ℕ) : iteratedFDerivNorm n F x = iteratedFDerivNorm n G x := by
  simp only [iteratedFDerivNorm]; rw [iteratedFDeriv_eq_of_eqOn hU h hx n]

lemma iteratedFDerivNorm_const_le (c : A) (n : ℕ) (x : ℂ) : iteratedFDerivNorm n (fun _ : ℂ => c) x ≤ ‖c‖ := by
  rcases n with _ | n
  · simp [iteratedFDerivNorm, norm_iteratedFDeriv_zero]
  · simp [iteratedFDerivNorm, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n)]

lemma iteratedFDerivNorm_add_le {F G : ℂ → A} {x : ℂ} {n : ℕ} (hF : ContDiffAt ℝ n F x) (hG : ContDiffAt ℝ n G x) :
    iteratedFDerivNorm n (fun w => F w + G w) x ≤ iteratedFDerivNorm n F x + iteratedFDerivNorm n G x := by
  have := iteratedFDeriv_add_apply hF hG
  simp only [iteratedFDerivNorm]
  rw [show (fun w => F w + G w) = F + G from rfl, this]
  exact norm_add_le _ _

lemma iteratedFDerivNorm_sub_le {F G : ℂ → A} {x : ℂ} {n : ℕ} (hF : ContDiffAt ℝ n F x) (hG : ContDiffAt ℝ n G x) :
    iteratedFDerivNorm n (fun w => F w - G w) x ≤ iteratedFDerivNorm n F x + iteratedFDerivNorm n G x := by
  have := iteratedFDeriv_sub_apply hF hG
  simp only [iteratedFDerivNorm]
  rw [show (fun w => F w - G w) = F - G from rfl, this]
  exact norm_sub_le _ _

lemma iteratedFDerivNorm_clm_apply_le (L : A →L[ℝ] B) {F : ℂ → A} {x : ℂ} {n : ℕ} (hF : ContDiffAt ℝ n F x) :
    iteratedFDerivNorm n (fun w => L (F w)) x ≤ ‖L‖ * iteratedFDerivNorm n F x :=
  L.norm_iteratedFDeriv_comp_left hF le_rfl

lemma iteratedFDerivNorm_exp_mul_re_le (κ : ℝ) (h0 : 0 ≤ κ) (h1 : κ ≤ 1) (n : ℕ) (x : ℂ) :
    iteratedFDerivNorm n (fun w : ℂ => Real.exp (κ * w.re)) x ≤ Real.exp (κ * x.re) := by
  set g : ℂ →L[ℝ] ℝ := κ • Complex.reCLM with hgdef
  have hfun : (fun w : ℂ => Real.exp (κ * w.re)) = Real.exp ∘ g := by
    funext w; simp [g]
  simp only [iteratedFDerivNorm]
  rw [hfun, g.iteratedFDeriv_comp_right (Real.contDiff_exp (n := ∞)) x (natCast_le_infty n)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hg : ‖g‖ ≤ 1 := by
    calc ‖g‖ ≤ ‖κ‖ * ‖Complex.reCLM‖ := norm_smul_le _ _
      _ ≤ 1 := by rw [Complex.reCLM_norm, Real.norm_eq_abs, abs_of_nonneg h0]; linarith
  have hp : ∏ _i : Fin n, ‖g‖ ≤ 1 := Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => hg)
  have he : ‖iteratedFDeriv ℝ n Real.exp (g x)‖ = Real.exp (κ * x.re) := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, Real.iter_deriv_exp]
    simp [g, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rw [he]
  calc _ ≤ Real.exp (κ * x.re) * 1 := mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le
    _ = _ := mul_one _

lemma iteratedFDerivNorm_smul_le {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℝ} {G : ℂ → A} (hf : ContDiffOn ℝ ∞ f U)
    (hG : ContDiffOn ℝ ∞ G U) {x : ℂ} (hx : x ∈ U) (n : ℕ) :
    iteratedFDerivNorm n (fun w => f w • G w) x ≤
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * iteratedFDerivNorm i f x * iteratedFDerivNorm (n - i) G x := by
  have hu : UniqueDiffOn ℝ U := hU.uniqueDiffOn
  have h := norm_iteratedFDerivWithin_smul_le hf hG hu hx (n := n) (natCast_le_infty n)
  simp only [iteratedFDerivNorm]
  rw [← iteratedFDerivWithin_of_isOpen n hU hx]
  refine h.trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
  rw [iteratedFDerivWithin_of_isOpen i hU hx, iteratedFDerivWithin_of_isOpen (n - i) hU hx]

end SpinorFieldDecay
end MonopoleEquations

namespace MonopoleEquations
open PlanarFieldEquations
namespace SpinorFieldDecay

lemma measurableEquivRealProd_apply (z : ℂ) : Complex.measurableEquivRealProd z = (z.re, z.im) := rfl
lemma measurableEquivRealProd_symm_apply (p : ℝ × ℝ) : Complex.measurableEquivRealProd.symm p = (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [Complex.measurableEquivRealProd]

lemma integral_vertical_Icc_le_two_mul_of_periodic {g : ℂ → ℝ} {a B s b0 : ℝ} (hc : ContinuousOn g {w | w.re < a})
    (h0 : ∀ w, 0 ≤ g w) (hper : ∀ w : ℂ, w.re < a → g (w + Real.pi * Complex.I) = g w)
    (hB : ∫ θ in (0:ℝ)..Real.pi, g (s + θ * Complex.I) ≤ B) (hs : s < a) :
    ∫ θ in Set.Icc b0 (b0 + 1), g (s + θ * Complex.I) ≤ 2 * B := by
  set h : ℝ → ℝ := fun θ => g (s + θ * Complex.I) with hh
  have hcont : Continuous h := by
    have hl : Continuous fun θ : ℝ => (s : ℂ) + θ * Complex.I := by fun_prop
    exact hc.comp_continuous hl (fun θ => by simp [hs])
  have hP : Function.Periodic h Real.pi := by
    intro θ
    simp only [hh]
    have := hper (s + θ * Complex.I) (by simp [hs])
    rw [← this]; congr 1; push_cast; ring
  set k : ℤ := ⌊b0 / Real.pi⌋
  set c : ℝ := k * Real.pi
  have hpi := Real.pi_gt_three
  have hc1 : c ≤ b0 := by
    have := Int.floor_le (b0 / Real.pi)
    have := (le_div_iff₀ Real.pi_pos).1 this
    simpa [c] using this
  have hc2 : b0 < c + Real.pi := by
    have := Int.lt_floor_add_one (b0 / Real.pi)
    have := (div_lt_iff₀ Real.pi_pos).1 this
    simp only [c]; nlinarith
  have hsub : Set.Icc b0 (b0 + 1) ⊆ Set.Icc c (c + Real.pi + Real.pi) := by
    intro θ ⟨h1, h2⟩; constructor <;> linarith
  have hi : IntegrableOn h (Set.Icc c (c + Real.pi + Real.pi)) :=
    hcont.continuousOn.integrableOn_compact isCompact_Icc
  have step1 : ∫ θ in Set.Icc b0 (b0 + 1), h θ ≤ ∫ θ in Set.Icc c (c + Real.pi + Real.pi), h θ :=
    setIntegral_mono_set hi (Eventually.of_forall fun θ => h0 _) hsub.eventuallyLE
  have ii : ∀ p q : ℝ, IntervalIntegrable h volume p q := fun p q => hcont.intervalIntegrable p q
  have step2 : ∫ θ in Set.Icc c (c + Real.pi + Real.pi), h θ =
      (∫ θ in c..c + Real.pi, h θ) + ∫ θ in (c + Real.pi)..(c + Real.pi + Real.pi), h θ := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_add_adjacent_intervals (ii _ _) (ii _ _)]
  have e1 : ∫ θ in c..c + Real.pi, h θ = ∫ θ in (0:ℝ)..0 + Real.pi, h θ := hP.intervalIntegral_add_eq c 0
  have e2 : ∫ θ in (c + Real.pi)..(c + Real.pi + Real.pi), h θ = ∫ θ in (0:ℝ)..0 + Real.pi, h θ :=
    hP.intervalIntegral_add_eq (c + Real.pi) 0
  rw [zero_add] at e1 e2
  have : ∫ θ in (0:ℝ)..Real.pi, h θ ≤ B := hB
  linarith

lemma integrableOn_ball_and_integral_le_of_periodic {g : ℂ → ℝ} {a B : ℝ} (hc : ContinuousOn g {w | w.re < a})
    (h0 : ∀ w, 0 ≤ g w) (hper : ∀ w : ℂ, w.re < a → g (w + Real.pi * Complex.I) = g w)
    (hB : ∀ s : ℝ, s < a → ∫ θ in (0:ℝ)..Real.pi, g (s + θ * Complex.I) ≤ B) (z₀ : ℂ)
    (hz : z₀.re + 1 < a) :
    IntegrableOn g (ball z₀ (1 / 2)) ∧ ∫ z in ball z₀ (1 / 2), g z ≤ 2 * B := by
  set a0 := z₀.re - 1 / 2
  set b0 := z₀.im - 1 / 2
  set S : Set (ℝ × ℝ) := Set.Icc a0 (a0 + 1) ×ˢ Set.Icc b0 (b0 + 1)
  set R : Set ℂ := Complex.measurableEquivRealProd ⁻¹' S
  have hR : R = {z : ℂ | z.re ∈ Set.Icc a0 (a0 + 1) ∧ z.im ∈ Set.Icc b0 (b0 + 1)} := by
    ext z; simp [R, S]; tauto
  have hball : ball z₀ (1 / 2) ⊆ R := by
    intro z hz'
    rw [mem_ball, dist_eq_norm] at hz'
    have h1 := Complex.abs_re_le_norm (z - z₀)
    have h2 := Complex.abs_im_le_norm (z - z₀)
    rw [Complex.sub_re] at h1; rw [Complex.sub_im] at h2
    rw [hR]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [a0, b0] <;>
      linarith [abs_le.1 (h1.trans hz'.le), abs_le.1 (h2.trans hz'.le)]
  have hRa : R ⊆ {w | w.re < a} := by
    intro z hz'; rw [hR] at hz'; obtain ⟨⟨_, h2⟩, _⟩ := hz'
    show z.re < a; simp only [a0] at h2; linarith
  have hRc : IsCompact R := by
    have : IsCompact S := isCompact_Icc.prod isCompact_Icc
    exact Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.2 this
  have hRi : IntegrableOn g R := (hc.mono hRa).integrableOn_compact hRc
  refine ⟨hRi.mono_set hball, ?_⟩
  have st1 : ∫ z in ball z₀ (1 / 2), g z ≤ ∫ z in R, g z :=
    setIntegral_mono_set hRi (Eventually.of_forall fun z => h0 _) hball.eventuallyLE
  have st2 : ∫ z in R, g z = ∫ p in S, g (Complex.measurableEquivRealProd.symm p) := by
    have := Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb
      Complex.measurableEquivRealProd.measurableEmbedding (fun p => g (Complex.measurableEquivRealProd.symm p)) S
    simpa using this
  have hSi : IntegrableOn (fun p => g (Complex.measurableEquivRealProd.symm p)) S (volume.prod volume) := by
    have hcS : ContinuousOn (fun p => g (Complex.measurableEquivRealProd.symm p)) S := by
      refine hc.comp (Complex.equivRealProdCLM.symm.continuous.continuousOn) ?_
      intro p hp
      have : Complex.measurableEquivRealProd.symm p ∈ R := by simp [R, hp]
      exact hRa this
    have := hcS.integrableOn_compact (μ := volume) (isCompact_Icc.prod isCompact_Icc)
    rwa [Measure.volume_eq_prod] at this
  have st3 := setIntegral_prod (fun p => g (Complex.measurableEquivRealProd.symm p)) hSi
  rw [← Measure.volume_eq_prod] at st3
  have inner : ∀ s ∈ Set.Icc a0 (a0 + 1),
      ∫ θ in Set.Icc b0 (b0 + 1), g (Complex.measurableEquivRealProd.symm (s, θ)) ≤ 2 * B := by
    intro s hs
    simp only [measurableEquivRealProd_symm_apply]
    exact integral_vertical_Icc_le_two_mul_of_periodic hc h0 hper (hB s (by simp only [a0] at hs; linarith [hs.2])) (by simp only [a0] at hs; linarith [hs.2])
  have outer : ∫ s in Set.Icc a0 (a0 + 1), ∫ θ in Set.Icc b0 (b0 + 1),
      g (Complex.measurableEquivRealProd.symm (s, θ)) ≤ ∫ s in Set.Icc a0 (a0 + 1), 2 * B := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun s => integral_nonneg fun θ => h0 _)
      (integrableOn_const (by simp)) ?_
    exact (ae_restrict_mem measurableSet_Icc).mono fun s hs => inner s hs
  have hv : ∫ s in Set.Icc a0 (a0 + 1), 2 * B = 2 * B := by simp
  rw [st2, st3] at st1
  linarith

end SpinorFieldDecay
end MonopoleEquations
