import MonopoleEquations.SectionSpacesAndFibreAlgebras.ParametricIntervalIntegralSmoothness
import MonopoleEquations.SectionSpacesAndFibreAlgebras.BilinearJetNormEstimates
import MonopoleEquations.SectionSpacesAndFibreAlgebras.SmoothCompositionAndRealizationProperties
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace SuperpositionOperatorContinuity

section
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {W' : Type} [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']

theorem exists_contDiffOn_sub_eq_smul {U : Set RealFourSpace} (hU : IsOpen U) {n : ℝ × RealFourSpace × W → W'}
    (hn : ContDiffOn ℝ ∞ n (univ ×ˢ U ×ˢ univ)) :
    ∃ G : (ℝ × ℝ × ℝ) × RealFourSpace × W × W → W', ContDiffOn ℝ ∞ G (univ ×ˢ U ×ˢ univ) ∧
      ∀ t τ s, ∀ x ∈ U, ∀ v w, n (t + s * τ, x, v + s • w) - n (t, x, v) = s • G ((t, τ, s), x, v, w) := by
  have hO : IsOpen (univ ×ˢ U ×ˢ univ : Set (ℝ × RealFourSpace × W)) := isOpen_univ.prod (hU.prod isOpen_univ)
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ n) (univ ×ˢ U ×ˢ univ) := hn.fderiv_of_isOpen hO (by simp)
  let F : ℝ × ((ℝ × ℝ × ℝ) × RealFourSpace × W × W) → W' := fun z =>
    fderiv ℝ n (z.2.1.1 + (z.1 * z.2.1.2.2) * z.2.1.2.1, z.2.2.1, z.2.2.2.1 + (z.1 * z.2.1.2.2) • z.2.2.2.2)
      (z.2.1.2.1, 0, z.2.2.2.2)
  have hO2 : IsOpen (univ ×ˢ U ×ˢ univ : Set ((ℝ × ℝ × ℝ) × RealFourSpace × W × W)) :=
    isOpen_univ.prod (hU.prod isOpen_univ)
  have hF : ContDiffOn ℝ ∞ F (univ ×ˢ (univ ×ˢ U ×ˢ univ)) := by
    refine ContDiffOn.clm_apply (hd.comp (ContDiff.contDiffOn (by fun_prop)) ?_)
      (ContDiff.contDiffOn (by fun_prop))
    intro z hz
    exact ⟨trivial, hz.2.2.1, trivial⟩
  refine ⟨fun y => ∫ θ in (0:ℝ)..1, F (θ, y), contDiffOn_intervalIntegral (isOpen_univ.prod hO2) hO2 hF
    (fun z hz => ⟨trivial, hz.2⟩), fun t τ s x hx v w => ?_⟩
  have hder : ∀ θ : ℝ, HasDerivAt (fun θ : ℝ => n (t + (θ * s) * τ, x, v + (θ * s) • w))
      (s • F (θ, ((t, τ, s), x, v, w))) θ := by
    intro θ
    have h0 : HasDerivAt (fun θ : ℝ => θ * s) s θ := by simpa using (hasDerivAt_id θ).mul_const s
    have h1 : HasDerivAt (fun θ : ℝ => ((t + (θ * s) * τ, x, v + (θ * s) • w) : ℝ × RealFourSpace × W))
        (s • (τ, 0, w)) θ := by
      have := ((h0.mul_const τ).const_add t).prodMk ((hasDerivAt_const θ x).prodMk
        ((h0.smul_const w).const_add v))
      simpa using this
    have h2 : DifferentiableAt ℝ n (t + (θ * s) * τ, x, v + (θ * s) • w) :=
      (hn.contDiffAt (hO.mem_nhds ⟨trivial, hx, trivial⟩)).differentiableAt (by simp)
    have := h2.hasFDerivAt.comp_hasDerivAt θ h1
    rw [map_smul] at this
    exact this
  have hc : Continuous fun θ : ℝ => F (θ, ((t, τ, s), x, v, w)) :=
    hF.continuousOn.comp_continuous (by fun_prop) fun θ => ⟨trivial, trivial, hx, trivial⟩
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun θ _ => hder θ)
    ((hc.const_smul s).intervalIntegrable _ _)
  rw [intervalIntegral.integral_smul] at this
  rw [this]; simp

theorem jetNormSq_of_eq_smul {U : Set RealFourSpace} (hU : IsOpen U) {g h : RealFourSpace → W} (hg : ContDiffOn ℝ ∞ g U) (s : ℝ)
    (hh : ∀ x ∈ U, h x = s • g x) (k : ℕ) {x : RealFourSpace} (hx : x ∈ U) : jetNormSq k h x = s ^ 2 * jetNormSq k g x := by
  have heq : h =ᶠ[𝓝 x] s • g := Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy => hh y hy
  simp only [jetNormSq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(heq.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_const_smul_apply
    ((hg.contDiffAt (hU.mem_nhds hx)).of_le (by exact_mod_cast le_top)), norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs]

theorem integralJetNormSq_of_eq_smul {K U : Set RealFourSpace} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) {g h : RealFourSpace → W}
    (hg : ContDiffOn ℝ ∞ g U) (s : ℝ) (hh : ∀ x ∈ U, h x = s • g x) (k : ℕ) :
    integralJetNormSq K k h = s ^ 2 * integralJetNormSq K k g := by
  unfold integralJetNormSq
  rw [← integral_const_mul]
  exact setIntegral_congr_fun hK.measurableSet fun x hx => jetNormSq_of_eq_smul hU hg s hh k (hKU hx)

theorem exists_integralJetNormSq_clm_comp_le (hJ : LocalJetEstimates) {K U : Set RealFourSpace} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (L : W →L[ℝ] W') (k : ℕ) : ∃ C, 0 ≤ C ∧ ∀ f : RealFourSpace → W, ContDiffOn ℝ ∞ f U →
      integralJetNormSq K k (fun y => L (f y)) ≤ C * integralJetNormSq K k f := by
  obtain ⟨C, hC⟩ := (hJ W W' W K U k hK hU hKU).1 (fun _ => L) contDiffOn_const
  refine ⟨|C|, abs_nonneg _, fun f hf => ?_⟩
  unfold integralJetNormSq
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun x => BilinearOperatorBounds.jetNormSq_nonneg _ _ _)
    (((BilinearOperatorBounds.continuousOn_jetNormSq hJ hK hU hKU k hf).integrableOn_compact hK).const_mul _) ?_
  exact ae_restrict_of_forall_mem hK.measurableSet fun x hx => (hC f hf x hx).trans
    (mul_le_mul_of_nonneg_right (le_abs_self _) (BilinearOperatorBounds.jetNormSq_nonneg _ _ _))

theorem exists_integralJetNormSq_prod_le (hJ : LocalJetEstimates) {K U : Set RealFourSpace} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (k : ℕ) : ∃ C, 0 ≤ C ∧ ∀ f g : RealFourSpace → W, ContDiffOn ℝ ∞ f U → ContDiffOn ℝ ∞ g U →
      integralJetNormSq K k (fun y => (WithLp.toLp 2 (f y, g y) : WithLp 2 (W × W))) ≤ C * (integralJetNormSq K k f + integralJetNormSq K k g) := by
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ W W).symm.toContinuousLinearMap
  let L1 : W →L[ℝ] WithLp 2 (W × W) := e ∘L ContinuousLinearMap.inl ℝ W W
  let L2 : W →L[ℝ] WithLp 2 (W × W) := e ∘L ContinuousLinearMap.inr ℝ W W
  obtain ⟨C1, h10, h1⟩ := exists_integralJetNormSq_clm_comp_le hJ hK hU hKU L1 k
  obtain ⟨C2, h20, h2⟩ := exists_integralJetNormSq_clm_comp_le hJ hK hU hKU L2 k
  refine ⟨2 * (C1 + C2), by positivity, fun f g hf hg => ?_⟩
  have he : (fun y => (WithLp.toLp 2 (f y, g y) : WithLp 2 (W × W))) =
      (fun y => L1 (f y)) + fun y => L2 (g y) := by
    funext y
    simp [L1, L2, e, ← WithLp.toLp_add]
  have h3 := ((hJ (WithLp 2 (W × W)) W W K U k hK hU hKU).2.2.2.2 (fun y => L1 (f y))
    (fun y => L2 (g y)) (L1.contDiff.comp_contDiffOn hf) (L2.contDiff.comp_contDiffOn hg)).2.2.1
  rw [he]
  have a := h1 f hf
  have b := h2 g hg
  have c := BilinearOperatorBounds.integralJetNormSq_nonneg K k f
  have d := BilinearOperatorBounds.integralJetNormSq_nonneg K k g
  nlinarith [mul_nonneg h10 d, mul_nonneg h20 c]

theorem exists_integralJetNormSq_comp_sub_le_sq (hN : SmoothCompositionNormBound) (hJ : LocalJetEstimates) {K K' U : Set RealFourSpace} (hK : CompactNesting K K' U)
    {n : ℝ × RealFourSpace × W → W'} (hn : ContDiffOn ℝ ∞ n (univ ×ˢ U ×ˢ univ)) {m : ℕ} (hm : 8 ≤ m) (R : ℝ) :
    ∃ C, ∀ t τ s : ℝ, |t| ≤ R → |τ| ≤ R → |s| ≤ R → ∀ (f g : RealFourSpace → W) (h : RealFourSpace → W'),
      ContDiffOn ℝ ∞ f U → ContDiffOn ℝ ∞ g U → integralJetNormSq K' m f ≤ R → integralJetNormSq K' m g ≤ R →
      (∀ x ∈ U, h x = n (t + s * τ, x, f x + s • g x) - n (t, x, f x)) → integralJetNormSq K m h ≤ C * s ^ 2 := by
  obtain ⟨G, hG, hGe⟩ := exists_contDiffOn_sub_eq_smul hK.isOpen hn
  obtain ⟨C1, h10, h1⟩ := exists_integralJetNormSq_prod_le (W := W) hJ hK.isCompact_outer hK.isOpen hK.subset_open m
  let G' : EuclideanSpace ℝ (Fin 3) × RealFourSpace × WithLp 2 (W × W) → W' := fun z =>
    G ((z.1 0, z.1 1, z.1 2), z.2.1, (WithLp.prodContinuousLinearEquiv 2 ℝ W W) z.2.2)
  have hG' : ContDiffOn ℝ ∞ G' (univ ×ˢ U ×ˢ univ) := by
    refine hG.comp (ContDiff.contDiffOn ?_) fun z hz => ⟨trivial, hz.2.1, trivial⟩
    fun_prop
  let c : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun p => WithLp.toLp 2 ![p.1, p.2.1, p.2.2]
  have hc : Continuous c := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
    fin_cases i <;> simp <;> fun_prop)
  have hT : IsCompact (c '' (Icc (-R) R ×ˢ Icc (-R) R ×ˢ Icc (-R) R)) :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image hc
  obtain ⟨C, hC⟩ := hN (WithLp 2 (W × W)) W' (EuclideanSpace ℝ (Fin 3)) K K' U G' _ m
    (C1 * (R + R)) hK hG' hT hm
  refine ⟨C, fun t τ s ht hτ hs f g h hf hg hfR hgR hh => ?_⟩
  have hp : ContDiffOn ℝ ∞ (fun y => (WithLp.toLp 2 (f y, g y) : WithLp 2 (W × W))) U :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ W W).symm.contDiff.comp_contDiffOn (hf.prodMk hg)
  have hb := hC (c (t, τ, s)) ⟨(t, τ, s), ⟨abs_le.1 ht, abs_le.1 hτ, abs_le.1 hs⟩, rfl⟩ _ hp
    ((h1 f g hf hg).trans (mul_le_mul_of_nonneg_left (add_le_add hfR hgR) h10))
  have hKU : K ⊆ U := hK.subset_interior.trans (interior_subset.trans hK.subset_open)
  have hs' : ContDiffOn ℝ ∞ (fun x => G' (c (t, τ, s), x, WithLp.toLp 2 (f x, g x))) U :=
    hG'.comp (contDiffOn_const.prodMk (contDiffOn_id.prodMk hp)) fun x hx => ⟨trivial, hx, trivial⟩
  rw [integralJetNormSq_of_eq_smul hK.isCompact_inner hK.isOpen hKU hs' s (fun x hx => by rw [hh x hx, hGe t τ s x hx]; rfl) m, mul_comm]
  exact mul_le_mul_of_nonneg_right hb (sq_nonneg s)
end
end SuperpositionOperatorContinuity
end MonopoleEquations
