import MonopoleEquations.ExponentialDecay.SolutionHypotheses
open scoped ContDiff Topology
open Filter Metric
noncomputable section
namespace MonopoleEquations
namespace UniformIteratedDerivBounds
open PlanarFieldEquations

theorem derivAlongReal_shiftedPotentialIm_eq [hEF : Fact FieldEquationsCoordFormulas] {t₀ t' M Y S' τ : ℝ} {y : Fin 4 → ℝ} {u : ℂ → FieldSpace}
    (hu : SolutionHypotheses t₀ t' M Y S' τ y u) (hm : (cylinderMetric τ).IsSmoothPositiveOn Set.univ) (z : ℂ) (hz : z ∈ leftHalfPlane S') :
    derivAlongReal (shiftedPotentialIm τ y u) z = (Real.exp ((cylinderMetric τ).logConformalFactor z) * Real.exp ((cylinderMetric τ).logConformalFactor z)) •
      (scaledPolarizedMomentMap (doubletCouplings t₀ t') (spinorField u z) (spinorField u z) 1 - InfinitesimalGaugeAlgebra.bracket (secondFiberPotential u z) (firstFiberPotential u z)) := by
  have hU := isOpen_leftHalfPlane S'
  have hmS : (cylinderMetric τ).IsSmoothPositiveOn (leftHalfPlane S') := isSmoothPositiveOn_of_univ hm hU
  have hdiff : DifferentiableAt ℝ u z :=
    (hu.contDiffOn.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simpa using nle 1)
  have E := (hEF.out (cylinderMetric τ) (leftHalfPlane S') hmS (doubletCouplings t₀ t') u z hz hdiff).2.2.1
  obtain ⟨h0, hAt, -⟩ := hu.fieldEquations_eq_zero z hz
  rw [h0] at E
  have hdhAt : derivAlongImag (potentialRe (cylinderMetric τ) u) z = 0 := by
    have : potentialRe (cylinderMetric τ) u =ᶠ[𝓝 z] fun _ => 0 :=
      Filter.eventually_of_mem (hU.mem_nhds hz) fun x hx => (hu.fieldEquations_eq_zero x hx).2.1
    simp only [derivAlongImag, this.fderiv_eq]
    simp
  have hApAh : derivAlongReal (shiftedPotentialIm τ y u) z = derivAlongReal (potentialIm (cylinderMetric τ) u) z := by
    simp only [derivAlongReal]
    rw [show shiftedPotentialIm τ y u = fun w => potentialIm (cylinderMetric τ) u w + torusVector y from rfl, fderiv_add_const]
  have hF : curvatureReIm (cylinderMetric τ) u z = derivAlongReal (potentialIm (cylinderMetric τ) u) z := by
    simp [curvatureReIm, hdhAt, hAt]
  rw [hApAh, ← hF]
  have e2 : Real.exp (2 * (cylinderMetric τ).logConformalFactor z) = Real.exp ((cylinderMetric τ).logConformalFactor z) * Real.exp ((cylinderMetric τ).logConformalFactor z) := by
    rw [← Real.exp_add]; ring_nf
  rw [e2] at E
  have z0 : ((0 : EquationSpace).fst 1 : GaugeAlgebra) = 0 := by simp
  rw [z0, smul_zero] at E
  have := eq_neg_of_add_eq_zero_left E.symm
  rw [this, ← smul_neg, neg_sub]

theorem iteratedFDerivNorm_shiftedPotentialIm_le_exp [Fact MetricCoefficientsBounded] [Fact FieldEquationsCoordFormulas] (t₀ t' M Y s₁ μ : ℝ) (hs₁ : 0 ≤ s₁) (hμ : 0 < μ) (j : ℕ)
    (K₀ : ℝ) : ∃ C, ∀ τ y u, SolutionHypotheses t₀ t' M Y (s₁ + μ) τ y u →
      (∀ w : ℂ, w.re ≤ s₁ → IteratedFDerivBoundedOn j K₀ (firstFiberPotential u) {w} ∧ IteratedFDerivBoundedOn j K₀ (secondFiberPotential u) {w} ∧ IteratedFDerivBoundedOn j K₀ (spinorField u) {w}) →
      ∀ i ≤ j, ∀ w : ℂ, w.re ≤ s₁ → iteratedFDerivNorm i (shiftedPotentialIm τ y u) w ≤ C * Real.exp (2 * coneExponent τ * w.re) := by
  obtain ⟨K, hK⟩ := (Fact.out : MetricCoefficientsBounded).1 (s₁ + μ)
  set Ke : ℝ := ∑ i ∈ Finset.range (j + 1), |K i| with hKe
  have hKe0 : 0 ≤ Ke := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hKei : ∀ i ≤ j, K i ≤ Ke := fun i hi => (le_abs_self _).trans
    (Finset.single_le_sum (f := fun i => |K i|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega)))
  obtain ⟨Cb, hCb⟩ := exists_iteratedFDerivBoundedOn_comp_prod (fun p : GaugeAlgebra × GaugeAlgebra => p) contDiff_id j K₀
  have hGQ : ContDiff ℝ ∞ (fun p : (GaugeAlgebra × GaugeAlgebra) × MatterSpace => scaledPolarizedMomentMap (doubletCouplings t₀ t') p.2 p.2 1 - InfinitesimalGaugeAlgebra.bracket p.1.2 p.1.1) := by
    unfold scaledPolarizedMomentMap; fun_prop
  obtain ⟨CQ, hCQ⟩ := exists_iteratedFDerivBoundedOn_comp_prod _ hGQ j (max Cb K₀)
  set CQ' := max CQ 0 with hCQ'
  have hCQ'0 : 0 ≤ CQ' := le_max_right _ _
  set B : ℝ := 2 ^ j * (2 ^ j * Ke ^ 2) * CQ' with hB
  have hB0 : 0 ≤ B := by positivity
  have hI := fun i => exists_iteratedFDerivNorm_le_of_derivAlongReal s₁ (s₁ + μ) (4 / 3) hs₁ (by linarith) (by norm_num) i
  choose c hc using hI
  refine ⟨(∑ i ∈ Finset.range (j + 1), |c i|) * B, fun τ y u hu hf i hi w hw => ?_⟩
  obtain ⟨hmU, -, hexp⟩ := hK τ hu.parameter_mem_Icc
  have hU := isOpen_leftHalfPlane (s₁ + μ)
  have hσ : ContDiffOn ℝ ∞ (cylinderMetric τ).logConformalFactor (leftHalfPlane (s₁ + μ)) := hmU.contDiffOn_logConformalFactor.mono (Set.subset_univ _)
  have he : ContDiffOn ℝ ∞ (fun z => Real.exp ((cylinderMetric τ).logConformalFactor z)) (leftHalfPlane (s₁ + μ)) :=
    Real.contDiff_exp.comp_contDiffOn hσ
  have hκ : 4 / 3 ≤ 2 * coneExponent τ := by
    have := hu.parameter_mem_Icc.1
    simp only [coneExponent]
    linarith
  have hdt : ∀ k ≤ j, ∀ x : ℂ, x.re ≤ s₁ →
      iteratedFDerivNorm k (derivAlongReal (shiftedPotentialIm τ y u)) x ≤ B * Real.exp (2 * coneExponent τ * x.re) := by
    intro k hk x hx
    have hxU : x ∈ leftHalfPlane (s₁ + μ) := by simp only [leftHalfPlane, Set.mem_setOf_eq]; linarith
    obtain ⟨h1, h3, hp⟩ := hf x hx
    have hbb := hCb (firstFiberPotential u) (secondFiberPotential u) (leftHalfPlane (s₁ + μ)) x hU hxU (contDiffOn_firstFiberPotential hu.contDiffOn) (contDiffOn_secondFiberPotential hu.contDiffOn) h1 h3
    beta_reduce at hbb
    have hbb' : IteratedFDerivBoundedOn j (max Cb K₀) (fun z => (firstFiberPotential u z, secondFiberPotential u z)) {x} := iteratedFDerivBoundedOn_mono hbb le_rfl (le_max_left _ _)
    have hp' : IteratedFDerivBoundedOn j (max Cb K₀) (spinorField u) {x} := iteratedFDerivBoundedOn_mono hp le_rfl (le_max_right _ _)
    have hQ := hCQ (fun z => (firstFiberPotential u z, secondFiberPotential u z)) (spinorField u) (leftHalfPlane (s₁ + μ)) x hU hxU
      ((contDiffOn_firstFiberPotential hu.contDiffOn).prodMk (contDiffOn_secondFiberPotential hu.contDiffOn)) (contDiffOn_spinorField hu.contDiffOn) hbb' hp'
    beta_reduce at hQ
    have hQs := hGQ.comp_contDiffOn (((contDiffOn_firstFiberPotential hu.contDiffOn).prodMk (contDiffOn_secondFiberPotential hu.contDiffOn)).prodMk (contDiffOn_spinorField hu.contDiffOn))
    simp only [Function.comp_def] at hQs
    rw [iteratedFDerivNorm, iteratedFDeriv_congr_of_isOpen hU (fun z hz => derivAlongReal_shiftedPotentialIm_eq hu hmU z hz) hxU k,
      ← iteratedFDerivWithin_of_isOpen k hU hxU]
    refine (norm_iteratedFDerivWithin_smul_le (he.mul he) hQs hU.uniqueDiffOn hxU (natCast_le_top k)).trans ?_
    set E := Real.exp (coneExponent τ * x.re) with hEdef
    have hE0 : 0 ≤ E := (Real.exp_pos _).le
    have hee : E * E = Real.exp (2 * coneExponent τ * x.re) := by rw [hEdef, ← Real.exp_add]; ring_nf
    have he1 : ∀ r ≤ j, 0 ≤ ‖iteratedFDerivWithin ℝ r (fun z => Real.exp ((cylinderMetric τ).logConformalFactor z)) (leftHalfPlane (s₁ + μ)) x‖ ∧
        ‖iteratedFDerivWithin ℝ r (fun z => Real.exp ((cylinderMetric τ).logConformalFactor z)) (leftHalfPlane (s₁ + μ)) x‖ ≤ Ke * E := by
      intro r hr
      rw [iteratedFDerivWithin_of_isOpen r hU hxU]
      exact ⟨norm_nonneg _, (hexp r x (by linarith)).trans
        (mul_le_mul_of_nonneg_right (hKei r hr) hE0)⟩
    have hE2 : ∀ l ≤ k, 0 ≤ ‖iteratedFDerivWithin ℝ l
        (fun z => Real.exp ((cylinderMetric τ).logConformalFactor z) * Real.exp ((cylinderMetric τ).logConformalFactor z)) (leftHalfPlane (s₁ + μ)) x‖ ∧
        ‖iteratedFDerivWithin ℝ l (fun z => Real.exp ((cylinderMetric τ).logConformalFactor z) * Real.exp ((cylinderMetric τ).logConformalFactor z))
          (leftHalfPlane (s₁ + μ)) x‖ ≤ 2 ^ j * (Ke * E) * (Ke * E) := by
      intro l hl
      refine ⟨norm_nonneg _, ?_⟩
      refine (norm_iteratedFDerivWithin_mul_le he he hU.uniqueDiffOn hxU (natCast_le_top l)).trans ?_
      refine (sum_choose_mul_le_two_pow_mul l _ _ (Ke * E) (Ke * E) (fun r hr => he1 r (by omega))
        (fun r hr => he1 r (by omega))).trans ?_
      have : (2 : ℝ) ^ l ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) (by omega)
      have : 0 ≤ (Ke * E) * (Ke * E) := by positivity
      nlinarith
    have hQ2 : ∀ l ≤ k, 0 ≤ ‖iteratedFDerivWithin ℝ l
        (fun z => scaledPolarizedMomentMap (doubletCouplings t₀ t') (spinorField u z) (spinorField u z) 1 - InfinitesimalGaugeAlgebra.bracket (secondFiberPotential u z) (firstFiberPotential u z)) (leftHalfPlane (s₁ + μ)) x‖ ∧
        ‖iteratedFDerivWithin ℝ l
        (fun z => scaledPolarizedMomentMap (doubletCouplings t₀ t') (spinorField u z) (spinorField u z) 1 - InfinitesimalGaugeAlgebra.bracket (secondFiberPotential u z) (firstFiberPotential u z)) (leftHalfPlane (s₁ + μ)) x‖ ≤ CQ' := by
      intro l hl
      rw [iteratedFDerivWithin_of_isOpen l hU hxU]
      exact ⟨norm_nonneg _, (hQ l (by omega) x rfl).trans (le_max_left _ _)⟩
    refine (sum_choose_mul_le_two_pow_mul k _ _ _ _ hE2 hQ2).trans ?_
    have : (2 : ℝ) ^ k ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hk
    calc (2 : ℝ) ^ k * (2 ^ j * (Ke * E) * (Ke * E)) * CQ'
        ≤ 2 ^ j * (2 ^ j * (Ke * E) * (Ke * E)) * CQ' := by gcongr
      _ = B * Real.exp (2 * coneExponent τ * x.re) := by rw [hB, ← hee]; ring
  have hApS : ContDiffOn ℝ ∞ (shiftedPotentialIm τ y u) (leftHalfPlane (s₁ + μ)) := (contDiffOn_potentialIm hσ hu.contDiffOn).add contDiffOn_const
  obtain ⟨C', hC'⟩ := hu.exists_cylinder_decay_bound
  have h := hc i GaugeAlgebra (shiftedPotentialIm τ y u) (2 * coneExponent τ) B C' hκ hB0 hApS hC' (fun k hk => hdt k (hk.trans hi)) w hw
  refine h.trans ?_
  have hci : c i ≤ ∑ i ∈ Finset.range (j + 1), |c i| := (le_abs_self _).trans
    (Finset.single_le_sum (f := fun i => |c i|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega)))
  have : 0 ≤ Real.exp (2 * coneExponent τ * w.re) := (Real.exp_pos _).le
  gcongr

end UniformIteratedDerivBounds
end MonopoleEquations
