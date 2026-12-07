import MonopoleEquations.RadialAndCylinderGauges.IntertwiningCoefficient
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Filter Metric
noncomputable section
namespace MonopoleEquations
namespace IntertwiningCoefficient
open PlanarFieldEquations

section
variable [Fact ScaledDerivBigOCalculus] {A A' A'' : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup A'] [NormedSpace ℝ A'] [FiniteDimensional ℝ A']
  [NormedAddCommGroup A''] [NormedSpace ℝ A''] [FiniteDimensional ℝ A''] {ρ : ℝ}

theorem scaledDerivBigONearOrigin_clm_apply (hρ : 0 < ρ) {a : ℝ} {f : ℂ → A} (hf : ScaledDerivBigONearOrigin a ρ f) (L : A →L[ℝ] A') :
    ScaledDerivBigONearOrigin a ρ fun z => L (f z) :=
  (((Fact.out : ScaledDerivBigOCalculus) A A' A' ρ hρ).1 a a f hf).2.2.2.2.2.2.1 L
theorem scaledDerivBigONearOrigin_add (hρ : 0 < ρ) {a : ℝ} {f g : ℂ → A} (hf : ScaledDerivBigONearOrigin a ρ f) (hg : ScaledDerivBigONearOrigin a ρ g) :
    ScaledDerivBigONearOrigin a ρ fun z => f z + g z :=
  (((Fact.out : ScaledDerivBigOCalculus) A A A ρ hρ).1 a a f hf).2.2.2.2.2.1 g hg
theorem scaledDerivBigONearOrigin_congr_of_eqOn (hρ : 0 < ρ) {a : ℝ} {f g : ℂ → A} (hf : ScaledDerivBigONearOrigin a ρ f) (h : Set.EqOn f g (puncturedDisc (2 * ρ))) :
    ScaledDerivBigONearOrigin a ρ g :=
  (((Fact.out : ScaledDerivBigOCalculus) A A A ρ hρ).1 a a f hf).2.2.2.2.1 g h
theorem scaledDerivBigONearOrigin_bilin_apply (hρ : 0 < ρ) {a a' : ℝ} {f : ℂ → A} {g : ℂ → A'} (hf : ScaledDerivBigONearOrigin a ρ f) (hg : ScaledDerivBigONearOrigin a' ρ g)
    (L : A →L[ℝ] A' →L[ℝ] A'') : ScaledDerivBigONearOrigin (a + a') ρ fun z => L (f z) (g z) :=
  (((Fact.out : ScaledDerivBigOCalculus) A A' A'' ρ hρ).1 a a' f hf).2.2.2.2.2.2.2.1 L g hg
theorem scaledDerivBigONearOrigin_prodMk (hρ : 0 < ρ) {a : ℝ} {f : ℂ → A} {g : ℂ → A'} (hf : ScaledDerivBigONearOrigin a ρ f) (hg : ScaledDerivBigONearOrigin a ρ g) :
    ScaledDerivBigONearOrigin a ρ fun z => (f z, g z) :=
  (((Fact.out : ScaledDerivBigOCalculus) A A' A' ρ hρ).1 a a f hf).2.2.2.2.2.2.2.2.1 g hg
theorem exists_scaledDerivBoundNearOrigin_of_bigO (hρ : 0 < ρ) {a : ℝ} {f : ℂ → A} (hf : ScaledDerivBigONearOrigin a ρ f) (hs : ContDiffOn ℝ ∞ f puncturedPlane) :
    ∀ j, ∃ C, ScaledDerivBoundNearOrigin a j C f :=
  (((Fact.out : ScaledDerivBigOCalculus) A A A ρ hρ).1 a a f hf).2.2.2.2.2.2.2.2.2.2 hs
theorem scaledDerivBigONearOrigin_norm_rpow (hρ : 0 < ρ) (b : ℝ) : ScaledDerivBigONearOrigin b ρ fun z : ℂ => ‖z‖ ^ b :=
  ((Fact.out : ScaledDerivBigOCalculus) ℝ ℝ ℝ ρ hρ).2.2.2.2.1 b
end

theorem scaledDerivBigONearOrigin_of_exponent_eq {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {a b ρ : ℝ} {f : ℂ → A}
    (hf : ScaledDerivBigONearOrigin a ρ f) (h : a = b) : ScaledDerivBigONearOrigin b ρ f := h ▸ hf

theorem scaledDerivBoundNearOrigin_mono_const {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {a C C' : ℝ} {j : ℕ} {f : ℂ → A}
    (h : ScaledDerivBoundNearOrigin a j C f) (hC : C ≤ C') : ScaledDerivBoundNearOrigin a j C' f := fun z hz h1 =>
  (h z hz h1).trans (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (norm_nonneg _) _))

theorem contDiffOn_scaledCovariantDeriv (y : Fin 4 → ℝ) {g : ℂ → AmbientAlgebra} (hg : ContDiffOn ℝ ∞ g puncturedPlane) : ContDiffOn ℝ ∞ (scaledCovariantDeriv y g) puncturedPlane := by
  have hn : ContDiffOn ℝ ∞ (fun z : ℂ => ‖z‖) puncturedPlane := fun z hz =>
    (contDiffAt_norm ℝ (show z ≠ 0 from hz)).contDiffWithinAt
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ g) puncturedPlane := hg.fderiv_of_isOpen isOpen_compl_singleton (by simp)
  have hd1 : ContDiffOn ℝ ∞ (fun z => fderiv ℝ g z 1) puncturedPlane := hd.clm_apply contDiffOn_const
  have hdI : ContDiffOn ℝ ∞ (fun z => fderiv ℝ g z Complex.I) puncturedPlane := hd.clm_apply contDiffOn_const
  have hnz : ∀ z ∈ puncturedPlane, ‖z‖ ≠ 0 := fun z hz => norm_ne_zero_iff.mpr hz
  have hi : ContDiffOn ℝ ∞ (fun z : ℂ => z.im / ‖z‖) puncturedPlane :=
    Complex.imCLM.contDiff.contDiffOn.div hn hnz
  have hr : ContDiffOn ℝ ∞ (fun z : ℂ => z.re / ‖z‖) puncturedPlane :=
    Complex.reCLM.contDiff.contDiffOn.div hn hnz
  have hc : ContDiffOn ℝ ∞ (fun z => InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y) * g z - g z * InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y)) puncturedPlane :=
    (contDiffOn_const.mul hg).sub (hg.mul contDiffOn_const)
  exact ((hn.smul hd1).add (hi.smul hc)).prodMk ((hn.smul hdI).sub (hr.smul hc))

theorem scaledCovariantDeriv_eq_of_derivAlong (y : Fin 4 → ℝ) {g : ℂ → AmbientAlgebra} {A A' H H' : AmbientAlgebra} {z : ℂ} (hz : z ≠ 0)
    (hdt : derivAlongReal g z = g z * A - A' * g z) (hdh : derivAlongImag g z = g z * H - H' * g z) :
    scaledCovariantDeriv y g z = (‖z‖ • (g z * (A - (z.im / ‖z‖ ^ 2) • InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y)) -
        (A' - (z.im / ‖z‖ ^ 2) • InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y)) * g z),
      ‖z‖ • (g z * (H + (z.re / ‖z‖ ^ 2) • InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y)) -
        (H' + (z.re / ‖z‖ ^ 2) • InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y)) * g z)) := by
  have hr : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hs1 : ‖z‖ * (z.im / ‖z‖ ^ 2) = z.im / ‖z‖ := by field_simp
  have hs2 : ‖z‖ * (z.re / ‖z‖ ^ 2) = z.re / ‖z‖ := by field_simp
  show (‖z‖ • derivAlongReal g z + (z.im / ‖z‖) • _, ‖z‖ • derivAlongImag g z - (z.re / ‖z‖) • _) = _
  rw [hdt, hdh]
  refine Prod.ext ?_ ?_
  · simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub, smul_smul, hs1]
    abel
  · simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_sub, smul_add,
      smul_smul, hs2]
    abel

theorem mulLeftBilin_apply (x y : AmbientAlgebra) : mulLeftBilin x y = x * y := rfl
theorem neg_mulLeftBilin_apply (x y : AmbientAlgebra) : (-mulLeftBilin) x y = -(x * y) := rfl

theorem norm_le_one_of_mem_unitary [Fact ActionKernelProperties] {g : AmbientAlgebra} (hg : g ∈ unitary AmbientAlgebra) : ‖g‖ ≤ 1 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hn, -⟩ := (Fact.out : ActionKernelProperties)
  exact hn g hg

theorem exists_scaledDerivBoundNearOrigin_of_gaugeAction_eq [Fact ScaledDerivBigOCalculus] [Fact LinearFirstOrderSystemExtension] [Fact GaugeActionCoordFormulas] [Fact WeightedVariationCharacterization] [Fact ActionKernelProperties] {τ : ℝ}
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) {y : Fin 4 → ℝ} {c c' : ℂ → FieldSpace} {g : ℂ → AmbientAlgebra} (hc : WeightedConfiguration τ y c)
    (hc' : WeightedConfiguration τ y c') (hg : IsSmoothUnitaryGauge puncturedPlane g) (hcc : ∀ z ∈ puncturedPlane, c' z = planarGaugeAction (warpedMetric τ) g c z) :
    ∀ j, ∃ C, ScaledDerivBoundNearOrigin (1 / 10) j C (scaledCovariantDeriv y g) ∧ ScaledDerivBoundNearOrigin 0 j C g := by
  obtain ⟨hcs, -, -, -, -, -, -, hAt, hHt, hAy, hHy, -⟩ := ((Fact.out : WeightedVariationCharacterization) τ hτ).2.2 y c hc
  obtain ⟨-, -, -, -, -, -, -, hAt', hHt', hAy', hHy', -⟩ := ((Fact.out : WeightedVariationCharacterization) τ hτ).2.2 y c' hc'
  have hρ : (0 : ℝ) < 1 / 4 := by norm_num
  have hsub : puncturedDisc (2 * (1 / 4 : ℝ)) ⊆ puncturedPlane := fun z hz => hz.2
  have FE := (Fact.out : LinearFirstOrderSystemExtension) AmbientAlgebra (1 / 4) g (intertwiningCoeff (potentialRe (warpedMetric τ) c) (potentialRe (warpedMetric τ) c'))
    (intertwiningCoeff (potentialIm (warpedMetric τ) c) (potentialIm (warpedMetric τ) c')) hρ (hg.contDiffOn.mono hsub) ⟨1, fun z hz => norm_le_one_of_mem_unitary (hg.mem_unitary z (hsub hz))⟩
    (fun z hz => derivAlong_eq_intertwiningCoeff_of_gaugeAction hτ hg hcs hcc (hsub hz))
  have hg0 : ScaledDerivBigONearOrigin 0 (1 / 4) g := FE.1 (scaledDerivBigONearOrigin_add hρ (scaledDerivBigONearOrigin_clm_apply hρ hAt _) (scaledDerivBigONearOrigin_clm_apply hρ hAt' _))
    (scaledDerivBigONearOrigin_add hρ (scaledDerivBigONearOrigin_clm_apply hρ hHt _) (scaledDerivBigONearOrigin_clm_apply hρ hHt' _))
  have ha := scaledDerivBigONearOrigin_clm_apply hρ hAy InfinitesimalGaugeAlgebra.toGaugeAlgebra
  have ha' := scaledDerivBigONearOrigin_clm_apply hρ hAy' InfinitesimalGaugeAlgebra.toGaugeAlgebra
  have hb := scaledDerivBigONearOrigin_clm_apply hρ hHy InfinitesimalGaugeAlgebra.toGaugeAlgebra
  have hb' := scaledDerivBigONearOrigin_clm_apply hρ hHy' InfinitesimalGaugeAlgebra.toGaugeAlgebra
  have X1 := scaledDerivBigONearOrigin_add hρ (scaledDerivBigONearOrigin_of_exponent_eq (scaledDerivBigONearOrigin_bilin_apply hρ hg0 ha mulLeftBilin) (zero_add _)) (scaledDerivBigONearOrigin_of_exponent_eq (scaledDerivBigONearOrigin_bilin_apply hρ ha' hg0 (-mulLeftBilin)) (add_zero _))
  have X2 := scaledDerivBigONearOrigin_add hρ (scaledDerivBigONearOrigin_of_exponent_eq (scaledDerivBigONearOrigin_bilin_apply hρ hg0 hb mulLeftBilin) (zero_add _)) (scaledDerivBigONearOrigin_of_exponent_eq (scaledDerivBigONearOrigin_bilin_apply hρ hb' hg0 (-mulLeftBilin)) (add_zero _))
  have N1 := scaledDerivBigONearOrigin_of_exponent_eq (scaledDerivBigONearOrigin_bilin_apply hρ (scaledDerivBigONearOrigin_norm_rpow hρ 1) X1 (ContinuousLinearMap.lsmul ℝ ℝ))
    (by norm_num : (1 : ℝ) + -(9 / 10) = 1 / 10)
  have N2 := scaledDerivBigONearOrigin_of_exponent_eq (scaledDerivBigONearOrigin_bilin_apply hρ (scaledDerivBigONearOrigin_norm_rpow hρ 1) X2 (ContinuousLinearMap.lsmul ℝ ℝ))
    (by norm_num : (1 : ℝ) + -(9 / 10) = 1 / 10)
  have hN : ScaledDerivBigONearOrigin (1 / 10) (1 / 4) (scaledCovariantDeriv y g) := by
    refine scaledDerivBigONearOrigin_congr_of_eqOn hρ (scaledDerivBigONearOrigin_prodMk hρ N1 N2) (fun z hz => ?_)
    have hz0 : z ≠ 0 := hz.2
    have ho := derivAlong_eq_intertwiningCoeff_of_gaugeAction hτ hg hcs hcc (hsub hz)
    rw [intertwiningCoeff_apply, intertwiningCoeff_apply] at ho
    show _ = scaledCovariantDeriv y g z
    rw [scaledCovariantDeriv_eq_of_derivAlong y hz0 ho.1 ho.2]
    simp only [mulLeftBilin_apply, neg_mulLeftBilin_apply, Real.rpow_one, ContinuousLinearMap.lsmul_apply]
    simp only [map_add, map_smul, map_neg, sub_eq_add_neg]
  have T1 := exists_scaledDerivBoundNearOrigin_of_bigO hρ hN (contDiffOn_scaledCovariantDeriv y hg.contDiffOn)
  have T2 := exists_scaledDerivBoundNearOrigin_of_bigO hρ hg0 hg.contDiffOn
  intro j
  obtain ⟨C1, h1⟩ := T1 j
  obtain ⟨C2, h2⟩ := T2 j
  exact ⟨max C1 C2, scaledDerivBoundNearOrigin_mono_const h1 (le_max_left _ _), scaledDerivBoundNearOrigin_mono_const h2 (le_max_right _ _)⟩

end IntertwiningCoefficient
end MonopoleEquations
