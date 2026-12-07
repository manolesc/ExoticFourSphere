import MonopoleEquations.SectionSpacesAndFibreAlgebras.IntegralJetNormSqProperties
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace FirstOrderOperatorEstimate

variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']

theorem contDiffOn_fderiv_apply_basisVector {χ : RealFourSpace → ℝ} (hχ : ContDiff ℝ ∞ χ) {e : Frame} {U : Set RealFourSpace} (he : ContDiffOn ℝ ∞ e U)
    (i : Fin 4) : ContDiffOn ℝ ∞ (fun x => fderiv ℝ χ x (e.basisVector i x)) U :=
  (hχ.fderiv_right infty_add_one_le).contDiffOn.clm_apply (contDiffOn_basisVector he i)

theorem directionalDeriv_smul {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {χ : RealFourSpace → ℝ} (hχ : ContDiff ℝ ∞ χ)
    {f : RealFourSpace → A} (hf : ContDiff ℝ ∞ f) (e : Frame) (i : Fin 4) (x : RealFourSpace) :
    e.directionalDeriv i (fun y => χ y • f y) x = χ x • e.directionalDeriv i f x + fderiv ℝ χ x (e.basisVector i x) • f x := by
  unfold Frame.directionalDeriv
  rw [show (fun y => χ y • f y) = χ • f from rfl,
    fderiv_smul (hχ.differentiable infty_ne_zero x) (hf.differentiable infty_ne_zero x)]
  simp

theorem integralJetNormSq_one_le_firstOrderOperator [Fact LocalJetEstimates] [Fact EllipticEstimateCompactSupport] {U : Set RealFourSpace} {e : Frame} {γ : Fin 4 → W →L[ℝ] W'}
    {b : RealFourSpace → W →L[ℝ] W'} (he : e.IsSmoothOn U) (hb : ContDiffOn ℝ ∞ b U)
    (hγ : ∀ i j v w, ⟪γ i v, γ j w⟫ + ⟪γ j v, γ i w⟫ = if i = j then 2 * ⟪v, w⟫ else 0)
    {K K' : Set RealFourSpace} (N : CompactNesting K K' U) :
    ∃ C, ∀ f : RealFourSpace → W, ContDiff ℝ ∞ f → integralJetNormSq K 1 f ≤ C * (integralJetNormSq K' 0 (firstOrderOperator e γ b f) + integralJetNormSq K' 0 f) := by
  obtain ⟨K'', hK'', hKK'', hK''K'⟩ := exists_compact_between N.isCompact_inner isOpen_interior N.subset_interior
  have hK''K : K'' ⊆ K' := hK''K'.trans interior_subset
  have hK''U : K'' ⊆ U := hK''K.trans N.subset_open
  have hKK : K ⊆ K'' := hKK''.trans interior_subset
  have hU := he.isOpen
  obtain ⟨χ, hχ, hχ1, hχ0⟩ := exists_contDiff_eq_one_nhdsSet_eq_zero_off N.isCompact_inner hKK''
  obtain ⟨C0, hC0⟩ := (Fact.out : EllipticEstimateCompactSupport) W W' K'' U e γ hK'' hK''U he hγ
  set B1 : RealFourSpace → W' →L[ℝ] W' := fun x => χ x • ContinuousLinearMap.id ℝ W' with hB1d
  set B2 : RealFourSpace → W →L[ℝ] W' := fun x => ∑ i, fderiv ℝ χ x (e.basisVector i x) • γ i - χ x • b x with hB2d
  set B3 : RealFourSpace → W →L[ℝ] W := fun x => χ x • ContinuousLinearMap.id ℝ W with hB3d
  have hB1 : ContDiffOn ℝ ∞ B1 U := hχ.contDiffOn.smul contDiffOn_const
  have hB2 : ContDiffOn ℝ ∞ B2 U :=
    (ContDiffOn.sum fun i _ => (contDiffOn_fderiv_apply_basisVector hχ he.contDiffOn i).smul contDiffOn_const).sub (hχ.contDiffOn.smul hb)
  have hB3 : ContDiffOn ℝ ∞ B3 U := hχ.contDiffOn.smul contDiffOn_const
  obtain ⟨C1, hC1⟩ := ((Fact.out : LocalJetEstimates) W' W' W' K'' U 0 hK'' hU hK''U).1 B1 hB1
  obtain ⟨C2, hC2⟩ := ((Fact.out : LocalJetEstimates) W W' W' K'' U 0 hK'' hU hK''U).1 B2 hB2
  obtain ⟨C3, hC3⟩ := ((Fact.out : LocalJetEstimates) W W W K'' U 0 hK'' hU hK''U).1 B3 hB3
  refine ⟨max C0 0 * (2 * max C1 0 + 2 * max C2 0 + max C3 0), fun f hf => ?_⟩
  set g : RealFourSpace → W := fun y => χ y • f y with hgd
  have hg : ContDiff ℝ ∞ g := hχ.smul hf
  have hgs : tsupport g ⊆ K'' := closure_minimal (fun x hx => by_contra fun h => hx (by simp [g, hχ0 x h]))
    hK''.isClosed
  have hPf : ContDiffOn ℝ ∞ (firstOrderOperator e γ b f) U := contDiffOn_firstOrderOperator hU he.contDiffOn γ hb hf
  have s1 : integralJetNormSq K 1 f ≤ integralJetNormSq K'' 1 g := by
    rw [integralJetNormSq_congr N.isCompact_inner (g := g) fun x hx => ?_]
    · exact integralJetNormSq_mono_set hK'' hKK (integrableOn_jetNormSq hK'' hg 1)
    · filter_upwards [hχ1.filter_mono (nhds_le_nhdsSet hx)] with y hy
      simp [g, hy]
  have s2 := hC0 g hg hgs
  have hpt : ∀ x ∈ K'', ‖∑ i, γ i (e.directionalDeriv i g x)‖ ^ 2 ≤
      (2 * max C1 0) * jetNormSq 0 (firstOrderOperator e γ b f) x + (2 * max C2 0) * jetNormSq 0 f x := by
    intro x hx
    have heq : ∑ i, γ i (e.directionalDeriv i g x) = B1 x (firstOrderOperator e γ b f x) + B2 x (f x) := by
      simp only [g, directionalDeriv_smul hχ hf, hB1d, hB2d, firstOrderOperator, map_add, map_smul, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.coe_sum',
        Finset.sum_apply, Finset.smul_sum, Finset.sum_add_distrib]
      abel
    have h1 := le_max_zero_mul_of_le_mul (hC1 (firstOrderOperator e γ b f) hPf x hx) (jetNormSq_nonneg _ _ _)
    have h2 := le_max_zero_mul_of_le_mul (hC2 f hf.contDiffOn x hx) (jetNormSq_nonneg _ _ _)
    simp only [jetNormSq_zero] at h1 h2 ⊢
    rw [heq]
    have := sq_le_two_mul_sq_add_of_le_add _ _ (norm_nonneg (B1 x (firstOrderOperator e γ b f x))) (norm_nonneg (B2 x (f x))) (norm_nonneg _)
      (norm_add_le _ _)
    linarith
  have s3 : (∫ x in K'', ‖∑ i, γ i (e.directionalDeriv i g x)‖ ^ 2) ≤
      (2 * max C1 0) * integralJetNormSq K'' 0 (firstOrderOperator e γ b f) + (2 * max C2 0) * integralJetNormSq K'' 0 f :=
    setIntegral_le_linear_combination hK'' _ _ (fun _ _ => by positivity) (integrableOn_jetNormSq_of_contDiffOn hK'' hU hK''U hPf 0) (integrableOn_jetNormSq hK'' hf 0) hpt
  have s4 : integralJetNormSq K'' 0 g ≤ max C3 0 * integralJetNormSq K'' 0 f := by
    refine (setIntegral_mono_of_nonneg hK'' (fun x _ => jetNormSq_nonneg 0 g x) ((integrableOn_jetNormSq hK'' hf 0).const_mul (max C3 0))
      fun x hx => ?_).trans_eq (integral_const_mul _ _)
    have h3 := le_max_zero_mul_of_le_mul (hC3 f hf.contDiffOn x hx) (jetNormSq_nonneg _ _ _)
    simp only [jetNormSq_zero] at h3 ⊢
    simpa [g, hB3d] using h3
  have X0 := integralJetNormSq_mono_set N.isCompact_outer hK''K (integrableOn_jetNormSq_of_contDiffOn N.isCompact_outer hU N.subset_open hPf 0)
  have Y0 := integralJetNormSq_mono_set N.isCompact_outer hK''K (integrableOn_jetNormSq N.isCompact_outer hf 0)
  have hI0 : 0 ≤ ∫ x in K'', ‖∑ i, γ i (e.directionalDeriv i g x)‖ ^ 2 :=
    setIntegral_nonneg hK''.isClosed.measurableSet fun _ _ => by positivity
  have hg0 := integralJetNormSq_nonneg hK'' 0 g
  have s2' := le_max_zero_mul_of_le_mul s2 (by positivity)
  have c0 : 0 ≤ max C0 0 := le_max_right _ _
  have c1 : 0 ≤ max C1 0 := le_max_right _ _
  have c2 : 0 ≤ max C2 0 := le_max_right _ _
  have c3 : 0 ≤ max C3 0 := le_max_right _ _
  calc integralJetNormSq K 1 f ≤ integralJetNormSq K'' 1 g := s1
    _ ≤ max C0 0 * ((∫ x in K'', ‖∑ i, γ i (e.directionalDeriv i g x)‖ ^ 2) + integralJetNormSq K'' 0 g) := s2'
    _ ≤ max C0 0 * ((2 * max C1 0) * integralJetNormSq K'' 0 (firstOrderOperator e γ b f) + (2 * max C2 0) * integralJetNormSq K'' 0 f +
        max C3 0 * integralJetNormSq K'' 0 f) := by gcongr
    _ ≤ max C0 0 * ((2 * max C1 0) * integralJetNormSq K' 0 (firstOrderOperator e γ b f) + (2 * max C2 0) * integralJetNormSq K' 0 f +
        max C3 0 * integralJetNormSq K' 0 f) := by gcongr
    _ ≤ _ := by
        have := integralJetNormSq_nonneg N.isCompact_outer 0 (firstOrderOperator e γ b f)
        have := integralJetNormSq_nonneg N.isCompact_outer 0 f
        have h5 : 2 * max C1 0 * integralJetNormSq K' 0 (firstOrderOperator e γ b f) + 2 * max C2 0 * integralJetNormSq K' 0 f + max C3 0 * integralJetNormSq K' 0 f ≤
            (2 * max C1 0 + 2 * max C2 0 + max C3 0) * (integralJetNormSq K' 0 (firstOrderOperator e γ b f) + integralJetNormSq K' 0 f) := by nlinarith
        calc _ ≤ max C0 0 * ((2 * max C1 0 + 2 * max C2 0 + max C3 0) * (integralJetNormSq K' 0 (firstOrderOperator e γ b f) + integralJetNormSq K' 0 f)) :=
              mul_le_mul_of_nonneg_left h5 c0
          _ = _ := by ring

end FirstOrderOperatorEstimate
end MonopoleEquations
