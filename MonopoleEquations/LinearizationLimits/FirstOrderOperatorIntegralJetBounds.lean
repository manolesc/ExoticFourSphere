import MonopoleEquations.LinearizationLimits.FirstOrderOperatorPointwiseJetBounds
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace FirstOrderOperatorJetEstimates

variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] {V : Set RealFourSpace} {γ : Fin 4 → W →L[ℝ] W'}
  [FiniteDimensional ℝ W] [FiniteDimensional ℝ W']

theorem exists_integralJetNormSq_succ_le_of_near [Fact InteriorEllipticEstimate] {e' : Frame} {b' : RealFourSpace → W →L[ℝ] W'} (he' : e'.IsSmoothOn V)
    (hb' : ContDiffOn ℝ ∞ b' V)
    (hγ : ∀ i j v w, ⟪γ i v, γ j w⟫ + ⟪γ j v, γ i w⟫ = if i = j then 2 * ⟪v, w⟫ else 0)
    {K K' : Set RealFourSpace} (N : CompactNesting K K' V) (k : ℕ) : ∃ δ > 0, ∃ C, 0 ≤ C ∧
      ∀ (e : Frame) (b : RealFourSpace → W →L[ℝ] W') (g : RealFourSpace → W), ContDiffOn ℝ ∞ e V → ContDiffOn ℝ ∞ b V →
      ContDiffOn ℝ ∞ g V → (∀ y ∈ K', jetNormSq k (e' - e) y ≤ δ ∧ jetNormSq k (b' - b) y ≤ δ) →
      integralJetNormSq K (k + 1) g ≤ C * (integralJetNormSq K' k (firstOrderOperatorWithPotential e γ b g) + integralJetNormSq K' k g) := by
  obtain ⟨K1, N1, N2⟩ := exists_compactNesting_between N
  have hV := N.isOpen
  have hK' := N.isCompact_outer
  have hKV := N.subset_open
  obtain ⟨χ, hχ, hχ1, hχ0⟩ := exists_smooth_cutoff_eq_one_nhdsSet N.isCompact_inner N1.subset_interior
  obtain ⟨C0, hC0⟩ := (Fact.out : InteriorEllipticEstimate) W W' K1 K' V k e' γ b' N2 he' hb' hγ
  obtain ⟨C1, hC1, h1⟩ := exists_jetNormSq_firstOrderOperator_le hK' hV hKV γ k
  obtain ⟨C2, hC2, h2⟩ := exists_jetNormSq_symbolOfFrame_le hK' hV hKV γ k
  have sL : ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X],
      ContDiffOn ℝ ∞ (fun y => ContinuousLinearMap.lsmul ℝ ℝ (E := X) (χ y)) V := fun X _ _ =>
    ((ContinuousLinearMap.lsmul ℝ ℝ (E := X)).contDiff.comp hχ).contDiffOn
  have sR : ContDiffOn ℝ ∞ (fun y => ContinuousLinearMap.smulRightL ℝ RealFourSpace W (fderiv ℝ χ y)) V :=
    (ContinuousLinearMap.smulRightL ℝ RealFourSpace W).contDiff.comp_contDiffOn (contDiffOn_fderiv_of_isOpen hV hχ.contDiffOn)
  obtain ⟨C3, hC3, h3⟩ := exists_const_jetNormSq_clm_apply_le hK' hV hKV k (sL W')
  obtain ⟨C4, hC4, h4⟩ := exists_const_jetNormSq_clm_apply_le hK' hV hKV k (sL W)
  obtain ⟨C5, hC5, h5⟩ := exists_const_jetNormSq_clm_apply_le hK' hV hKV k sR
  obtain ⟨M, hM, hMe⟩ := exists_bound_jetNormSq_on_compact hK' hV hKV he'.contDiffOn k
  obtain ⟨D, hD0, hD⟩ : ∃ D : ℝ, 0 ≤ D ∧ C0 ≤ D := ⟨max C0 0, le_max_right _ _, le_max_left _ _⟩
  have hpos : 0 < 4 * D * C1 + 1 := by positivity
  obtain ⟨δ, hδ0, hδ1⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * (4 * D * C1 + 1) = 1 :=
    ⟨1 / (4 * D * C1 + 1), by positivity, by field_simp⟩
  have hδ2 : δ ≤ 1 := by nlinarith [mul_nonneg hδ0.le (mul_nonneg hD0 hC1)]
  have hδ3 : D * (2 * (C1 * δ)) ≤ 1 / 2 := by nlinarith
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 4 * (C2 * (2 * M + 2) * C5) := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  refine ⟨δ, hδ0, 2 * D * (4 * C3 + Q + C4), by positivity, fun e b g he hb hg hs => ?_⟩
  set h : RealFourSpace → W := fun y => χ y • g y with hh
  have sh : ContDiffOn ℝ ∞ h V := hχ.contDiffOn.smul hg
  have se : ContDiffOn ℝ ∞ (e' - e) V := he'.contDiffOn.sub he
  have sb : ContDiffOn ℝ ∞ (b' - b) V := hb'.sub hb
  have sg := contDiffOn_firstOrderOperator_of_contDiffOn (γ := γ) hV he hb hg
  have e1 : integralJetNormSq K (k + 1) g ≤ integralJetNormSq K1 (k + 1) h := by
    rw [← integralJetNormSq_congr N.isCompact_inner (f := h) fun x hx => ?_]
    · exact integralJetNormSq_mono N1.isCompact_outer hV N1.subset_open (N1.subset_interior.trans interior_subset) le_rfl sh
    · filter_upwards [hχ1.filter_mono (nhds_le_nhdsSet hx)] with y hy
      simp [h, hy]
  have e2 : integralJetNormSq K' (k + 1) h = integralJetNormSq K1 (k + 1) h :=
    integralJetNormSq_eq_of_support_subset N1.isCompact_outer hK' (N2.subset_interior.trans interior_subset) _ fun x hx => by simp [h, hχ0 x hx]
  have e3 : integralJetNormSq K1 (k + 1) h ≤ D * (integralJetNormSq K' k (firstOrderOperatorWithPotential e' γ b' h) + integralJetNormSq K' k h) :=
    (hC0 h sh).trans (mul_le_mul_of_nonneg_right hD
      (add_nonneg (integralJetNormSq_nonneg _ _ _) (integralJetNormSq_nonneg _ _ _)))
  have e4 : integralJetNormSq K' k h ≤ C4 * integralJetNormSq K' k g := by
    refine (setIntegral_mono_of_nonneg hK' (fun x _ => jetNormSq_nonneg k h x) ((integrableOn_jetNormSq hK' hV hKV hg k).const_mul C4)
      (h4 g hg)).trans_eq (integral_const_mul _ _)
  have e5 : integralJetNormSq K' k (firstOrderOperatorWithPotential e' γ b' h) ≤ 4 * C3 * integralJetNormSq K' k (firstOrderOperatorWithPotential e γ b g) + Q * integralJetNormSq K' k g +
      2 * (C1 * δ) * integralJetNormSq K' (k + 1) h := by
    refine setIntegral_le_add_add_of_le hK' _ _ _ (fun x _ => jetNormSq_nonneg _ _ x) (integrableOn_jetNormSq hK' hV hKV sg k) (integrableOn_jetNormSq hK' hV hKV hg k)
      (integrableOn_jetNormSq hK' hV hKV sh (k + 1)) fun x hx => ?_
    have hx' := hKV hx
    rw [firstOrderOperator_eq_add_sub e e' b b' h]
    have p1 := jetNormSq_add_le hV k (contDiffOn_firstOrderOperator_of_contDiffOn (γ := γ) hV he hb sh) (contDiffOn_firstOrderOperator_of_contDiffOn (γ := γ) hV se sb sh) hx'
    have p2 := h1 _ _ h se sb sh x hx δ (hs x hx).1 (hs x hx).2
    have p3 := jetNormSq_congr_of_eventuallyEq (k := k) (firstOrderOperator_smul_eventuallyEq (γ := γ) hV e b hχ hg hx')
    have p4 := jetNormSq_add_le hV k ((sL W').clm_apply sg) ((contDiffOn_symbolOfFrame (γ := γ) he).clm_apply (sR.clm_apply hg)) hx'
    have p5 := h3 _ sg x hx
    have p6 := h2 e _ he (sR.clm_apply hg) x hx
    have p7 := h5 g hg x hx
    have p8 : jetNormSq k e x ≤ 2 * M + 2 := by
      have q1 := jetNormSq_add_le hV k he'.contDiffOn se.neg hx'
      have q2 : (fun y => e' y + -(e' - e) y) = e := by funext y; simp
      have q3 : jetNormSq k (fun y => -(e' - e) y) x = jetNormSq k (e' - e) x := by
        unfold jetNormSq
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [show (fun y => -(e' - e) y) = -(e' - e) from rfl, iteratedFDeriv_neg_apply, norm_neg]
      rw [q2, q3] at q1
      linarith [hMe x hx, (hs x hx).1]
    have p9 := p6.trans (mul_le_mul (mul_le_mul_of_nonneg_left p8 hC2) p7 (jetNormSq_nonneg _ _ _)
      (by positivity))
    rw [← p3] at p4
    rw [hQ]
    linarith
  rw [e2] at e5
  have n1 := integralJetNormSq_nonneg K' k (firstOrderOperatorWithPotential e γ b g)
  have n2 := integralJetNormSq_nonneg K' k g
  have n3 := integralJetNormSq_nonneg K1 (k + 1) h
  have e6 := e3.trans (mul_le_mul_of_nonneg_left (add_le_add e5 e4) hD0)
  have e7 := mul_le_mul_of_nonneg_right hδ3 n3
  have m1 := mul_nonneg hD0 (mul_nonneg hC3 n2)
  have m2 := mul_nonneg hD0 (mul_nonneg hQ0 n1)
  have m3 := mul_nonneg hD0 (mul_nonneg hC4 n1)
  linarith

theorem exists_integralJetNormSq_le_of_near [Fact InteriorEllipticEstimate] {e' : Frame} {b' : RealFourSpace → W →L[ℝ] W'} (he' : e'.IsSmoothOn V)
    (hb' : ContDiffOn ℝ ∞ b' V)
    (hγ : ∀ i j v w, ⟪γ i v, γ j w⟫ + ⟪γ j v, γ i w⟫ = if i = j then 2 * ⟪v, w⟫ else 0) (k : ℕ) :
    ∀ {K K' : Set RealFourSpace}, CompactNesting K K' V → ∃ δ > 0, ∃ C, 0 ≤ C ∧
      ∀ (e : Frame) (b : RealFourSpace → W →L[ℝ] W') (g : RealFourSpace → W), ContDiffOn ℝ ∞ e V → ContDiffOn ℝ ∞ b V →
      ContDiffOn ℝ ∞ g V → (∀ y ∈ K', jetNormSq k (e' - e) y ≤ δ ∧ jetNormSq k (b' - b) y ≤ δ) →
      integralJetNormSq K k g ≤ C * (integralJetNormSq K' k (firstOrderOperatorWithPotential e γ b g) + integralJetNormSq K' 0 g) := by
  induction k with
  | zero =>
    intro K K' N
    refine ⟨1, one_pos, 1, zero_le_one, fun e b g _ _ hg _ => ?_⟩
    have := integralJetNormSq_mono N.isCompact_outer N.isOpen N.subset_open (N.subset_interior.trans interior_subset) (le_refl 0) hg
    linarith [integralJetNormSq_nonneg K' 0 (firstOrderOperatorWithPotential e γ b g)]
  | succ k ih =>
    intro K K' N
    obtain ⟨K1, N1, N2⟩ := exists_compactNesting_between N
    obtain ⟨δ1, hδ1, C1, hC1, h1⟩ := exists_integralJetNormSq_succ_le_of_near he' hb' hγ N1 k
    obtain ⟨δ2, hδ2, C2, hC2, h2⟩ := ih N2
    have hsub := N2.subset_interior.trans interior_subset
    refine ⟨min δ1 δ2, lt_min hδ1 hδ2, C1 * (1 + C2), by positivity, fun e b g he hb hg hs => ?_⟩
    have hs' : ∀ y ∈ K', jetNormSq k (e' - e) y ≤ min δ1 δ2 ∧ jetNormSq k (b' - b) y ≤ min δ1 δ2 := fun y hy =>
      ⟨(jetNormSq_mono (Nat.le_succ k) _ _).trans (hs y hy).1, (jetNormSq_mono (Nat.le_succ k) _ _).trans (hs y hy).2⟩
    have a1 := h1 e b g he hb hg fun y hy =>
      ⟨(hs' y (hsub hy)).1.trans (min_le_left _ _), (hs' y (hsub hy)).2.trans (min_le_left _ _)⟩
    have a2 := h2 e b g he hb hg fun y hy =>
      ⟨(hs' y hy).1.trans (min_le_right _ _), (hs' y hy).2.trans (min_le_right _ _)⟩
    have sg := contDiffOn_firstOrderOperator_of_contDiffOn (γ := γ) N.isOpen he hb hg
    have a3 := integralJetNormSq_mono N.isCompact_outer N.isOpen N.subset_open hsub (Nat.le_succ k) sg
    have a4 := integralJetNormSq_mono N.isCompact_outer N.isOpen N.subset_open subset_rfl (Nat.le_succ k) sg
    have a5 := mul_le_mul_of_nonneg_left a4 hC2
    have n := integralJetNormSq_nonneg K' 0 g
    rw [mul_assoc]
    refine a1.trans (mul_le_mul_of_nonneg_left ?_ hC1)
    simp only [Nat.succ_eq_add_one] at a3 a5
    linarith

theorem exists_jetNormSq_le_of_near [Fact InteriorEllipticEstimate] [Fact FlatPointwiseJetBound] {e' : Frame} {b' : RealFourSpace → W →L[ℝ] W'} (he' : e'.IsSmoothOn V)
    (hb' : ContDiffOn ℝ ∞ b' V)
    (hγ : ∀ i j v w, ⟪γ i v, γ j w⟫ + ⟪γ j v, γ i w⟫ = if i = j then 2 * ⟪v, w⟫ else 0) (k : ℕ)
    {K K' : Set RealFourSpace} (N : CompactNesting K K' V) : ∃ δ > 0, ∃ C, 0 ≤ C ∧
      ∀ (e : Frame) (b : RealFourSpace → W →L[ℝ] W') (g : RealFourSpace → W), ContDiffOn ℝ ∞ e V → ContDiffOn ℝ ∞ b V →
      ContDiffOn ℝ ∞ g V → (∀ y ∈ K', jetNormSq (k + 4) (e' - e) y ≤ δ ∧ jetNormSq (k + 4) (b' - b) y ≤ δ) →
      ∀ x ∈ K, jetNormSq k g x ≤ C * (integralJetNormSq K' (k + 4) (firstOrderOperatorWithPotential e γ b g) + ∫ y in K', ‖g y‖ ^ 2) := by
  obtain ⟨K1, N1, N2⟩ := exists_compactNesting_between N
  obtain ⟨C0, h0⟩ := (Fact.out : FlatPointwiseJetBound) W K K1 V k N1
  obtain ⟨δ, hδ, C, hC, h⟩ := exists_integralJetNormSq_le_of_near he' hb' hγ (k + 4) N2
  refine ⟨δ, hδ, max C0 0 * C, mul_nonneg (le_max_right _ _) hC, fun e b g he hb hg hs x hx => ?_⟩
  rw [← integralJetNormSq_zero, mul_assoc]
  exact (h0 g hg x hx).trans (mul_le_mul (le_max_left _ _) (h e b g he hb hg hs) (integralJetNormSq_nonneg _ _ _)
    (le_max_right _ _))

end FirstOrderOperatorJetEstimates
end MonopoleEquations
