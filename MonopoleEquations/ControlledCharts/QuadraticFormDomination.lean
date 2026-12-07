import MonopoleEquations.ControlledCharts.ControlledChartEstimates
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.DepthFunctionDomination
open MonopoleEquations MonopoleEquations.BubbleGluing

section
variable [Fact OrthogonalComplexStructureFacts]

def complexPairEquivRealFourSpace : (ℂ × ℂ) ≃L[ℝ] RealFourSpace := (Fact.out : OrthogonalComplexStructureFacts).exists_continuousLinearEquiv_complexPair.choose
theorem coe_complexPairEquivRealFourSpace : (complexPairEquivRealFourSpace : ℂ × ℂ → RealFourSpace) = complexPairToRealFourSpace := (Fact.out : OrthogonalComplexStructureFacts).exists_continuousLinearEquiv_complexPair.choose_spec.1
theorem coe_complexPairEquivRealFourSpace_symm : (complexPairEquivRealFourSpace.symm : RealFourSpace → ℂ × ℂ) = realFourSpaceToComplexPair := (Fact.out : OrthogonalComplexStructureFacts).exists_continuousLinearEquiv_complexPair.choose_spec.2
theorem complexPairEquivRealFourSpace_apply (z : ℂ × ℂ) : complexPairEquivRealFourSpace z = complexPairToRealFourSpace z := congrFun coe_complexPairEquivRealFourSpace z
theorem complexPairEquivRealFourSpace_symm_apply (v : RealFourSpace) : complexPairEquivRealFourSpace.symm v = realFourSpaceToComplexPair v := congrFun coe_complexPairEquivRealFourSpace_symm v
theorem realFourSpaceToComplexPair_complexPairToRealFourSpace (z : ℂ × ℂ) : realFourSpaceToComplexPair (complexPairToRealFourSpace z) = z := by
  rw [← complexPairEquivRealFourSpace_apply, ← complexPairEquivRealFourSpace_symm_apply, ContinuousLinearEquiv.symm_apply_apply]
theorem complexPairToRealFourSpace_realFourSpaceToComplexPair (v : RealFourSpace) : complexPairToRealFourSpace (realFourSpaceToComplexPair v) = v := by
  rw [← complexPairEquivRealFourSpace_apply, ← complexPairEquivRealFourSpace_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
theorem continuous_complexPairToRealFourSpace : Continuous complexPairToRealFourSpace := by rw [← coe_complexPairEquivRealFourSpace]; exact complexPairEquivRealFourSpace.continuous
theorem continuous_realFourSpaceToComplexPair : Continuous realFourSpaceToComplexPair := by rw [← coe_complexPairEquivRealFourSpace_symm]; exact complexPairEquivRealFourSpace.symm.continuous

theorem eventually_comp_realFourSpaceToComplexPair {P : ComplexTwoSpace → Prop} {p : ComplexTwoSpace} (h : ∀ᶠ z in 𝓝 p, P z) : ∀ᶠ y in 𝓝 (complexPairToRealFourSpace p), P (realFourSpaceToComplexPair y) := by
  have := continuous_realFourSpaceToComplexPair.tendsto (complexPairToRealFourSpace p); rw [realFourSpaceToComplexPair_complexPairToRealFourSpace] at this; exact this.eventually h

theorem eventually_comp_complexPairToRealFourSpace {P : RealFourSpace → Prop} {y : RealFourSpace} (h : ∀ᶠ x in 𝓝 y, P x) : ∀ᶠ z in 𝓝 (realFourSpaceToComplexPair y), P (complexPairToRealFourSpace z) := by
  have := continuous_complexPairToRealFourSpace.tendsto (realFourSpaceToComplexPair y); rw [complexPairToRealFourSpace_realFourSpaceToComplexPair] at this; exact this.eventually h

theorem eventually_nhds_comp_complexPairToRealFourSpace_of_image {P : RealFourSpace → Prop} {z : ComplexTwoSpace} (h : ∀ᶠ x in 𝓝 (complexPairToRealFourSpace z), P x) : ∀ᶠ w in 𝓝 z, P (complexPairToRealFourSpace w) := by
  have := eventually_comp_complexPairToRealFourSpace h; rwa [realFourSpaceToComplexPair_complexPairToRealFourSpace] at this

theorem contDiffAt_comp_realFourSpaceToComplexPair {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : ComplexTwoSpace → F} {y : RealFourSpace}
    (h : ContDiffAt ℝ ∞ g (realFourSpaceToComplexPair y)) : ContDiffAt ℝ ∞ (g ∘ realFourSpaceToComplexPair) y := by
  rw [← coe_complexPairEquivRealFourSpace_symm]; rw [← complexPairEquivRealFourSpace_symm_apply] at h; exact h.comp y complexPairEquivRealFourSpace.symm.contDiff.contDiffAt

theorem isSmoothNear_comp_realFourSpaceToComplexPair {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : ComplexTwoSpace → F} {y : RealFourSpace}
    (h : IsSmoothNear g (realFourSpaceToComplexPair y)) : IsSmoothNear (g ∘ realFourSpaceToComplexPair) y := by
  have h' := eventually_comp_realFourSpaceToComplexPair (P := fun w => ContDiffAt ℝ ∞ g w) h; rw [complexPairToRealFourSpace_realFourSpaceToComplexPair] at h'
  filter_upwards [h'] with x hx; exact contDiffAt_comp_realFourSpaceToComplexPair hx

theorem isSmoothNear_comp_realFourSpaceToComplexPair_apply {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : ComplexTwoSpace → F} {z : ComplexTwoSpace}
    (h : IsSmoothNear g z) : IsSmoothNear (g ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace z) := isSmoothNear_comp_realFourSpaceToComplexPair (by rwa [realFourSpaceToComplexPair_complexPairToRealFourSpace])

end

theorem isSmoothNear_comp {A B D : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
    [NormedSpace ℝ B] [NormedAddCommGroup D] [NormedSpace ℝ D] {f : A → B} {g : B → D} {x : A}
    (hf : IsSmoothNear f x) (hg : IsSmoothNear g (f x)) : IsSmoothNear (g ∘ f) x := by
  have hc : ContinuousAt f x := hf.self_of_nhds.continuousAt
  have h2 := hf.eventually_nhds
  filter_upwards [h2, hc.tendsto.eventually hg] with y hy hgy
  exact hgy.comp y hy.self_of_nhds

theorem eventually_isSmoothNear {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
    [NormedSpace ℝ B] {f : A → B} {x : A} (h : IsSmoothNear f x) : ∀ᶠ y in 𝓝 x, IsSmoothNear f y :=
  h.eventually_nhds

def Dominates (C : ℝ) (H L : RealFourSpace →L[ℝ] RealFourSpace) : Prop := ∀ v, 0 ≤ ⟪H v, v⟫ ∧ |⟪L v, v⟫| ≤ C * ⟪H v, v⟫

theorem Dominates.mono {C C' : ℝ} {H L : RealFourSpace →L[ℝ] RealFourSpace} (h : Dominates C H L) (hC : C ≤ C') : Dominates C' H L := fun v =>
  ⟨(h v).1, (h v).2.trans (mul_le_mul_of_nonneg_right hC (h v).1)⟩

theorem dominates_of_inner_eq_zero {C : ℝ} {H L : RealFourSpace →L[ℝ] RealFourSpace} (hC : 0 ≤ C) (hH : ∀ v, 0 ≤ ⟪H v, v⟫)
    (hL : ∀ v, ⟪L v, v⟫ = 0) : Dominates C H L := fun v =>
  ⟨hH v, by rw [hL v, abs_zero]; exact mul_nonneg hC (hH v)⟩

theorem inner_adjointConj_apply (A G : RealFourSpace →L[ℝ] RealFourSpace) (v : RealFourSpace) : ⟪adjointConj A G v, v⟫ = ⟪G (A v), A v⟫ := by
  simp [adjointConj, ContinuousLinearMap.adjoint_inner_left]

theorem dominates_of_dominates_adjointConj {C : ℝ} {A H L : RealFourSpace →L[ℝ] RealFourSpace} (hA : A.IsInvertible) (h : Dominates C (adjointConj A H) (adjointConj A L)) :
    Dominates C H L := by
  obtain ⟨M, hM⟩ := hA
  intro w
  have hw : A (M.symm w) = w := by rw [← hM]; simp
  have := h (M.symm w); rw [inner_adjointConj_apply, inner_adjointConj_apply, hw] at this; exact this

theorem inner_apply_self_eq_zero_of_adjointConj_eq_zero {A L : RealFourSpace →L[ℝ] RealFourSpace} (hA : A.IsInvertible) (h : adjointConj A L = 0) :
    ∀ w, ⟪L w, w⟫ = 0 := by
  obtain ⟨M, hM⟩ := hA
  intro w
  have hw : A (M.symm w) = w := by rw [← hM]; simp
  have := inner_adjointConj_apply A L (M.symm w); rw [h, hw] at this; simpa using this.symm

theorem exists_pos_mul_norm_sq_le_inner_of_pos {H : RealFourSpace →L[ℝ] RealFourSpace} (h : ∀ v, v ≠ 0 → 0 < ⟪H v, v⟫) :
    ∃ m > 0, ∀ v, m * ‖v‖ ^ 2 ≤ ⟪H v, v⟫ := by
  have hK : IsCompact (sphere (0 : RealFourSpace) 1) := isCompact_sphere 0 1
  have hne : (sphere (0 : RealFourSpace) 1).Nonempty := NormedSpace.sphere_nonempty.2 zero_le_one
  have hc : Continuous fun v : RealFourSpace => ⟪H v, v⟫ := H.continuous.inner continuous_id
  obtain ⟨u₁, hv1, hmin⟩ := hK.exists_isMinOn hne hc.continuousOn
  have hv1n : ‖u₁‖ = 1 := by simpa using hv1
  have hv1' : u₁ ≠ 0 := by intro e; rw [e, norm_zero] at hv1n; exact zero_ne_one hv1n
  refine ⟨⟪H u₁, u₁⟫, h u₁ hv1', fun v => ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
    have hw : ‖v‖⁻¹ • v ∈ sphere (0 : RealFourSpace) 1 := by
      simp [norm_smul, hn.ne']
    have h1 := (isMinOn_iff.mp hmin) _ hw
    have e : ⟪H (‖v‖⁻¹ • v), ‖v‖⁻¹ • v⟫ = (‖v‖⁻¹) ^ 2 * ⟪H v, v⟫ := by
      rw [map_smul, real_inner_smul_left, real_inner_smul_right]; ring
    rw [e] at h1
    have h2 : ‖v‖ ^ 2 * (‖v‖⁻¹) ^ 2 = 1 := by field_simp
    calc ⟪H u₁, u₁⟫ * ‖v‖ ^ 2 ≤ (‖v‖⁻¹) ^ 2 * ⟪H v, v⟫ * ‖v‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = ⟪H v, v⟫ := by rw [mul_comm, ← mul_assoc, h2, one_mul]

theorem abs_inner_apply_self_le_opNorm_mul_sq (A : RealFourSpace →L[ℝ] RealFourSpace) (v : RealFourSpace) : |⟪A v, v⟫| ≤ ‖A‖ * ‖v‖ ^ 2 := by
  calc |⟪A v, v⟫| ≤ ‖A v‖ * ‖v‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖A‖ * ‖v‖ * ‖v‖ := mul_le_mul_of_nonneg_right (A.le_opNorm v) (norm_nonneg _)
    _ = ‖A‖ * ‖v‖ ^ 2 := by ring

theorem exists_eventually_dominates_of_inner_pos {ι : Type} [Fintype ι] {H : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)} {L : ι → RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)} {x0 : RealFourSpace}
    (hH : ContinuousAt H x0) (hp : ∀ v, v ≠ 0 → 0 < ⟪H x0 v, v⟫) (hL : ∀ i, ContinuousAt (L i) x0) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ x in 𝓝 x0, ∀ i, Dominates C (H x) (L i x) := by
  obtain ⟨m, hm, hmv⟩ := exists_pos_mul_norm_sq_le_inner_of_pos hp
  set M : ℝ := ∑ i, (‖L i x0‖ + 1)
  have hM : ∀ i, ‖L i x0‖ + 1 ≤ M := fun i =>
    Finset.single_le_sum (f := fun i => ‖L i x0‖ + 1) (fun i _ => by positivity) (Finset.mem_univ i)
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun i _ => by positivity
  refine ⟨M / (m / 2), by positivity, ?_⟩
  have e1 := hH.eventually (ball_mem_nhds (H x0) (half_pos hm))
  have e2 : ∀ᶠ x in 𝓝 x0, ∀ i, L i x ∈ ball (L i x0) 1 :=
    Filter.eventually_all.2 fun i => (hL i).eventually (ball_mem_nhds _ one_pos)
  filter_upwards [e1, e2] with x hx hx2 i v
  have hd : ‖H x - H x0‖ < m / 2 := by rw [← dist_eq_norm]; exact hx
  have hpos : m / 2 * ‖v‖ ^ 2 ≤ ⟪H x v, v⟫ := by
    have h1 := hmv v
    have h2 := abs_inner_apply_self_le_opNorm_mul_sq (H x - H x0) v
    have h3 : ⟪H x v, v⟫ = ⟪H x0 v, v⟫ + ⟪(H x - H x0) v, v⟫ := by
      simp [inner_add_left, ContinuousLinearMap.sub_apply, inner_sub_left]
    have h4 : ‖H x - H x0‖ * ‖v‖ ^ 2 ≤ m / 2 * ‖v‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hd.le (by positivity)
    have h5 := neg_abs_le ⟪(H x - H x0) v, v⟫
    linarith
  have hLn : ‖L i x‖ ≤ M := by
    have : ‖L i x - L i x0‖ < 1 := by rw [← dist_eq_norm]; exact hx2 i
    have h6 := norm_le_insert' (L i x) (L i x0)
    linarith [hM i]
  refine ⟨le_trans (by positivity) hpos, ?_⟩
  calc |⟪L i x v, v⟫| ≤ ‖L i x‖ * ‖v‖ ^ 2 := abs_inner_apply_self_le_opNorm_mul_sq _ _
    _ ≤ M * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hLn (by positivity)
    _ = M / (m / 2) * (m / 2 * ‖v‖ ^ 2) := by field_simp
    _ ≤ M / (m / 2) * ⟪H x v, v⟫ := mul_le_mul_of_nonneg_left hpos (by positivity)

theorem exists_nhdsSet_uniform_of_locally_monotone {X : Type} [TopologicalSpace X] {K : Set X} (hK : IsCompact K) (Q : ℝ → X → Prop)
    (hQ : ∀ C C' x, C ≤ C' → Q C x → Q C' x)
    (hloc : ∀ x ∈ K, ∃ C, ∀ᶠ y in 𝓝 x, Q C y) : ∃ C, ∃ U ∈ 𝓝ˢ K, ∀ y ∈ U, Q C y := by
  refine hK.induction_on (p := fun s => ∃ C, ∃ U ∈ 𝓝ˢ s, ∀ y ∈ U, Q C y) ?_ ?_ ?_ ?_
  · exact ⟨0, ∅, by simp, by simp⟩
  · rintro s t hst ⟨C, U, hU, h⟩; exact ⟨C, U, nhdsSet_mono hst hU, h⟩
  · rintro s t ⟨C, U, hU, h⟩ ⟨C', U', hU', h'⟩
    refine ⟨max C C', U ∪ U', ?_, ?_⟩
    · rw [nhdsSet_union]; exact union_mem_sup hU hU'
    · rintro y (hy | hy)
      · exact hQ _ _ _ (le_max_left _ _) (h y hy)
      · exact hQ _ _ _ (le_max_right _ _) (h' y hy)
  · intro x hx
    obtain ⟨C, hC⟩ := hloc x hx
    obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 hC
    exact ⟨U, mem_nhdsWithin_of_mem_nhds (hUo.mem_nhds hxU), C, U, hUo.mem_nhdsSet.2 subset_rfl, hU⟩

theorem exists_uniform_of_locally_monotone {X : Type} [TopologicalSpace X] {K : Set X} (hK : IsCompact K) (Q : ℝ → X → Prop)
    (hQ : ∀ C C' x, C ≤ C' → Q C x → Q C' x)
    (hloc : ∀ x ∈ K, ∃ C, ∀ᶠ y in 𝓝 x, Q C y) : ∃ C, ∀ y ∈ K, Q C y := by
  obtain ⟨C, U, hU, h⟩ := exists_nhdsSet_uniform_of_locally_monotone hK Q hQ hloc
  exact ⟨C, fun y hy => h y (subset_of_mem_nhdsSet hU hy)⟩

theorem isSmoothNear_and_complexSecondDeriv_logNorm_eq_zero [Fact HolomorphicMapCalculus] [Fact ComplexSecondDerivCalculus] (c : ℝ) {x : RealFourSpace} (hx : (realFourSpaceToComplexPair x).1 ≠ 0) :
    IsSmoothNear (fun y => c * logNorm (realFourSpaceToComplexPair y).1) x ∧ complexSecondDeriv (fun y => c * logNorm (realFourSpaceToComplexPair y).1) x = 0 := by
  have h := ((Fact.out : HolomorphicMapCalculus).complexSecondDeriv_of_analyticAt (h := fun q : ℂ × ℂ => q.1) (x := x) analyticAt_fst).2.2.2.1 hx
  have hs : IsSmoothNear (fun y => c * logNorm (realFourSpaceToComplexPair y).1) x := by
    filter_upwards [h.1] with y hy; exact contDiffAt_const.mul hy
  refine ⟨hs, ?_⟩
  have e : (fun y => c * logNorm (realFourSpaceToComplexPair y).1) = fun y => c * Real.log ‖(realFourSpaceToComplexPair y).1‖ := rfl
  rw [e, (Fact.out : ComplexSecondDerivCalculus).complexSecondDeriv_const_mul c h.1, h.2, smul_zero]

theorem depth_congr {c c' : ConstantChoice} (hk : c.parameters = c'.parameters) (hs : c.initialDepth = c'.initialDepth) : c.depth = c'.depth := by
  obtain ⟨k, s1, A, r, S2, r1, s3⟩ := c
  obtain ⟨k', s1', A', r', S2', r1', s3'⟩ := c'
  simp only at hk hs; subst hk hs; rfl

end MonopoleEquations.DepthFunctionDomination
