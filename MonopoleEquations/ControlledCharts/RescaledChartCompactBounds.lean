import MonopoleEquations.ControlledCharts.RescaledChart
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.RescaledHolomorphicChart
open MonopoleEquations MonopoleEquations.BubbleGluing

theorem isSmoothNear_comp_of_contDiff {A B Cc : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
    [NormedSpace ℝ B] [NormedAddCommGroup Cc] [NormedSpace ℝ Cc] {F : B → Cc} {g : A → B} {x : A}
    (hg : ContDiff ℝ ∞ g) (hF : IsSmoothNear F (g x)) : IsSmoothNear (F ∘ g) x := by
  have : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ F (g y) := (hg.continuous.tendsto x).eventually hF
  filter_upwards [this] with y hy
  exact hy.comp y hg.contDiffAt

def realFourSpaceToComplexPairCLM [Fact OrthogonalComplexStructureFacts] : RealFourSpace →L[ℝ] ComplexTwoSpace := ((Fact.out : OrthogonalComplexStructureFacts).exists_continuousLinearEquiv_complexPair.choose.symm : RealFourSpace →L[ℝ] ComplexTwoSpace)

theorem realFourSpaceToComplexPairCLM_apply [Fact OrthogonalComplexStructureFacts] (y : RealFourSpace) : realFourSpaceToComplexPairCLM y = realFourSpaceToComplexPair y := by
  have h := (Fact.out : OrthogonalComplexStructureFacts).exists_continuousLinearEquiv_complexPair.choose_spec.2
  exact congrFun h y

theorem continuous_complexPairToRealFourSpace [Fact OrthogonalComplexStructureFacts] : Continuous complexPairToRealFourSpace := by
  have h := (Fact.out : OrthogonalComplexStructureFacts).exists_continuousLinearEquiv_complexPair.choose_spec.1
  rw [← h]; exact (Fact.out : OrthogonalComplexStructureFacts).exists_continuousLinearEquiv_complexPair.choose.continuous

theorem contDiff_realFourSpaceToComplexPair [Fact OrthogonalComplexStructureFacts] : ContDiff ℝ ∞ realFourSpaceToComplexPair := by
  have : realFourSpaceToComplexPair = fun y => realFourSpaceToComplexPairCLM y := funext fun y => (realFourSpaceToComplexPairCLM_apply y).symm
  rw [this]; exact realFourSpaceToComplexPairCLM.contDiff

theorem isSmoothNear_fixed_fst {F : ℝ × ComplexTwoSpace → ℝ} {t : ℝ} {v : ComplexTwoSpace} (h : IsSmoothNear F (t, v)) : IsSmoothNear (fun w => F (t, w)) v :=
  isSmoothNear_comp_of_contDiff (g := fun w : ComplexTwoSpace => (t, w)) (contDiff_const.prodMk contDiff_id) h

theorem isSmoothNear_fixed_fst_comp_realFourSpaceToComplexPair [Fact OrthogonalComplexStructureFacts] {F : ℝ × ComplexTwoSpace → ℝ} {t : ℝ} {v : ComplexTwoSpace} (h : IsSmoothNear F (t, v)) :
    IsSmoothNear (fun w : RealFourSpace => F (t, realFourSpaceToComplexPair w)) (complexPairToRealFourSpace v) := by
  have h' : IsSmoothNear F ((fun w : RealFourSpace => (t, realFourSpaceToComplexPair w)) (complexPairToRealFourSpace v)) := by simpa [realFourSpaceToComplexPair_complexPairToRealFourSpace] using h
  exact isSmoothNear_comp_of_contDiff (g := fun w : RealFourSpace => (t, realFourSpaceToComplexPair w)) (contDiff_const.prodMk contDiff_realFourSpaceToComplexPair) h'

theorem exists_cthickening_subset_genericLocus_depth_le (c : ConstantChoice) (hMp : IsOpen genericLocus) (hsm : ∀ D, ∀ u ∈ genericLocus, IsSmoothNear (c.depth D) u) (K : Set ComplexTwoSpace)
    (hK : IsCompact K) (hKM : K ⊆ genericLocus) : ∃ δ > 0, ∃ M0 : ℝ, 0 ≤ M0 ∧ IsCompact (cthickening δ K) ∧
    cthickening δ K ⊆ genericLocus ∧ ∀ v ∈ cthickening δ K, ∀ D, c.depth D v ≤ M0 := by
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open hMp hKM
  have hc : IsCompact (cthickening δ K) := hK.cthickening
  have : ∀ D, ∃ M, ∀ v ∈ cthickening δ K, ‖c.depth D v‖ ≤ M := fun D =>
    hc.exists_bound_of_continuousOn fun v hv =>
      (hsm D v (hsub hv)).self_of_nhds.continuousAt.continuousWithinAt
  choose M hM using this
  refine ⟨δ, hδ, ∑ D, |M D|, by positivity, hc, hsub, fun v hv D => ?_⟩
  calc c.depth D v ≤ ‖c.depth D v‖ := Real.le_norm_self _
    _ ≤ M D := hM D v hv
    _ ≤ |M D| := le_abs_self _
    _ ≤ ∑ D, |M D| := Finset.single_le_sum (fun D _ => abs_nonneg (M D)) (Finset.mem_univ D)

theorem exists_pos_complexSecondDeriv_coercive_of_isCompact [Fact OrthogonalComplexStructureFacts] [Fact ComplexSecondDerivCalculus] (G : RealFourSpace → ℝ) (K' : Set ComplexTwoSpace) (hK : IsCompact K')
    (hsm : ∀ y ∈ K', IsSmoothNear G (complexPairToRealFourSpace y)) (hp : ∀ y ∈ K', complexSecondDeriv G (complexPairToRealFourSpace y) ∈ posDefComplexLinearOperators) :
    ∃ c0 > 0, ∀ y ∈ K', ∀ v, c0 * ‖v‖ ^ 2 ≤ ⟪complexSecondDeriv G (complexPairToRealFourSpace y) v, v⟫ := by
  set Q : ComplexTwoSpace × RealFourSpace → ℝ := fun p => ⟪complexSecondDeriv G (complexPairToRealFourSpace p.1) p.2, p.2⟫ with hQ
  have h1 : ContinuousOn (fun p : ComplexTwoSpace × RealFourSpace => complexSecondDeriv G (complexPairToRealFourSpace p.1)) (K' ×ˢ sphere (0 : RealFourSpace) 1) := by
    intro p hp
    have hc : ContinuousAt (complexSecondDeriv G) (complexPairToRealFourSpace p.1) :=
      ((Fact.out : ComplexSecondDerivCalculus).isSmoothNear_complexSecondDeriv (hsm p.1 hp.1)).self_of_nhds.continuousAt
    exact (ContinuousAt.comp (g := complexSecondDeriv G) (f := fun p : ComplexTwoSpace × RealFourSpace => complexPairToRealFourSpace p.1) hc
      ((continuous_complexPairToRealFourSpace.comp continuous_fst).continuousAt)).continuousWithinAt
  have hcont : ContinuousOn Q (K' ×ˢ sphere (0 : RealFourSpace) 1) :=
    (h1.clm_apply continuousOn_snd).inner continuousOn_snd
  by_cases hne : K'.Nonempty
  · have hcomp : IsCompact (K' ×ˢ sphere (0 : RealFourSpace) 1) := hK.prod (isCompact_sphere 0 1)
    have hne2 : (K' ×ˢ sphere (0 : RealFourSpace) 1).Nonempty :=
      hne.prod (NormedSpace.sphere_nonempty.2 zero_le_one)
    obtain ⟨p0, hp0, hmin⟩ := hcomp.exists_isMinOn hne2 hcont
    have hn0 : p0.2 ≠ 0 := by
      intro h
      have := mem_sphere_zero_iff_norm.1 hp0.2
      simp [h] at this
    have hpos0 : 0 < Q p0 := (hp p0.1 hp0.1).1.2 p0.2 hn0
    refine ⟨Q p0, hpos0, fun y hy v => ?_⟩
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · have hnv : 0 < ‖v‖ := norm_pos_iff.2 hv
      have hw : (‖v‖⁻¹ • v) ∈ sphere (0 : RealFourSpace) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnv.ne']
      have hle := isMinOn_iff.mp hmin (y, ‖v‖⁻¹ • v) ⟨hy, hw⟩
      have h2 : ⟪complexSecondDeriv G (complexPairToRealFourSpace y) v, v⟫ = ‖v‖ ^ 2 * Q (y, ‖v‖⁻¹ • v) := by
        simp only [hQ, map_smul, real_inner_smul_left, real_inner_smul_right]
        field_simp
      rw [h2]
      have := sq_nonneg ‖v‖
      nlinarith
  · exact ⟨1, one_pos, fun y hy => absurd ⟨y, hy⟩ hne⟩

theorem exists_norm_fderiv_le_of_isCompact (f : ComplexTwoSpace → ℝ) (K' : Set ComplexTwoSpace) (hK : IsCompact K') (hsm : ∀ v ∈ K', IsSmoothNear f v) :
    ∃ M, 0 ≤ M ∧ ∀ v ∈ K', ‖fderiv ℝ f v‖ ≤ M := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (f := fun v => fderiv ℝ f v) fun v hv =>
    ((hsm v hv).self_of_nhds.fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
  exact ⟨max M 0, le_max_right _ _, fun v hv => (hM v hv).trans (le_max_left _ _)⟩

theorem isSmoothNear_log_lengthOffset_add_depth (c : ConstantChoice) (D : TubeFace) (hA : 1 ≤ c.lengthOffset) (hMp : IsOpen genericLocus)
    (hlam : ∀ u ∈ genericLocus, IsSmoothNear (c.depth D) u ∧ 0 ≤ c.depth D u) :
    ∀ u ∈ genericLocus, IsSmoothNear (fun v => Real.log (c.lengthOffset + c.depth D v)) u := by
  intro u hu
  filter_upwards [(hlam u hu).1, hMp.mem_nhds hu] with y hy hyM
  have h0 := (hlam y hyM).2
  exact (contDiffAt_const.add hy).log (by linarith)

end MonopoleEquations.RescaledHolomorphicChart
