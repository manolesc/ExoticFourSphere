import MonopoleEquations.ControlledCharts.CornerProductCutoffJetEstimate
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.CornerOverlapCorrection

theorem overlapCorrection_eq_of_two_adjacent_faces (c : ConstantChoice) (D : TubeFace) (j j' : Fin 3) (u : ComplexTwoSpace)
    (hne : ∀ (D' : TubeFace) i, neighborFace D' i ≠ D') (hu1 : ∀ i, neighborFace D i = neighborFace D j → i = j)
    (hj' : neighborFace (neighborFace D j) j' = D) (hu2 : ∀ i, neighborFace (neighborFace D j) i = neighborFace (neighborFace D j) j' → i = j')
    (hl0 : ∀ E, E ≠ D → E ≠ neighborFace D j → c.depth E u = 0) (hs3 : 0 ≤ c.terminalDepth) :
    c.overlapCorrection u = c.depthCutoff D u * extendByZero c.parameters D (tubeLogDensityRatio c.parameters D) u + c.depthCutoff (neighborFace D j) u * extendByZero c.parameters (neighborFace D j) (tubeLogDensityRatio c.parameters (neighborFace D j)) u -
      (c.depthCutoff D u * c.depthCutoff (neighborFace D j) u *
          (extendByZero c.parameters (neighborFace D j) (tubeLogDensityRatio c.parameters (neighborFace D j)) u - extendByZero c.parameters D (fun p => pantsEndLogDensity D j p.2) u) +
       c.depthCutoff (neighborFace D j) u * c.depthCutoff D u *
          (extendByZero c.parameters D (tubeLogDensityRatio c.parameters D) u - extendByZero c.parameters (neighborFace D j) (fun p => pantsEndLogDensity (neighborFace D j) j' p.2) u)) / 2 := by
  have hb0 : ∀ E, E ≠ D → E ≠ neighborFace D j → c.depthCutoff E u = 0 := fun E h1 h2 => by
    rw [ConstantChoice.depthCutoff, hl0 E h1 h2]; exact Real.smoothTransition.zero_of_nonpos (by linarith)
  have hD_ne : D ≠ neighborFace D j := (hne D j).symm
  rw [ConstantChoice.overlapCorrection]
  rw [Fintype.sum_eq_add D (neighborFace D j) hD_ne (fun E hE => by rw [hb0 E hE.1 hE.2, zero_mul])]
  rw [Fintype.sum_eq_add D (neighborFace D j) hD_ne (fun E hE => by
    apply Finset.sum_eq_zero; intro i _; rw [hb0 E hE.1 hE.2]; ring)]
  rw [Fintype.sum_eq_single j (fun i hi => by
    rw [hb0 (neighborFace D i) (hne D i) (fun h => hi (hu1 i h))]; ring)]
  rw [Fintype.sum_eq_single j' (fun i hi => by
    rw [hb0 (neighborFace (neighborFace D j) i) (fun h => hi (hu2 i (h.trans hj'.symm))) (hne _ i)]; ring)]
  rw [hj']

section
variable [Fact OrthogonalComplexStructureFacts]

theorem eventually_nhds_complexPairToRealFourSpace {P : ComplexTwoSpace → Prop} {p : ComplexTwoSpace} (h : ∀ᶠ z in 𝓝 p, P z) : ∀ᶠ y in 𝓝 (complexPairToRealFourSpace p), P (realFourSpaceToComplexPair y) := by
  have := continuous_realFourSpaceToComplexPair.tendsto (complexPairToRealFourSpace p); rw [realFourSpaceToComplexPair_complexPairToRealFourSpace] at this; exact this.eventually h

theorem contDiffAt_comp_realFourSpaceToComplexPair {g : ComplexTwoSpace → ℝ} {y : RealFourSpace} (h : ContDiffAt ℝ ∞ g (realFourSpaceToComplexPair y)) : ContDiffAt ℝ ∞ (g ∘ realFourSpaceToComplexPair) y := by
  rw [← coe_complexPairEquivRealFourSpace_symm]; rw [← complexPairEquivRealFourSpace_symm_apply] at h; exact h.comp y complexPairEquivRealFourSpace.symm.contDiff.contDiffAt

theorem isSmoothNear_comp_realFourSpaceToComplexPair_of_isSmoothNear {g : ComplexTwoSpace → ℝ} {p : ComplexTwoSpace} (h : IsSmoothNear g p) : IsSmoothNear (g ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace p) := by
  have h' := eventually_nhds_complexPairToRealFourSpace (P := fun w => ContDiffAt ℝ ∞ g w) h
  filter_upwards [h'] with x hx; exact contDiffAt_comp_realFourSpaceToComplexPair hx

theorem norm_realFourSpaceToComplexPair_le (y : RealFourSpace) : ‖realFourSpaceToComplexPair y‖ ≤ ‖y‖ := by
  rw [Prod.norm_def]; exact max_le (norm_fst_realFourSpaceToComplexPair_le y) (norm_snd_realFourSpaceToComplexPair_le y)

theorem ThirdOrderDerivBoundedOnBall.mono {f : RealFourSpace → ℝ} {δ C C' : ℝ} (h : ThirdOrderDerivBoundedOnBall f δ C) (hC : C ≤ C') : ThirdOrderDerivBoundedOnBall f δ C' := fun y hy =>
  ⟨(h y hy).1, (h y hy).2.1.trans hC, (h y hy).2.2.1.trans hC, (h y hy).2.2.2.trans hC⟩

theorem exists_thirdOrderDerivBoundedOnBall_of_isSmoothNear {Rc : ComplexTwoSpace → ℝ} (hs : IsSmoothNear Rc 0) {P : ComplexTwoSpace → Prop} (hP : ∀ᶠ z in 𝓝 (0 : ComplexTwoSpace), P z) :
    ∃ δ C, 0 < δ ∧ 0 ≤ C ∧ ThirdOrderDerivBoundedOnBall (fun y => Rc (realFourSpaceToComplexPair y) - Rc (realFourSpaceToComplexPair (projSecondComplexCoord y))) δ C ∧
      ThirdOrderDerivBoundedOnBall (fun y => Rc (realFourSpaceToComplexPair y) - Rc (realFourSpaceToComplexPair (projFirstComplexCoord y))) δ C ∧
      ThirdOrderDerivBoundedOnBall (fun y => Rc (realFourSpaceToComplexPair y) - Rc (realFourSpaceToComplexPair (projFirstComplexCoord y)) - Rc (realFourSpaceToComplexPair (projSecondComplexCoord y))) δ C ∧ ∀ z : ComplexTwoSpace, ‖z‖ < δ → P z := by
  obtain ⟨δ0, hδ0, hb⟩ := Metric.eventually_nhds_iff_ball.mp (hs.and hP)
  have r0 : ∀ y ∈ ball (0 : RealFourSpace) δ0, ContDiffAt ℝ ∞ (fun y => Rc (realFourSpaceToComplexPair y)) y := by
    intro y hy
    apply contDiffAt_comp_realFourSpaceToComplexPair (g := Rc)
    apply (hb _ _).1
    rw [mem_ball, dist_zero_right] at hy ⊢; exact lt_of_le_of_lt (norm_realFourSpaceToComplexPair_le y) hy
  have r1 : ∀ y ∈ ball (0 : RealFourSpace) δ0, ContDiffAt ℝ ∞ (fun y => Rc (realFourSpaceToComplexPair (projFirstComplexCoord y))) y := by
    intro y hy
    have : projFirstComplexCoord y ∈ ball (0 : RealFourSpace) δ0 := by
      rw [mem_ball, dist_zero_right] at hy ⊢; exact lt_of_le_of_lt (norm_projFirstComplexCoord_le y) hy
    exact (r0 _ this).comp y projFirstComplexCoord.contDiff.contDiffAt
  have r2 : ∀ y ∈ ball (0 : RealFourSpace) δ0, ContDiffAt ℝ ∞ (fun y => Rc (realFourSpaceToComplexPair (projSecondComplexCoord y))) y := by
    intro y hy
    have : projSecondComplexCoord y ∈ ball (0 : RealFourSpace) δ0 := by
      rw [mem_ball, dist_zero_right] at hy ⊢; exact lt_of_le_of_lt (norm_projSecondComplexCoord_le y) hy
    exact (r0 _ this).comp y projSecondComplexCoord.contDiff.contDiffAt
  have cD : ∀ y ∈ ball (0 : RealFourSpace) δ0, ContDiffAt ℝ ∞ (fun y => Rc (realFourSpaceToComplexPair y) - Rc (realFourSpaceToComplexPair (projSecondComplexCoord y))) y :=
    fun y hy => (r0 y hy).sub (r2 y hy)
  have cE : ∀ y ∈ ball (0 : RealFourSpace) δ0, ContDiffAt ℝ ∞ (fun y => Rc (realFourSpaceToComplexPair y) - Rc (realFourSpaceToComplexPair (projFirstComplexCoord y))) y :=
    fun y hy => (r0 y hy).sub (r1 y hy)
  have cS : ∀ y ∈ ball (0 : RealFourSpace) δ0,
      ContDiffAt ℝ ∞ (fun y => Rc (realFourSpaceToComplexPair y) - Rc (realFourSpaceToComplexPair (projFirstComplexCoord y)) - Rc (realFourSpaceToComplexPair (projSecondComplexCoord y))) y :=
    fun y hy => ((r0 y hy).sub (r1 y hy)).sub (r2 y hy)
  obtain ⟨C1, h1, b1⟩ := exists_bound_fderiv_upto_three_on_half_ball cD
  obtain ⟨C2, h2, b2⟩ := exists_bound_fderiv_upto_three_on_half_ball cE
  obtain ⟨C3, h3, b3⟩ := exists_bound_fderiv_upto_three_on_half_ball cS
  have hsub : ball (0 : RealFourSpace) (δ0 / 2) ⊆ ball 0 δ0 := ball_subset_ball (by linarith)
  have B1 : ThirdOrderDerivBoundedOnBall (fun y => Rc (realFourSpaceToComplexPair y) - Rc (realFourSpaceToComplexPair (projSecondComplexCoord y))) (δ0 / 2) C1 := fun y hy => ⟨cD y (hsub hy), (b1 y hy).2⟩
  have B2 : ThirdOrderDerivBoundedOnBall (fun y => Rc (realFourSpaceToComplexPair y) - Rc (realFourSpaceToComplexPair (projFirstComplexCoord y))) (δ0 / 2) C2 := fun y hy => ⟨cE y (hsub hy), (b2 y hy).2⟩
  have B3' : ThirdOrderDerivBoundedOnBall (fun y => Rc (realFourSpaceToComplexPair y) - Rc (realFourSpaceToComplexPair (projFirstComplexCoord y)) - Rc (realFourSpaceToComplexPair (projSecondComplexCoord y))) (δ0 / 2) C3 :=
    fun y hy => ⟨cS y (hsub hy), (b3 y hy).2⟩
  refine ⟨δ0 / 2, C1 + C2 + C3, by linarith, by linarith, B1.mono (by linarith), B2.mono (by linarith),
    B3'.mono (by linarith), fun z hz => (hb z ?_).2⟩
  rw [mem_ball, dist_zero_right]; linarith

variable [Fact ComplexSecondDerivCalculus] [Fact HolomorphicMapCalculus]

theorem inner_complexSymmProduct_fderiv_of_eq_neg_mul_log_norm {Φ : ComplexTwoSpace → ComplexTwoSpace} {z : ComplexTwoSpace} (hΦ : AnalyticAt ℂ Φ z) {lam : ComplexTwoSpace → ℝ} (hl : IsSmoothNear lam (Φ z))
    (h : ComplexTwoSpace →L[ℂ] ℂ) (hz : h z ≠ 0) (m : ℝ)
    (hev : ∀ᶠ z' in 𝓝 z, lam (Φ z') = -m * Real.log ‖h z'‖) (w : RealFourSpace) :
    ⟪complexSymmProduct (fderiv ℝ (lam ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace (Φ z))) (fderiv ℝ (lam ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace (Φ z)))
      (fderiv ℝ (realMapOfComplexPairMap Φ) (complexPairToRealFourSpace z) w), fderiv ℝ (realMapOfComplexPairMap Φ) (complexPairToRealFourSpace z) w⟫ =
      m ^ 2 * (‖h (realFourSpaceToComplexPair w)‖ ^ 2 / ‖h z‖ ^ 2) / 2 := by
  set x := complexPairToRealFourSpace z with hx
  have hxz : realFourSpaceToComplexPair x = z := realFourSpaceToComplexPair_complexPairToRealFourSpace z
  have hm := (Fact.out : HolomorphicMapCalculus).smooth_complexLinear_realMap_of_analyticAt (Φ := Φ) (x := x) (by rwa [hxz])
  have hJ : ∀ w, fderiv ℝ (realMapOfComplexPairMap Φ) x (complexStructure w) = complexStructure (fderiv ℝ (realMapOfComplexPairMap Φ) x w) := hm.2.1.self_of_nhds
  have hval : realMapOfComplexPairMap Φ x = complexPairToRealFourSpace (Φ z) := by simp only [realMapOfComplexPairMap, Function.comp, hxz]
  have dl : DifferentiableAt ℝ (lam ∘ realFourSpaceToComplexPair) (realMapOfComplexPairMap Φ x) := by rw [hval]; exact differentiableAt_of_isSmoothNear (isSmoothNear_comp_realFourSpaceToComplexPair_of_isSmoothNear hl)
  have dΦ : DifferentiableAt ℝ (realMapOfComplexPairMap Φ) x := hm.1.self_of_nhds.differentiableAt (by simp)
  have hc := dl.hasFDerivAt.comp x dΦ.hasFDerivAt
  have hz' : h (realFourSpaceToComplexPair x) ≠ 0 := by rwa [hxz]
  obtain ⟨sl, -, dd⟩ := isSmoothNear_and_complexSecondDeriv_eq_zero_logNormCoordinate h hz'
  have ev : (lam ∘ realFourSpaceToComplexPair) ∘ realMapOfComplexPairMap Φ =ᶠ[𝓝 x] fun y => -m * logNormCoordinate h y := by
    filter_upwards [eventually_nhds_complexPairToRealFourSpace hev] with y hy
    simp only [realMapOfComplexPairMap, Function.comp, realFourSpaceToComplexPair_complexPairToRealFourSpace]; exact hy
  have key : (fderiv ℝ (lam ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace (Φ z))) ∘L (fderiv ℝ (realMapOfComplexPairMap Φ) x) = -m • fderiv ℝ (logNormCoordinate h) x := by
    rw [← hval, ← hc.fderiv, ev.fderiv_eq, fderiv_const_mul (differentiableAt_of_isSmoothNear sl)]
  have k1 : ∀ w, fderiv ℝ (lam ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace (Φ z)) (fderiv ℝ (realMapOfComplexPairMap Φ) x w) = -m * fderiv ℝ (logNormCoordinate h) x w := by
    intro w
    have := congrArg (fun L => L w) key
    simpa using this
  rw [(Fact.out : ComplexSecondDerivCalculus).inner_complexSymmProduct_apply, ← hJ, k1, k1, ← hxz, ← dd w]
  ring
end

end MonopoleEquations.CornerOverlapCorrection
