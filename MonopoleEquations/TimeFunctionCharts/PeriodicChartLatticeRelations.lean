import MonopoleEquations.TimeFunctionCharts.BubbleGluingConditions
open scoped ContDiff Topology Real ComplexConjugate Manifold
open Set Metric Filter FourManifoldQuotient
noncomputable section

namespace MonopoleEquations.PeriodicChartGeometry
open MonopoleEquations MonopoleEquations.BubbleGluing

theorem torusLattice_add (g : GluingData) (j k j' k' : ℤ) : g.torusLattice (j + j') (k + k') = g.torusLattice j k + g.torusLattice j' k' := by
  simp only [GluingData.torusLattice]; push_cast; ring
theorem torusLattice_neg (g : GluingData) (j k : ℤ) : g.torusLattice (-j) (-k) = -g.torusLattice j k := by
  simp only [GluingData.torusLattice]; push_cast; ring
theorem torusLattice_neg_two_mul (g : GluingData) (m : ℤ) : g.torusLattice (-m) (2 * m) = (m : ℂ) * g.torusLattice (-1) 2 := by
  simp only [GluingData.torusLattice]; push_cast; ring
theorem torusLattice_one_neg_two (g : GluingData) : g.torusLattice 1 (-2) = -g.torusLattice (-1) 2 := by
  simp only [GluingData.torusLattice]; push_cast; ring

theorem realFourSpaceToComplexPair_injective {x y : RealFourSpace} (h : realFourSpaceToComplexPair x = realFourSpaceToComplexPair y) : x = y := by
  simp only [realFourSpaceToComplexPair, Prod.mk.injEq, Complex.mk.injEq] at h
  ext i; fin_cases i <;> simp [h]

theorem periods_neg_two_mul_eq_mul (g : GluingData) (B : BaseDataFamily) (σ : ℝ) (c : ℂ)
    (hdeck : ∀ j k, ∀ z ∈ g.cuspComplement, z + g.torusLattice j k ∈ g.cuspComplement ∧ (B.baseData σ).coord (z + g.torusLattice j k) = (B.baseData σ).coord z + B.periods σ j k)
    (z0 : ℂ) (hz0 : z0 ∈ g.cuspComplement) (h1 : B.periods σ (-1) 2 = c) (m : ℤ) : B.periods σ (-m) (2 * m) = m * c := by
  have P : ∀ m : ℤ, ∀ z ∈ g.cuspComplement, (B.baseData σ).coord (z + m * g.torusLattice (-1) 2) = (B.baseData σ).coord z + m * c := by
    intro m
    induction m using Int.induction_on with
    | zero => intro z _; simp
    | succ n ih =>
      intro z hz
      obtain ⟨hz1, hZ1⟩ := hdeck (-1) 2 z hz
      have := ih _ hz1
      rw [h1] at hZ1
      have e : z + ((n + 1 : ℤ) : ℂ) * g.torusLattice (-1) 2 = z + g.torusLattice (-1) 2 + ((n : ℤ) : ℂ) * g.torusLattice (-1) 2 := by
        push_cast; ring
      rw [e, this, hZ1]; push_cast; ring
    | pred n ih =>
      intro z hz
      obtain ⟨hz1, -⟩ := hdeck 1 (-2) z hz
      rw [torusLattice_one_neg_two] at hz1
      obtain ⟨-, hZ2⟩ := hdeck (-1) 2 _ hz1
      have := ih _ hz1
      rw [h1, neg_add_cancel_right] at hZ2
      have e : z + ((-(n : ℤ) - 1 : ℤ) : ℂ) * g.torusLattice (-1) 2 = z + -g.torusLattice (-1) 2 + ((-(n:ℤ) : ℤ) : ℂ) * g.torusLattice (-1) 2 := by
        push_cast; ring
      rw [e, this]
      have : (B.baseData σ).coord (z + -g.torusLattice (-1) 2) = (B.baseData σ).coord z - c := by rw [hZ2]; ring
      rw [this]; push_cast; ring
  obtain ⟨-, hZ⟩ := hdeck (-m) (2 * m) z0 hz0
  have := P m z0 hz0
  rw [torusLattice_neg_two_mul] at hZ
  rw [hZ] at this
  linear_combination this

theorem areaCoord_add_int_mul_depth (g : GluingData) (s : ℝ) (n : ℤ) : g.areaCoord (s + n * g.depth) = g.areaCoord s + n := by
  induction n using Int.induction_on generalizing s with
  | zero => simp
  | succ n ih =>
    have e : s + ((n + 1 : ℤ) : ℝ) * g.depth = (s + g.depth) + ((n : ℤ) : ℝ) * g.depth := by push_cast; ring
    rw [e, ih, g.areaCoord_add_depth]; push_cast; ring
  | pred n ih =>
    have e : s + ((-(n : ℤ) - 1 : ℤ) : ℝ) * g.depth = (s - g.depth) + ((-(n : ℤ) : ℤ) : ℝ) * g.depth := by push_cast; ring
    have h2 := g.areaCoord_add_depth (s - g.depth)
    rw [sub_add_cancel] at h2
    rw [e, ih]; push_cast; linarith

theorem areaCoord_strictMono (g : GluingData) : StrictMono g.areaCoord := strictMono_of_deriv_pos g.deriv_areaCoord_pos

theorem areaCoord_surjective (g : GluingData) : Function.Surjective g.areaCoord := by
  intro y
  have hc : Continuous g.areaCoord := g.contDiff_areaCoord.continuous
  have h1 := areaCoord_add_int_mul_depth g 0 (⌊y - g.areaCoord 0⌋)
  have h2 := areaCoord_add_int_mul_depth g 0 (⌈y - g.areaCoord 0⌉)
  have := intermediate_value_univ (0 + (⌊y - g.areaCoord 0⌋ : ℤ) * g.depth) (0 + (⌈y - g.areaCoord 0⌉ : ℤ) * g.depth) hc
  rw [h1, h2] at this
  exact this ⟨by linarith [Int.floor_le (y - g.areaCoord 0)], by linarith [Int.le_ceil (y - g.areaCoord 0)]⟩

theorem existsUnique_isReflection (g : GluingData) (z : ℂ) : ∃! z', g.IsReflection z z' := by
  obtain ⟨r, hr⟩ := areaCoord_surjective g (-g.areaCoord z.re - g.twists.angularTwist z.im)
  refine ⟨⟨r, z.im⟩, ⟨rfl, hr⟩, fun w hw => ?_⟩
  obtain ⟨h1, h2⟩ := hw
  have : w.re = r := (areaCoord_strictMono g).injective (by rw [h2, hr])
  exact Complex.ext this h1

theorem isReflection_symm (g : GluingData) {z z' : ℂ} (h : g.IsReflection z z') : g.IsReflection z' z := by
  obtain ⟨h1, h2⟩ := h
  exact ⟨h1.symm, by rw [h1]; linarith⟩

theorem isFoldRelated_symm (g : GluingData) {x x' : RealFourSpace} (h : IsFoldRelated g x x') : IsFoldRelated g x' x := by
  obtain ⟨h1, h2⟩ := h
  exact ⟨by rw [h1]; simp, isReflection_symm g h2⟩

theorem isFoldRelated_unique (g : GluingData) {x x' x'' : RealFourSpace} (h : IsFoldRelated g x x') (h' : IsFoldRelated g x x'') : x'' = x' := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h1', h2'⟩ := h'
  obtain ⟨w, -, hw⟩ := existsUnique_isReflection g (realFourSpaceToComplexPair x).2
  apply realFourSpaceToComplexPair_injective
  exact Prod.ext (by rw [h1, h1']) (by rw [hw _ h2, hw _ h2'])

theorem isDeckRelated_symm (g : GluingData) {x x' : RealFourSpace} (h : IsDeckRelated g x x') : IsDeckRelated g x' x := by
  obtain ⟨j, k, m, hx⟩ := h
  refine ⟨-j, -k, -m, ?_⟩
  rw [hx, torusLattice_neg]; push_cast
  exact Prod.ext (by simp) (by simp)

theorem isDeckRelated_trans (g : GluingData) {x x' x'' : RealFourSpace} (h : IsDeckRelated g x x') (h' : IsDeckRelated g x' x'') : IsDeckRelated g x x'' := by
  obtain ⟨j, k, m, hx⟩ := h
  obtain ⟨j', k', m', hx'⟩ := h'
  refine ⟨j + j', k + k', m + m', ?_⟩
  rw [hx', hx, torusLattice_add]; push_cast
  exact Prod.ext (by simp; ring) (by simp; ring)

theorem isInvertible_of_surjective {f : ℂ →L[ℝ] ℂ} (h : Function.Surjective f) : f.IsInvertible := by
  have hinj : Function.Injective f :=
    (LinearMap.injective_iff_surjective (f := (f : ℂ →ₗ[ℝ] ℂ))).mpr h
  exact ⟨(LinearEquiv.ofBijective (f : ℂ →ₗ[ℝ] ℂ) ⟨hinj, h⟩).toContinuousLinearEquiv, by ext; rfl⟩

theorem smoothStep_log_ratio_eq_one (K : BubblingData) (b : ℝ) (hL : 1 < K.gluing.depth) (hb : 0 < K.constants.lengthOffset + b)
    (h : K.constants.lengthOffset + b ≤ K.kappa * √K.gluing.depth) :
    BubbleGluing.smoothStep (Real.log (K.kappa * K.gluing.depth / (K.constants.lengthOffset + b)) / (Real.log K.gluing.depth / 2)) = 1 := by
  show Real.smoothTransition _ = 1
  apply Real.smoothTransition.one_of_one_le
  have hl : 0 < Real.log K.gluing.depth / 2 := by have := Real.log_pos hL; linarith
  rw [one_le_div hl, ← Real.log_sqrt (by linarith)]
  have hs : 0 < √K.gluing.depth := Real.sqrt_pos.mpr (by linarith)
  apply Real.log_le_log hs
  rw [le_div_iff₀ hb]
  have := Real.mul_self_sqrt (show 0 ≤ K.gluing.depth by linarith)
  nlinarith [mul_le_mul_of_nonneg_left h hs.le]

theorem widthOfDepth_of_nonpos (K : BubblingData) (p b : ℝ) (hp : p ≤ 0) : K.widthOfDepth p b = K.fullWidth := by
  simp [BubblingData.widthOfDepth, BubblingData.widthExponent, Real.smoothTransition.zero_of_nonpos hp]

theorem widthOfDepth_eq_widthOfDepth_zero (K : BubblingData) (p b : ℝ) (hL : 1 < K.gluing.depth) (hA : 0 < K.constants.lengthOffset) (hb0 : 0 ≤ b)
    (h : K.constants.lengthOffset + b ≤ K.kappa * √K.gluing.depth) : K.widthOfDepth p b = K.widthOfDepth p 0 := by
  simp only [BubblingData.widthOfDepth]
  rw [smoothStep_log_ratio_eq_one K b hL (by linarith) h, smoothStep_log_ratio_eq_one K 0 hL (by linarith) (by linarith)]

theorem widthOfDepth_zero_of_one_le (K : BubblingData) (p : ℝ) (hp : 1 ≤ p) (hL : 1 < K.gluing.depth) (hA : 0 < K.constants.lengthOffset)
    (h : K.constants.lengthOffset ≤ K.kappa * √K.gluing.depth) : K.widthOfDepth p 0 = K.fullWidth * K.gluing.depth ^ 3 := by
  simp only [BubblingData.widthOfDepth, BubblingData.widthExponent]
  have hp1 : BubbleGluing.smoothStep p = 1 := Real.smoothTransition.one_of_one_le hp
  rw [smoothStep_log_ratio_eq_one K 0 hL (by linarith) (by linarith), hp1, mul_one, mul_one,
    show 3 * Real.log K.gluing.depth = Real.log (K.gluing.depth ^ 3) by rw [Real.log_pow]; norm_num,
    Real.exp_log (by positivity)]

theorem two_mul_depth_le_widthOfDepth (K : BubblingData) (p b : ℝ) (hL : 0 ≤ K.gluing.depth) (hA : 0 ≤ K.constants.lengthOffset) (hy : 0 ≤ K.widthExponent p) :
    2 * K.gluing.depth ≤ K.widthOfDepth p b := by
  simp only [BubblingData.widthOfDepth, BubblingData.fullWidth]
  have h1 : 1 ≤ Real.exp (K.widthExponent p * BubbleGluing.smoothStep (Real.log (K.kappa * K.gluing.depth / (K.constants.lengthOffset + b)) / (Real.log K.gluing.depth / 2))) :=
    Real.one_le_exp (mul_nonneg hy (Real.smoothTransition.nonneg _))
  nlinarith

theorem isInvertible_fderiv_coord {c : ConstantChoice} {g : GluingData} {D : ℝ × ℝ → ℂ} {B : BaseDataFamily} {C : ℝ} (base : BaseGeometry c g D B C) (σ : ℝ)
    (hσ : σ ∈ Icc 0 (B.deformationTime + 1)) (z : ℂ) (hz : z ∈ g.cuspComplementBoundedLog) : (fderiv ℝ (B.baseData σ).coord z).IsInvertible := by
  obtain ⟨m, ψ, Zh, ph, Uh, bh, κ, hC, -⟩ := base.exists_chart σ hσ z hz
  have hW : σ ∈ (if σ ≤ B.deformationTime then Icc (σ - 1) (min (σ + 1) B.deformationTime) else {σ}) := by
    split_ifs with h
    · exact ⟨by linarith, le_min (by linarith) h⟩
    · rfl
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  obtain ⟨G, hh, hGa, hG', -, hψ, hev⟩ := hC.carriesHolomorphicallyAt σ hW 0 h0
  have hZh : Zh (σ, 0) = 0 := hC.coord_base_eq 0 h0
  have hGa' : AnalyticAt ℂ G 0 := by simpa [hZh] using hGa
  have hG0 : deriv G 0 ≠ 0 := by simpa [hZh] using hG'
  have hev2 : (fun y => (B.baseData σ).coord (ψ y)) =ᶠ[𝓝 0] G := by
    filter_upwards [hev, ball_mem_nhds (0 : ℂ) one_pos] with y hy hyb
    rw [hy.1]; congr 1; exact hC.coord_base_eq y hyb
  have hzb : z ∈ g.cuspComplement := hz.1
  have hZd : DifferentiableAt ℝ (B.baseData σ).coord z := by
    have h1 := base.contDiffOn_coord.contDiffAt (x := (σ, z)) (prod_mem_nhds univ_mem (base.isOpen_cuspComplement.mem_nhds hzb))
    have h2 := h1.comp z ((contDiffAt_const (c := σ)).prodMk contDiffAt_id)
    exact h2.differentiableAt (by simp)
  have hψd : DifferentiableAt ℝ ψ 0 := (hψ.self_of_nhds).differentiableAt (by simp)
  have hψ0 : ψ 0 = z := hC.map_zero
  have hGd : HasFDerivAt G ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv G 0)).restrictScalars ℝ) 0 :=
    hGa'.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have hcomp : HasFDerivAt (fun y => (B.baseData σ).coord (ψ y)) ((fderiv ℝ (B.baseData σ).coord z).comp (fderiv ℝ ψ 0)) 0 := by
    rw [← hψ0] at hZd ⊢; exact hZd.hasFDerivAt.comp 0 hψd.hasFDerivAt
  have huniq := hcomp.unique (hGd.congr_of_eventuallyEq hev2)
  apply isInvertible_of_surjective
  intro w
  refine ⟨fderiv ℝ ψ 0 (w / deriv G 0), ?_⟩
  have := congrArg (fun f : ℂ →L[ℝ] ℂ => f (w / deriv G 0)) huniq
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply, smul_eq_mul] at this
  rw [this]; field_simp

end MonopoleEquations.PeriodicChartGeometry
