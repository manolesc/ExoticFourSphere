import MonopoleEquations.TimeFunctionCharts.PeriodicChartLatticeRelations
open scoped ContDiff Topology Real ComplexConjugate Manifold
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.PeriodicChartGeometry
open MonopoleEquations MonopoleEquations.BubbleGluing

section
variable (c : ConstantChoice) (g : GluingData) (be : ℂ → ℝ) (S : StepFunctionPair) (cW y : ℝ)

theorem geometricChart_zero (x : RealFourSpace) : geometricChart c g be S cW y x 0 = -(c.lengthOffset + geometricDepth c g be S cW y x) := by simp [geometricChart]
theorem geometricChart_one (x : RealFourSpace) : geometricChart c g be S cW y x 1 = x 1 := by simp [geometricChart]

theorem isSmoothNear_geometricChart (hO : IsOpen (chartCuspComplement g))
    (hC : ContDiffOn ℝ ∞ (fun p : ℝ × RealFourSpace => geometricChart c g be S cW p.1 p.2) (univ ×ˢ chartCuspComplement g))
    (x : RealFourSpace) (hx : x ∈ chartCuspComplement g) : IsSmoothNear (geometricChart c g be S cW y) x := by
  filter_upwards [hO.mem_nhds hx] with x' hx'
  have := hC.contDiffAt (x := (y, x')) (prod_mem_nhds univ_mem (hO.mem_nhds hx'))
  exact this.comp x' ((contDiffAt_const (c := y)).prodMk contDiffAt_id)

variable {c g be S cW y}

theorem lt_collarHeight_iff_and_eq_collarHeight_iff
    (hmono : ∀ x ∈ chartCuspComplement g, ∀ x', secondComplexCoordinate x' = secondComplexCoordinate x → (x 0 < x' 0 ↔ geometricChart c g be S cW y x 0 < geometricChart c g be S cW y x' 0))
    (hlast : ∀ x ∈ chartCuspComplement g, |x 0 / lengthScale c g.depth| ≤ 1 / 2 - 1 / 10 ^ 5 → c.lengthOffset + geometricDepth c g be S cW y x + be (secondComplexCoordinate x) / 2 =
        widthScale c g.depth cW y (be (secondComplexCoordinate x)) * (1 / 2 - x 0 / lengthScale c g.depth))
    (hML : 0 < lengthScale c g.depth) (x : RealFourSpace) (hx : x ∈ chartCuspComplement g) (h : ℝ)
    (hh : |collarHeight c g.depth h / lengthScale c g.depth| ≤ 1 / 2 - 1 / 10 ^ 5) :
    (x 0 < collarHeight c g.depth h ↔
      widthScale c g.depth cW y (be (secondComplexCoordinate x)) * (1 / 2 - TubeModelGeometry.arctanSinh h / π) < c.lengthOffset + geometricDepth c g be S cW y x + be (secondComplexCoordinate x) / 2) ∧
    (x 0 = collarHeight c g.depth h ↔
      c.lengthOffset + geometricDepth c g be S cW y x + be (secondComplexCoordinate x) / 2 = widthScale c g.depth cW y (be (secondComplexCoordinate x)) * (1 / 2 - TubeModelGeometry.arctanSinh h / π)) := by
  set x' : RealFourSpace := WithLp.toLp 2 ![collarHeight c g.depth h, x 1, x 2, x 3] with hx'd
  have hz' : secondComplexCoordinate x' = secondComplexCoordinate x := by simp [x', secondComplexCoordinate, realFourSpaceToComplexPair]
  have hx' : x' ∈ chartCuspComplement g := by show secondComplexCoordinate x' ∈ g.cuspComplement; rw [hz']; exact hx
  have h0' : x' 0 = collarHeight c g.depth h := by simp [x']
  have hL' := hlast x' hx' (by rw [h0']; exact hh)
  rw [hz', h0'] at hL'
  have hq : collarHeight c g.depth h / lengthScale c g.depth = TubeModelGeometry.arctanSinh h / π := by
    unfold collarHeight; field_simp
  rw [hq] at hL'
  have m1 := hmono x hx x' hz'
  have m2 := hmono x' hx' x hz'.symm
  rw [geometricChart_zero, geometricChart_zero, h0'] at m1 m2
  rw [← hL']
  constructor
  · rw [m1]; constructor <;> intro H <;> linarith
  · rcases lt_trichotomy (x 0) (collarHeight c g.depth h) with H | H | H
    · have := m1.mp H; constructor <;> intro H2 <;> linarith
    · have n1 : ¬ (-(c.lengthOffset + geometricDepth c g be S cW y x) < -(c.lengthOffset + geometricDepth c g be S cW y x')) :=
        fun h' => absurd (m1.mpr h') (by linarith)
      have n2 : ¬ (-(c.lengthOffset + geometricDepth c g be S cW y x') < -(c.lengthOffset + geometricDepth c g be S cW y x)) :=
        fun h' => absurd (m2.mpr h') (by linarith)
      rw [not_lt] at n1 n2
      constructor <;> intro _ <;> linarith
    · have := m2.mp H; constructor <;> intro H2 <;> linarith

theorem lt_logConformalFactor_iff_lt_geometricDepth
    (hmono : ∀ x ∈ chartCuspComplement g, ∀ x', secondComplexCoordinate x' = secondComplexCoordinate x → (x 0 < x' 0 ↔ geometricChart c g be S cW y x 0 < geometricChart c g be S cW y x' 0))
    (hdl : ∀ x ∈ chartCuspComplement g, logConformalFactor c g x ≤ g.depth / 10 ^ 7 ∨ cW * g.depth ≤ c.lengthOffset + be (secondComplexCoordinate x) →
      geometricDepth c g be S cW y x = logConformalFactor c g x)
    (x : RealFourSpace) (hx : x ∈ chartCuspComplement g) (t : ℝ) (ht : t ≤ g.depth / 10 ^ 7) :
    t < logConformalFactor c g x ↔ c.lengthOffset + t < c.lengthOffset + geometricDepth c g be S cW y x := by
  set x' : RealFourSpace := WithLp.toLp 2 ![piecewiseDepth c g (secondComplexCoordinate x) - t, x 1, x 2, x 3] with hx'd
  have hz' : secondComplexCoordinate x' = secondComplexCoordinate x := by simp [x', secondComplexCoordinate, realFourSpaceToComplexPair]
  have hx' : x' ∈ chartCuspComplement g := by show secondComplexCoordinate x' ∈ g.cuspComplement; rw [hz']; exact hx
  have h0' : x' 0 = piecewiseDepth c g (secondComplexCoordinate x) - t := by simp [x']
  have hl' : logConformalFactor c g x' = t := by simp only [logConformalFactor, hz', h0']; ring
  have hd' : geometricDepth c g be S cW y x' = t := by rw [hdl x' hx' (Or.inl (by rw [hl']; exact ht)), hl']
  have m1 := hmono x hx x' hz'
  rw [geometricChart_zero, geometricChart_zero, h0', hd'] at m1
  unfold logConformalFactor
  constructor
  · intro H; have := m1.mp (by linarith); linarith
  · intro H; have := m1.mpr (by linarith); linarith
end

theorem geometricProperties_of_largeParameters (a : DeformationData) (C₁ : ℝ) (hB : LargeParameters a C₁) (hS : ScheduleProperties a) (hH : CollarHeightSpec) : GeometricProperties a := by
  obtain ⟨hok, -, hN12, -, hLA, hκL, hKB⟩ := hB
  obtain ⟨hCB, -, hC, hC1, hR, -, -, hA, hκ0, hκ8⟩ := hok.constant_bounds
  have hy : ∀ s, 0 ≤ a.constantData.widthExponent (DeformationData.widthParameter s) := fun s => (hS.2.2.2.2.2.2.2.2.2 s).1
  have hA' : 1 ≤ a.constantData.constants.lengthOffset := hA
  have hLA' : 1000 * a.constantData.constants.lengthOffset ≤ a.constantData.gluing.depth := hLA
  have hL1 : 1 < a.constantData.gluing.depth := by linarith
  have hAK : a.constantData.constants.lengthOffset ≤ a.constantData.kappa * √a.constantData.gluing.depth := by
    have h1 := hKB 0 (1 / 2) (by norm_num)
    rw [Real.rpow_zero, mul_one, ← Real.sqrt_eq_rpow] at h1
    have hN0 : 0 ≤ a.constant * (a.capRadius + 8) + a.defaultRadius + 30 := by nlinarith
    have he := Real.one_le_exp hN0
    have : a.lengthOffset ≤ a.dominatingConstant C₁ := by unfold DeformationData.dominatingConstant; nlinarith
    exact this.trans h1
  have base := hok.baseGeometry
  have hML : 0 < lengthScale a.constantData.constants a.constantData.gluing.depth := by unfold lengthScale; linarith
  obtain ⟨hZO, hThC, hDy⟩ := hok.depth_estimate a.stepFunctions a.constantData.kappa hκL (by linarith)
  have Dx := fun s => (hDy _ (hy s)).2
  refine ⟨?_, existsUnique_isReflection _, fun z z' h => isReflection_symm _ h,
    fun x x' x'' h => ⟨isFoldRelated_symm _ h, fun h' => isFoldRelated_unique _ h h'⟩,
    fun x x' h => ⟨isDeckRelated_symm _ h, fun x'' h' => isDeckRelated_trans _ h h'⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro σ hσ m
    exact periods_neg_two_mul_eq_mul a.constantData.gluing a.constantData.baseData σ _ (fun j k z hz => ⟨(base.lattice_translate_coord_add σ j k z hz).1, (base.lattice_translate_coord_add σ j k z hz).2.1⟩)
      (a.collar.collarMap (0, 0)) (base.collar.mem_cuspComplementBoundedLog 0 0 (by norm_num)).1 (base.length_bounds_and_period σ hσ).2.2.2.1 m
  · intro x hx x' hd
    obtain ⟨j, k, m, hxx⟩ := hd
    have e0 : x' 0 = x 0 := by
      have := congrArg (fun p : ℂ × ℂ => p.1.re) hxx
      simpa [realFourSpaceToComplexPair] using this
    have ez : secondComplexCoordinate x' = secondComplexCoordinate x + a.constantData.gluing.torusLattice j k := by
      have := congrArg Prod.snd hxx
      simpa [secondComplexCoordinate] using this
    have hlam : logConformalFactor a.constantData.constants a.constantData.gluing x' = logConformalFactor a.constantData.constants a.constantData.gluing x := by
      unfold logConformalFactor; rw [e0, ez, ((hok.lowest_order_estimate.2.2.2 _ hx).1 j k)]
    have hdk : IsDeckRelated a.constantData.gluing x x' := ⟨j, k, m, hxx⟩
    refine ⟨e0, hlam, fun s => ?_, fun hU => ?_, fun hU => ?_⟩
    · have := (Dx s x hx).2.2.2.2.1 x' hdk
      simp only [BubblingData.height]
      show -(geometricChart a.constantData.constants a.constantData.gluing a.constantData.baseData.depth a.stepFunctions a.constantData.kappa (a.constantData.widthExponent (DeformationData.widthParameter s)) x' 0) =
        -(geometricChart a.constantData.constants a.constantData.gluing a.constantData.baseData.depth a.stepFunctions a.constantData.kappa (a.constantData.widthExponent (DeformationData.widthParameter s)) x 0)
      rw [this]; simp [e0]
    · obtain ⟨h1, h2, h3⟩ := hU
      exact ⟨by rw [ez]; exact (base.lattice_translate_coord_add 0 j k _ h1).1, by rw [e0]; exact h2, by rw [hlam]; exact h3⟩
    · obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hU
      refine ⟨⟨by rw [ez]; exact (base.lattice_translate_coord_add 0 j k _ h1).1, by rw [e0]; exact h2, by rw [hlam]; exact h3⟩,
        fun y hy hr => h4 y hy ?_⟩
      have hds := isDeckRelated_symm _ hdk
      rcases hr with hr | ⟨x'', hf, hr⟩
      · exact Or.inl (isDeckRelated_trans _ hr hds)
      · exact Or.inr ⟨x'', hf, isDeckRelated_trans _ hr hds⟩
  · intro s x hx
    have D := Dx s x hx
    have hbe : a.constantData.baseDepth (a.pathGeometricChart s x) = a.constantData.baseData.depth (secondComplexCoordinate x) := by
      show a.constantData.baseData.depth (secondComplexCoordinate (geometricChart a.constantData.constants a.constantData.gluing a.constantData.baseData.depth a.stepFunctions a.constantData.kappa (a.constantData.widthExponent (DeformationData.widthParameter s)) x)) = _; rw [D.1]
    have hah : BubblingData.height (a.pathGeometricChart s x) = a.lengthOffset + geometricDepth a.constantData.constants a.constantData.gluing a.constantData.baseData.depth a.stepFunctions a.constantData.kappa (a.constantData.widthExponent (DeformationData.widthParameter s)) x := by
      simp only [BubblingData.height, DeformationData.pathGeometricChart, geometricChart_zero, DeformationData.lengthOffset]; ring
    have hMM : a.constantData.widthAt (DeformationData.widthParameter s) (a.pathGeometricChart s x) = widthScale a.constantData.constants a.constantData.gluing.depth a.constantData.kappa (a.constantData.widthExponent (DeformationData.widthParameter s)) (a.constantData.baseData.depth (secondComplexCoordinate x)) := by
      show a.constantData.widthOfDepth _ (a.constantData.baseDepth (a.pathGeometricChart s x)) = _; rw [hbe]; rfl
    have hXX : a.constantData.shiftedHeight (a.pathGeometricChart s x) =
        a.constantData.constants.lengthOffset + geometricDepth a.constantData.constants a.constantData.gluing a.constantData.baseData.depth a.stepFunctions a.constantData.kappa (a.constantData.widthExponent (DeformationData.widthParameter s)) x + a.constantData.baseData.depth (secondComplexCoordinate x) / 2 := by
      simp only [BubblingData.shiftedHeight]; rw [hah, hbe]; rfl
    have hmono := fun x hx => (Dx s x hx).2.2.2.1
    have hdl := fun x hx => (Dx s x hx).2.2.2.2.2.2.1
    have hlast := fun x hx => (Dx s x hx).2.2.2.2.2.2.2
    refine ⟨D.1, geometricChart_one _ _ _ _ _ _ x, hbe, isSmoothNear_geometricChart _ _ _ _ _ _ hZO hThC x hx, ?_, fun h hh => ?_, fun t ht => ?_,
      fun hl => ?_⟩
    · exact two_mul_depth_le_widthOfDepth a.constantData _ _ (by linarith) (by linarith) (hy s)
    · rw [hMM, hXX]
      exact lt_collarHeight_iff_and_eq_collarHeight_iff hmono hlast hML x hx h (((hH a.constantData.constants a.constantData.gluing.depth hA' hLA').2.1 h).2.2.2.1 hh)
    · rw [hah]; exact lt_logConformalFactor_iff_lt_geometricDepth hmono hdl x hx t ht
    · rw [hah, D.2.2.2.2.2.2.1 (Or.inl hl)]
  · intro p hp; exact widthOfDepth_zero_of_one_le a.constantData p hp hL1 (by linarith) hAK
  · intro p b hp; exact widthOfDepth_of_nonpos a.constantData p b hp
  · intro p b hb hAb; exact widthOfDepth_eq_widthOfDepth_zero a.constantData p b hL1 (by linarith) hb hAb
  · intro σ hσ z hz; exact isInvertible_fderiv_coord base σ hσ z hz

end MonopoleEquations.PeriodicChartGeometry

namespace MonopoleEquations.BubbleGluing
theorem geometricPropertiesForAdmissible [Fact LargeParametersForAdmissible] [Fact SchedulePropertiesHold] [Fact CollarHeightSpec] : GeometricPropertiesForAdmissible :=
  HoldsForAdmissibleData.mono (HoldsForAdmissibleData.and_const (Fact.out : LargeParametersForAdmissible) (Fact.out : SchedulePropertiesHold))
    fun a _ _ _ _ h => MonopoleEquations.PeriodicChartGeometry.geometricProperties_of_largeParameters a h.1.choose h.1.choose_spec h.2 Fact.out
instance instFactGeometricPropertiesForAdmissible [Fact LargeParametersForAdmissible] [Fact SchedulePropertiesHold] [Fact CollarHeightSpec] : Fact GeometricPropertiesForAdmissible :=
  ⟨geometricPropertiesForAdmissible⟩
end MonopoleEquations.BubbleGluing
