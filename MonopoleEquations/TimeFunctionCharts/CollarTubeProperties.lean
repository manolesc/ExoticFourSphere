import MonopoleEquations.TimeFunctionCharts.BubbleGluingConditions
open scoped ContDiff Topology Real ComplexConjugate Manifold
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.CollarTubeProperties
open MonopoleEquations.BubbleGluing

theorem realFourSpaceToComplexPair_complexPairToRealFourSpace (z : ℂ × ℂ) : realFourSpaceToComplexPair (complexPairToRealFourSpace z) = z := by
  rcases z with ⟨z1, z2⟩
  simp [realFourSpaceToComplexPair, complexPairToRealFourSpace]

theorem evenCoordsToComplex_negPlaneInvolution (y : RealFourSpace) : TubeModelGeometry.evenCoordsToComplex (TubeModelGeometry.negPlaneInvolution y) = -TubeModelGeometry.evenCoordsToComplex y := by
  apply Complex.ext <;> simp [TubeModelGeometry.evenCoordsToComplex, TubeModelGeometry.negPlaneInvolution]

theorem evenCoordsToComplex_angleShift (a b : ℝ) (y : RealFourSpace) : TubeModelGeometry.evenCoordsToComplex (TubeModelGeometry.angleShift a b y) = TubeModelGeometry.evenCoordsToComplex y := by
  apply Complex.ext <;> simp [TubeModelGeometry.evenCoordsToComplex, TubeModelGeometry.angleShift]

theorem outerCutoff_neg (z : ℂ) : TubeModelGeometry.outerCutoff (-z) = TubeModelGeometry.outerCutoff z := by simp [TubeModelGeometry.outerCutoff]

theorem mem_truncatedSlab_of_mem_prongChartDomain {y : RealFourSpace} (hy : y ∈ prongChartDomain) : y ∈ truncatedSlab 11 := by
  obtain ⟨h1, h2, h3⟩ := hy
  exact ⟨by linarith, h2, by linarith⟩

theorem coord_re_add_torusLattice_eq_of_inStrip (a : DeformationData) (C₁ : ℝ) (ok : a.IsAdmissible C₁) : ∀ σ, a.deformationTime ≤ σ → ∀ z ∈ a.constantData.gluing.cuspComplement, ∀ j k j' k',
    a.InStrip σ j k z → a.InStrip σ j' k' z →
    ((a.constantData.baseData.baseData σ).coord (z + a.constantData.gluing.torusLattice j k)).re = ((a.constantData.baseData.baseData σ).coord (z + a.constantData.gluing.torusLattice j' k')).re := by
  intro σ hσ z hz j k j' k' h1 h2
  have base := ok.baseGeometry
  obtain ⟨-, hZ1, -, -, -⟩ := base.lattice_translate_coord_add σ j k z hz
  obtain ⟨-, hZ2, -, -, -⟩ := base.lattice_translate_coord_add σ j' k' z hz
  obtain ⟨hl, -, -, -, hlam, hre⟩ := base.length_bounds_and_period σ hσ
  have hmg : 1 ≤ a.constantData.baseData.stripMargin := base.threshold_margin_bounds.2.2.1
  simp only [DeformationData.InStrip] at h1 h2
  rw [hZ1] at h1 ⊢
  rw [hZ2] at h2 ⊢
  simp only [Complex.add_re] at h1 h2 ⊢
  rw [hre j k] at h1 ⊢
  rw [hre j' k'] at h2 ⊢
  by_cases hn : 2 * j + k = 2 * j' + k'
  · have : (2 * (j : ℝ) + k) = 2 * (j' : ℝ) + k' := by exact_mod_cast hn
    rw [this]
  · exfalso
    have h1' : (1 : ℝ) ≤ |(2 * (j : ℝ) + k) - (2 * (j' : ℝ) + k')| := by
      have : (1 : ℤ) ≤ |(2 * j + k) - (2 * j' + k')| := Int.one_le_abs (sub_ne_zero.mpr hn)
      exact_mod_cast this
    have hc := le_mul_of_one_le_left (abs_nonneg (a.constantData.baseData.periods σ 0 1).re) h1'
    rw [← abs_mul] at hc
    obtain ⟨h1a, h1b⟩ := abs_lt.mp h1
    obtain ⟨h2a, h2b⟩ := abs_lt.mp h2
    have hd : |((2 * (j : ℝ) + k) - (2 * (j' : ℝ) + k')) * (a.constantData.baseData.periods σ 0 1).re| <
        2 * (π / a.constantData.baseData.periodScale σ - a.constantData.baseData.stripMargin) := by
      rw [abs_lt]; constructor <;> nlinarith
    have : 2 * π / a.constantData.baseData.periodScale σ = 2 * (π / a.constantData.baseData.periodScale σ) := by ring
    linarith

theorem prongCutoff_eq_outerCutoff_of_isDeckOrFoldRelated (a : DeformationData) (C₁ : ℝ) (ok : a.IsAdmissible C₁) {y1 x : RealFourSpace} (hy1 : y1 ∈ prongChartDomain)
    (hr : IsDeckOrFoldRelated a.constantData.gluing (a.collar.collarChart y1) x) : a.prongCutoff x = TubeModelGeometry.outerCutoff (TubeModelGeometry.evenCoordsToComplex y1) := by
  have h : ∃ y ∈ prongChartDomain, IsDeckOrFoldRelated a.constantData.gluing (a.collar.collarChart y) x := ⟨y1, hy1, hr⟩
  obtain ⟨-, hrel, hX⟩ := ok.relative_estimate
  obtain ⟨htube, hinj, -⟩ := hX a.collar ok.isAdaptedExtendedCollar
  simp only [DeformationData.prongCutoff, dif_pos h]
  obtain ⟨hy0, hr0⟩ := h.choose_spec
  have hZ0 := (htube _ (mem_truncatedSlab_of_mem_prongChartDomain hy0)).1
  have hZ1 := (htube _ (mem_truncatedSlab_of_mem_prongChartDomain hy1)).1
  have hs : IsDeckOrFoldRelated a.constantData.gluing x (a.collar.collarChart h.choose) := (hrel _ hZ0 x hr0).2.1
  have ht : IsDeckOrFoldRelated a.constantData.gluing (a.collar.collarChart y1) (a.collar.collarChart h.choose) := (hrel _ hZ1 x hr).2.2.2.2.2 _ hs
  obtain ⟨m, n, hmn | hmn⟩ := hinj y1 (mem_truncatedSlab_of_mem_prongChartDomain hy1) _ (mem_truncatedSlab_of_mem_prongChartDomain hy0) ht
  · rw [hmn, evenCoordsToComplex_angleShift]
  · rw [hmn, evenCoordsToComplex_angleShift, evenCoordsToComplex_negPlaneInvolution, outerCutoff_neg]

theorem exists_isDeckRelated_of_isDeckOrFoldRelated (a : DeformationData) (C₁ : ℝ) (ok : a.IsAdmissible C₁) (hA : 1000 * a.lengthOffset ≤ a.depth) (geo : GeometricProperties a) (hhA : CollarHeightSpec) :
    ∀ x ∈ domainWithoutTube a.constantData.constants a.constantData.gluing, ∀ y ∈ prongChartDomain, IsDeckOrFoldRelated a.constantData.gluing (a.collar.collarChart y) x → ∃ y' ∈ prongChartDomain, IsDeckRelated a.constantData.gluing (a.collar.collarChart y') x ∧
    evenCoordsNorm y' = evenCoordsNorm y ∧ a.prongCutoff x = TubeModelGeometry.outerCutoff (TubeModelGeometry.evenCoordsToComplex y') := by
  intro x hx y hy hr
  obtain ⟨-, -, hX⟩ := ok.relative_estimate
  obtain ⟨htube, -, -⟩ := hX a.collar ok.isAdaptedExtendedCollar
  obtain ⟨-, -, -, hfold, -⟩ := geo
  obtain ⟨-, hH, hmono⟩ := hhA a.constantData.constants a.constantData.gluing.depth ok.constant_bounds.2.2.2.2.2.2.2.1 hA
  rcases hr with hd | ⟨x'', hf, hd⟩
  · exact ⟨y, hy, hd, rfl, prongCutoff_eq_outerCutoff_of_isDeckOrFoldRelated a C₁ ok hy (Or.inl hd)⟩
  · have hf' : IsFoldRelated a.constantData.gluing (a.collar.collarChart y) (a.collar.collarChart (TubeModelGeometry.negPlaneInvolution y)) := (htube y (mem_truncatedSlab_of_mem_prongChartDomain hy)).2.2.2.2
    have hx'' : x'' = a.collar.collarChart (TubeModelGeometry.negPlaneInvolution y) := (hfold _ _ _ hf').2 hf
    subst hx''
    have hx0 : x 0 = -collarHeight a.constantData.constants a.constantData.gluing.depth (y 2) := by
      obtain ⟨j, k, m, hc⟩ := hd
      have h1 := congrArg (fun p : ℂ × ℂ => p.1.re) hc
      simp only [ExtendedCollar.collarChart, realFourSpaceToComplexPair_complexPairToRealFourSpace, ok.isAdaptedExtendedCollar.1] at h1
      simp [realFourSpaceToComplexPair, TubeModelGeometry.negPlaneInvolution, (hH (y 2)).2.1] at h1
      exact h1
    have hy2 : y 2 < TubeModelGeometry.invTubeRadius / 2 := by
      have h2 := hx.2.1
      rw [hx0] at h2
      exact hmono.lt_iff_lt.mp (by linarith)
    obtain ⟨h1, h2, h3⟩ := hy
    have hT : TubeModelGeometry.negPlaneInvolution y ∈ prongChartDomain := by
      refine ⟨?_, ?_, ?_⟩
      · simpa [TubeModelGeometry.negPlaneInvolution] using h1
      · simp [TubeModelGeometry.negPlaneInvolution]; linarith
      · simp [TubeModelGeometry.negPlaneInvolution]; simp only [TubeModelGeometry.invTubeRadius] at h2; linarith
    refine ⟨_, hT, hd, ?_, prongCutoff_eq_outerCutoff_of_isDeckOrFoldRelated a C₁ ok hT (Or.inl hd)⟩
    simp [evenCoordsNorm, evenCoordsToComplex_negPlaneInvolution]

theorem exists_mem_prongChartDomain_isDeckRelated_of_inStrip (a : DeformationData) (C₁ : ℝ) (ok : a.IsAdmissible C₁) (hA : 1000 * a.lengthOffset ≤ a.depth) (hL : 1 ≤ a.depth) (geo : GeometricProperties a)
    (sch : ScheduleProperties a) (gdA : ArctanSinhProperties) (hhA : CollarHeightSpec) (s : ℝ) :
    ∀ x ∈ domainWithoutTube a.constantData.constants a.constantData.gluing, ∀ j k, a.InStrip (a.foldValue s) j k (secondComplexCoordinate x) → |a.constantData.stripCoord (a.foldValue s) j k x| < 10 →
    a.geometricHeight (DeformationData.widthParameter s) (a.pathGeometricChart s x) < 10 → ∃ y ∈ prongChartDomain, IsDeckRelated a.constantData.gluing (a.collar.collarChart y) x ∧ y 0 = a.constantData.stripCoord (a.foldValue s) j k x ∧
      y 2 = a.geometricHeight (DeformationData.widthParameter s) (a.pathGeometricChart s x) := by
  intro x hx j k hS hn hh
  obtain ⟨hzB, hx0, hlam⟩ := hx
  have base := ok.baseGeometry
  obtain ⟨-, -, -, -, -, -, -, -, -, hs⟩ := sch
  have hσ : a.constantData.baseData.deformationTime ≤ a.foldValue s := (hs s).2.1.1
  obtain ⟨-, gmono, gh, gu, gu01, -⟩ := gdA
  obtain ⟨-, hH, hmono⟩ := hhA a.constantData.constants a.constantData.gluing.depth ok.constant_bounds.2.2.2.2.2.2.2.1 hA
  obtain ⟨-, -, -, -, -, -, hth, -⟩ := geo
  obtain ⟨-, -, hbeΘ, -, hMM, hHH, hlt, -⟩ := hth s x hzB
  obtain ⟨hz, -, -, hbe, -⟩ := base.lattice_translate_coord_add (a.foldValue s) j k (secondComplexCoordinate x) hzB
  obtain ⟨hl, -, -, -, -, -⟩ := base.length_bounds_and_period (a.foldValue s) hσ
  have hmg : 1 ≤ a.constantData.baseData.stripMargin := base.threshold_margin_bounds.2.2.1
  have hS' : |((a.constantData.baseData.baseData (a.foldValue s)).coord (secondComplexCoordinate x + a.constantData.gluing.torusLattice j k)).re| < π / a.constantData.baseData.periodScale (a.foldValue s) - a.constantData.baseData.stripMargin := hS
  have hbe0 : a.constantData.baseData.depth (secondComplexCoordinate x) = 0 := by
    rw [← hbe]; exact ((base.coord_surjOn_strip (a.foldValue s) hσ).2 _ hz hS'.le).1
  obtain ⟨θ, hD⟩ : ∃ θ, a.collar.collarMap (θ, a.constantData.stripCoord (a.foldValue s) j k x) = secondComplexCoordinate x + a.constantData.gluing.torusLattice j k := by
    have hnn : a.constantData.stripCoord (a.foldValue s) j k x = Real.arsinh (Real.tan (a.constantData.baseData.periodScale (a.foldValue s) *
        ((a.constantData.baseData.baseData (a.foldValue s)).coord (secondComplexCoordinate x + a.constantData.gluing.torusLattice j k)).re / 2)) := rfl
    have hb : |a.constantData.baseData.periodScale (a.foldValue s) * ((a.constantData.baseData.baseData (a.foldValue s)).coord (secondComplexCoordinate x + a.constantData.gluing.torusLattice j k)).re / 2| < π / 2 := by
      rw [abs_div, abs_mul, abs_of_pos hl, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h1 := mul_lt_mul_of_pos_left (show |((a.constantData.baseData.baseData (a.foldValue s)).coord (secondComplexCoordinate x + a.constantData.gluing.torusLattice j k)).re| <
        π / a.constantData.baseData.periodScale (a.foldValue s) by linarith) hl
      have e : a.constantData.baseData.periodScale (a.foldValue s) * (π / a.constantData.baseData.periodScale (a.foldValue s)) = π := by field_simp
      rw [e] at h1
      linarith
    have hgd : TubeModelGeometry.arctanSinh (a.constantData.stripCoord (a.foldValue s) j k x) =
        a.constantData.baseData.periodScale (a.foldValue s) * ((a.constantData.baseData.baseData (a.foldValue s)).coord (secondComplexCoordinate x + a.constantData.gluing.torusLattice j k)).re / 2 := by
      rw [hnn]; exact (gu _ hb).1
    refine ⟨((a.constantData.baseData.baseData (a.foldValue s)).coord (secondComplexCoordinate x + a.constantData.gluing.torusLattice j k)).im / 2 -
      2 / 3 * TubeModelGeometry.argStep (a.constantData.stripCoord (a.foldValue s) j k x), ?_⟩
    have hn12 : |a.constantData.stripCoord (a.foldValue s) j k x| < 12 := by linarith
    apply base.injOn_coord_cuspComplement (a.foldValue s) (base.collar.mem_cuspComplementBoundedLog _ _ hn12).1 hz
    rw [(base.coord_collar_eq (a.foldValue s) hσ).1 _ _ hn12, hgd]
    apply Complex.ext
    · simp; field_simp
    · simp; ring
  have hx0' : x 0 = collarHeight a.constantData.constants a.constantData.gluing.depth (a.geometricHeight (DeformationData.widthParameter s) (a.pathGeometricChart s x)) ∧
      -(TubeModelGeometry.invTubeRadius / 2) < a.geometricHeight (DeformationData.widthParameter s) (a.pathGeometricChart s x) := by
    have hL0 : (0 : ℝ) < a.depth := by linarith
    have hMM0 : 0 < a.constantData.widthAt (DeformationData.widthParameter s) (a.pathGeometricChart s x) := by linarith
    have hXX : a.constantData.shiftedHeight (a.pathGeometricChart s x) = BubblingData.height (a.pathGeometricChart s x) := by simp [BubblingData.shiftedHeight, hbeΘ, hbe0]
    have hah : 0 < BubblingData.height (a.pathGeometricChart s x) := by
      have h0 : 0 < logConformalFactor a.constantData.constants a.constantData.gluing x :=
        lt_trans (show 0 < sixteenthRoot a.constantData.gluing.depth from Real.rpow_pos_of_pos hL0 _) hlam
      have := (hlt 0 (by positivity)).mp h0
      have hA1 : 1 ≤ a.lengthOffset := ok.constant_bounds.2.2.2.2.2.2.2.1
      linarith
    rw [hXX] at hHH
    have hG : a.geometricHeight (DeformationData.widthParameter s) (a.pathGeometricChart s x) = -Real.log (Real.tan
        (π * (BubblingData.height (a.pathGeometricChart s x) / a.constantData.widthAt (DeformationData.widthParameter s) (a.pathGeometricChart s x)) / 2)) := by
      have e : π * BubblingData.height (a.pathGeometricChart s x) / (2 * a.constantData.widthAt (DeformationData.widthParameter s) (a.pathGeometricChart s x)) =
        π * (BubblingData.height (a.pathGeometricChart s x) / a.constantData.widthAt (DeformationData.widthParameter s) (a.pathGeometricChart s x)) / 2 := by ring
      rw [← e]; rfl
    generalize a.geometricHeight (DeformationData.widthParameter s) (a.pathGeometricChart s x) = h at hG hh ⊢
    generalize a.constantData.widthAt (DeformationData.widthParameter s) (a.pathGeometricChart s x) = M at hHH hMM0 hG
    generalize BubblingData.height (a.pathGeometricChart s x) = t at hHH hah hG
    have hr : |(-(TubeModelGeometry.invTubeRadius / 2))| ≤ 11 := by
      rw [abs_neg, TubeModelGeometry.invTubeRadius]; rw [abs_of_pos] <;> norm_num
    obtain ⟨e1, e2⟩ := hHH (-(TubeModelGeometry.invTubeRadius / 2)) hr
    have hx1 : collarHeight a.constantData.constants a.depth (-(TubeModelGeometry.invTubeRadius / 2)) < x 0 := by
      rw [show a.depth = a.constantData.gluing.depth from rfl, (hH _).2.1]; exact hx0
    have hlt1 : t < M * (1 / 2 - TubeModelGeometry.arctanSinh (-(TubeModelGeometry.invTubeRadius / 2)) / π) := by
      rcases lt_trichotomy t (M * (1 / 2 - TubeModelGeometry.arctanSinh (-(TubeModelGeometry.invTubeRadius / 2)) / π)) with h' | h' | h'
      · exact h'
      · exact absurd (e2.mpr h') hx1.ne'
      · exact absurd (e1.mpr h') (not_lt.mpr hx1.le)
    have hu0 : 0 < t / M := div_pos hah hMM0
    have hu2 : t / M < 1 / 2 - TubeModelGeometry.arctanSinh (-(TubeModelGeometry.invTubeRadius / 2)) / π := by
      rw [div_lt_iff₀ hMM0]; linarith
    have hg1 := abs_lt.mp (gh (-(TubeModelGeometry.invTubeRadius / 2))).2.1
    have hu1 : t / M < 1 := by
      have : -(1 / 2) < TubeModelGeometry.arctanSinh (-(TubeModelGeometry.invTubeRadius / 2)) / π := by
        rw [lt_div_iff₀ Real.pi_pos]; linarith
      linarith
    have hu := (gu01 _ hu0 hu1).1
    rw [← hG] at hu
    have hlow : -(TubeModelGeometry.invTubeRadius / 2) < h := by
      apply gmono.lt_iff_lt.mp
      have : TubeModelGeometry.arctanSinh (-(TubeModelGeometry.invTubeRadius / 2)) / π < TubeModelGeometry.arctanSinh h / π := by linarith
      exact (div_lt_div_iff_of_pos_right Real.pi_pos).mp this
    refine ⟨?_, hlow⟩
    have habs : |h| ≤ 11 := abs_le.mpr ⟨by simp only [TubeModelGeometry.invTubeRadius] at hlow; linarith, by linarith⟩
    refine ((hHH _ habs).2).mpr ?_
    rw [hu]; field_simp
  refine ⟨WithLp.toLp 2 ![a.constantData.stripCoord (a.foldValue s) j k x, θ, a.geometricHeight (DeformationData.widthParameter s) (a.pathGeometricChart s x), x 1], ⟨?_, ?_, ?_⟩,
    ⟨-j, -k, 0, ?_⟩, ?_, ?_⟩
  · simpa using hn
  · simpa using hx0'.2
  · simpa using hh
  · simp only [ExtendedCollar.collarChart, realFourSpaceToComplexPair_complexPairToRealFourSpace, ok.isAdaptedExtendedCollar.1]
    refine Prod.ext ?_ ?_
    · apply Complex.ext <;> simp [realFourSpaceToComplexPair, ← hx0'.1]
    · have : (realFourSpaceToComplexPair x).2 = secondComplexCoordinate x := rfl
      simp [this, hD, GluingData.torusLattice]
      ring
  · simp
  · simp

theorem collarTubeProperties_of_largeParameters (a : DeformationData) (C₁ : ℝ) (big : LargeParameters a C₁) (geo : GeometricProperties a) (sch : ScheduleProperties a) (t1 : CollarChartValues a)
    (gdA : ArctanSinhProperties) (hhA : CollarHeightSpec) : CollarTubeProperties a := by
  obtain ⟨ok, -, -, hL, hA, -⟩ := big
  intro s
  exact ⟨t1 s, exists_mem_prongChartDomain_isDeckRelated_of_inStrip a C₁ ok hA hL geo sch gdA hhA s, coord_re_add_torusLattice_eq_of_inStrip a C₁ ok, exists_isDeckRelated_of_isDeckOrFoldRelated a C₁ ok hA geo hhA⟩

end MonopoleEquations.CollarTubeProperties

namespace MonopoleEquations.BubbleGluing

theorem collarTubePropertiesHold_holds [Fact CollarChartValuesForAdmissible] [Fact LargeParametersForAdmissible] [Fact GeometricPropertiesForAdmissible] [Fact SchedulePropertiesHold] [Fact ArctanSinhProperties] [Fact CollarHeightSpec] :
    CollarTubePropertiesHold := by
  have h := (((Fact.out : CollarChartValuesForAdmissible).and_const (Fact.out : LargeParametersForAdmissible)).and_const (Fact.out : GeometricPropertiesForAdmissible)).and_const (Fact.out : SchedulePropertiesHold)
  exact HoldsForAdmissibleData.mono h fun a _ _ _ _ ⟨⟨⟨t1, C₁, big⟩, geo⟩, sch⟩ =>
    MonopoleEquations.CollarTubeProperties.collarTubeProperties_of_largeParameters a C₁ big geo sch t1 Fact.out Fact.out

instance instFactCollarTubePropertiesHold
    [Fact CollarChartValuesForAdmissible] [Fact LargeParametersForAdmissible] [Fact GeometricPropertiesForAdmissible] [Fact SchedulePropertiesHold] [Fact ArctanSinhProperties] [Fact CollarHeightSpec] : Fact CollarTubePropertiesHold :=
  ⟨collarTubePropertiesHold_holds⟩

end MonopoleEquations.BubbleGluing
