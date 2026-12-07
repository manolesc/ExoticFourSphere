import MonopoleEquations.AreaEstimates.CollarMapCoordinates
open scoped Manifold ContDiff Topology Real ENNReal ComplexConjugate
open Set Metric Filter MeasureTheory FourManifoldQuotient Complex
noncomputable section
namespace MonopoleEquations.CollarMap
open MonopoleEquations.BubbleGluing MonopoleEquations.BubbleGluing.BaseGeometryConditions MonopoleEquations.SurfaceDegenerationHypotheses
variable {P : LengthIndependentData} {g : GluingData}

lemma modulusChange_collarMapAtDepth (hD : P.CoordinateCorrespondence g) (p : ℝ × ℝ) : P.modulusChange g.depth P.baseModulus (P.collarMapAtDepth g p) = P.collarMap p := hD.contDiff_modulusChange.2.2.2 _

lemma latticePoint_zero_zero (l : ℝ) : rectangularLatticePoint l 0 0 = 0 := by simp [rectangularLatticePoint]

lemma isLocalDiffeomorphAt_collarMapAtDepth (hD : P.CoordinateCorrespondence g) (hs : 0 < P.basePuncture) (p : ℝ × ℝ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ (P.collarMapAtDepth g) p := by
  let Φ : Diffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (ℝ × ℝ) ℂ ∞ :=
    { toFun := P.collarMapAtDepth g
      invFun := fun z => inverseChartCoords P (P.modulusChange g.depth P.baseModulus z)
      left_inv := fun p => by simp only [modulusChange_collarMapAtDepth hD, inverseChartCoords_collarMap P hs]
      right_inv := fun z => by simp only [LengthIndependentData.collarMapAtDepth, collarMap_inverseChartCoords P hs, hD.contDiff_modulusChange.2.2.1]
      contMDiff_toFun := (hD.contDiff_modulusChange.2.1.comp (contDiff_collarMap P)).contMDiff
      contMDiff_invFun := ((contDiff_inverseChartCoords P).comp hD.contDiff_modulusChange.1).contMDiff }
  exact Φ.isLocalDiffeomorph p

lemma collarMap_add_int_mul_two_pi (P : LengthIndependentData) (θ n : ℝ) (m : ℤ) :
    P.collarMap (θ + m * (2 * π), n) = P.collarMap (θ, n) + rectangularLatticePoint P.baseModulus (-m) (2 * m) := by
  have h := angularTwist_add_int_mul_two_pi P.twists (2 * θ) (2 * m)
  push_cast at h
  apply Complex.ext
  · simp only [collarMap_re, Complex.add_re, latticePoint_re]
    rw [show 2 * (θ + m * (2 * π)) = 2 * θ + 2 * m * (2 * π) by ring, h]; push_cast; ring
  · simp only [collarMap_im, Complex.add_im, latticePoint_im]; push_cast; ring

lemma collarMapAtDepth_add_int_mul_two_pi (hN : P.ModulusChangeSpec) (hl0 : 10 < P.baseModulus) (hL : 10 < g.depth) (θ n : ℝ) (m : ℤ) :
    P.collarMapAtDepth g (θ + m * (2 * π), n) = P.collarMapAtDepth g (θ, n) + rectangularLatticePoint g.depth (-m) (2 * m) := by
  unfold LengthIndependentData.collarMapAtDepth; rw [collarMap_add_int_mul_two_pi, hN.map_add_latticePoint _ _ hl0 hL]

lemma collarMapAtDepth_add_two_pi (hD : P.CoordinateCorrespondence g) (hN : P.ModulusChangeSpec) (hl0 : 10 < P.baseModulus) (hL : 10 < g.depth) (θ n : ℝ) :
    P.collarMapAtDepth g (θ + 2 * π, n) = P.collarMapAtDepth g (θ, n) + g.torusLattice (-1) 2 := by
  rw [(hD.modulusChange_add_lattice _ _).1]; unfold LengthIndependentData.collarMapAtDepth; rw [collarMap_add_two_pi, hN.map_add_latticePoint _ _ hl0 hL]

lemma eq_of_collarMapAtDepth_eq_add_torusLattice (hD : P.CoordinateCorrespondence g) (hl0 : 10 < P.baseModulus) (hs : 0 < P.basePuncture) (hs1 : P.basePuncture ≤ 1) (θ n θ' n' : ℝ) (j k : ℤ)
    (hn : |n| < 12) (hn' : |n'| < 12) (h : P.collarMapAtDepth g (θ', n') = P.collarMapAtDepth g (θ, n) + g.torusLattice j k) :
    n' = n ∧ ∃ m : ℤ, θ' = θ + m * (2 * π) := by
  have h1 : P.collarMap (θ', n') = P.collarMap (θ, n) + rectangularLatticePoint P.baseModulus j k := by
    have := congrArg (P.modulusChange g.depth P.baseModulus) h
    rwa [(hD.modulusChange_add_lattice j k).2, modulusChange_collarMapAtDepth hD, modulusChange_collarMapAtDepth hD] at this
  have him := congrArg Complex.im h1
  have hre := congrArg Complex.re h1
  simp only [Complex.add_im, Complex.add_re, collarMap_im, collarMap_re, latticePoint_re, latticePoint_im] at him hre
  rw [him, angularTwist_add_int_mul_two_pi] at hre
  obtain ⟨a1, a2⟩ := abs_lt.1 hn
  obtain ⟨b1, b2⟩ := abs_lt.1 hn'
  have h2 : (n' - n) * P.basePuncture / 48 = ((2 * j + k : ℤ) : ℝ) * (P.baseModulus / 2) := by push_cast; linarith
  have hz : (2 * j + k : ℤ) = 0 := by
    by_contra hne
    have h3 : (1 : ℝ) ≤ |((2 * j + k : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    have h4 : |(n' - n) * P.basePuncture / 48| < 1 := by
      rw [abs_lt]; constructor <;> nlinarith
    rw [h2, abs_mul, abs_of_pos (by linarith : 0 < P.baseModulus / 2)] at h4
    nlinarith
  rw [hz] at h2
  have hzr : (2 * j + k : ℝ) = 0 := by exact_mod_cast hz
  refine ⟨?_, -j, ?_⟩
  · have : (n' - n) * P.basePuncture = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact absurd h hs.ne'
  · push_cast
    have : (k : ℝ) = -2 * j := by linarith
    rw [this] at him; linarith

lemma isReflection_collarMapAtDepth_neg (hD : P.CoordinateCorrespondence g) (θ n : ℝ) : g.IsReflection (P.collarMapAtDepth g (θ, n)) (P.collarMapAtDepth g (θ, -n)) := by
  rw [hD.isReflection_iff, modulusChange_collarMapAtDepth hD, modulusChange_collarMapAtDepth hD, collarMap_neg_eq_reflection]

lemma collarMapAtDepth_mem_cuspComplementBoundedLog (hT : P.GluingHypotheses g) (hD : P.CoordinateCorrespondence g) (hLate : P.IsStationaryAfterSix) (hl0 : 10 < P.baseModulus) (hL : 10 < g.depth)
    (hs : 0 < P.basePuncture) (hs1 : P.basePuncture ≤ 1) (θ : ℝ) {n : ℝ} (hn : |n| < 12) : P.collarMapAtDepth g (θ, n) ∈ g.cuspComplementBoundedLog := by
  rw [((hD.mem_cuspComplement_iff _).2.1), modulusChange_collarMapAtDepth hD]
  have hZ := complexCoordinate_collarMap hLate hl0 hs hs1 P.baseBound le_rfl θ hn
  have hgd := hT.standardHypotheses.isAdmissible.arctanSinh_estimate_of_threshold_le P.baseBound le_rfl
  have hAB : 0 < P.collarLength P.baseBound := by have := hgd.2; have := Real.pi_pos; linarith
  have h := hT.standardHypotheses.densityProperties.density_eq_twoLogCosecantProfile_of_collar 0 P.baseBound le_rfl 6 le_rfl (P.collarMap (θ, n)) (by
    rw [hZ]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
    rw [abs_mul, abs_of_pos (div_pos hAB Real.pi_pos)]
    have h1 : P.collarLength P.baseBound / π * |TubeModelGeometry.arctanSinh n| ≤ P.collarLength P.baseBound / π * TubeModelGeometry.arctanSinh 12 :=
      mul_le_mul_of_nonneg_left (abs_arctanSinh_le_of_abs_lt hn) (div_pos hAB Real.pi_pos).le
    have h2 : P.collarLength P.baseBound / π * TubeModelGeometry.arctanSinh 12 = TubeModelGeometry.arctanSinh 12 * P.collarLength P.baseBound / π := by ring
    linarith [hgd.1])
  refine ⟨h.1, ?_⟩
  rw [h.2.1]; linarith

lemma strictMono_collarMapAtDepth_im (hD : P.CoordinateCorrespondence g) (hN : P.ModulusChangeSpec) (hl0 : 10 < P.baseModulus) (hL : 10 < g.depth)
    (hs : 0 < P.basePuncture) (hs1 : P.basePuncture ≤ 1) : StrictMono fun θ => (P.collarMapAtDepth g (θ, 0)).im := by
  have hc : Continuous fun θ : ℝ => (P.collarMapAtDepth g (θ, 0)).im :=
    Complex.continuous_im.comp ((hD.contDiff_modulusChange.2.1.continuous.comp (contDiff_collarMap P).continuous).comp
      (Continuous.prodMk_left (0 : ℝ)))
  have hper : ∀ (θ : ℝ) (m : ℤ), (P.collarMapAtDepth g (θ + m * (2 * π), 0)).im = (P.collarMapAtDepth g (θ, 0)).im + m * (4 * π) := by
    intro θ m
    rw [collarMapAtDepth_add_int_mul_two_pi hN hl0 hL, Complex.add_im, latticePoint_im]; push_cast; ring
  have hmono : StrictMono g.areaCoord := strictMono_of_deriv_pos g.deriv_areaCoord_pos
  have hinj : Function.Injective fun θ : ℝ => (P.collarMapAtDepth g (θ, 0)).im := by
    intro a b hab
    simp only at hab
    have ha := (isReflection_collarMapAtDepth_neg hD a 0).2
    have hb := (isReflection_collarMapAtDepth_neg hD b 0).2
    rw [neg_zero] at ha hb
    rw [hab] at ha
    have hre : (P.collarMapAtDepth g (a, 0)).re = (P.collarMapAtDepth g (b, 0)).re := hmono.injective (by linarith)
    have heq : P.collarMapAtDepth g (b, 0) = P.collarMapAtDepth g (a, 0) + g.torusLattice 0 0 := by
      rw [(hD.modulusChange_add_lattice 0 0).1, latticePoint_zero_zero, add_zero]
      exact Complex.ext hre.symm hab.symm
    obtain ⟨-, m, hm⟩ := eq_of_collarMapAtDepth_eq_add_torusLattice hD hl0 hs hs1 a 0 b 0 0 0 (by norm_num) (by norm_num) heq
    have h1 := hper a m
    rw [← hm, hab] at h1
    have h2 : (m : ℝ) * (4 * π) = 0 := by linarith
    have h3 : (m : ℝ) = 0 := by
      rcases mul_eq_zero.1 h2 with h | h
      · exact h
      · exact absurd h (by positivity)
    rw [hm, h3]; ring
  rcases hc.strictMono_of_inj hinj with h | h
  · exact h
  · exfalso
    have h1 := hper 0 1
    have h2 := h (show (0 : ℝ) < 0 + ((1 : ℤ) : ℝ) * (2 * π) by push_cast; positivity)
    simp only at h2
    rw [h1] at h2
    push_cast at h2
    have := Real.pi_pos
    linarith

end MonopoleEquations.CollarMap
