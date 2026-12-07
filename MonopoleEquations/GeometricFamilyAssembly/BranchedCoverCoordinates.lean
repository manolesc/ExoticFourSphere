import MonopoleEquations.GeometricFamilyAssembly.BubbleGluingConditions
open scoped ContDiff Topology Real ComplexConjugate
open Set Filter
noncomputable section
namespace MonopoleEquations
open FourManifoldQuotient
namespace BranchedCoverQuotientCharts
open BubbleGluing

lemma realFourSpaceToComplexPair_complexPairToRealFourSpace (z : ℂ × ℂ) : realFourSpaceToComplexPair (complexPairToRealFourSpace z) = z := by
  rcases z with ⟨a, b⟩
  simp [realFourSpaceToComplexPair, complexPairToRealFourSpace]

lemma torusLattice_zero_zero (g : GluingData) : g.torusLattice 0 0 = 0 := by simp [GluingData.torusLattice]

lemma injective_areaCoordinate (g : GluingData) : Function.Injective g.areaCoord := (strictMono_of_deriv_pos g.deriv_areaCoord_pos).injective

lemma isReflection_unique (g : GluingData) {z z' z'' : ℂ} (h1 : g.IsReflection z z') (h2 : g.IsReflection z z'') : z' = z'' := by
  obtain ⟨h1a, h1b⟩ := h1
  obtain ⟨h2a, h2b⟩ := h2
  apply Complex.ext
  · exact injective_areaCoordinate g (by rw [h1b, h2b])
  · rw [h1a, h2a]

lemma heightFunction_strictMonoOn {g : GluingData} (X : ExtendedCollar g) : StrictMonoOn X.heightFunction (Ioo (-11) 11) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _) X.contDiffOn_heightFunction.continuousOn
  intro x hx
  rw [interior_Ioo] at hx
  exact X.deriv_heightFunction_pos x (abs_lt.2 hx)

lemma collarMap_add_int_mul_two_pi {g : GluingData} (X : ExtendedCollar g) (a : ℤ) (n : ℝ) (hn : |n| < 11) (θ : ℝ) :
    X.collarMap (θ + a * (2 * π), n) = X.collarMap (θ, n) + g.torusLattice (-a) (2 * a) := by
  have key : ∀ θ, X.collarMap (θ + 2 * π, n) = X.collarMap (θ, n) + g.torusLattice (-1) 2 := fun θ => X.collarMap_add_two_pi θ n hn
  induction a using Int.induction_on generalizing θ with
  | zero => simp [torusLattice_zero_zero]
  | succ i ih =>
    have h1 := ih (θ + 2 * π)
    have h2 := key θ
    rw [show θ + ((i:ℤ) + 1 : ℤ) * (2 * π) = θ + 2 * π + ((i:ℤ):ℝ) * (2 * π) by push_cast; ring, h1, h2]
    simp only [GluingData.torusLattice]; push_cast; ring
  | pred i ih =>
    have h1 := ih (θ - 2 * π)
    have h2 := key (θ - 2 * π)
    rw [sub_add_cancel] at h2
    rw [show θ + ((-(i:ℤ)) - 1 : ℤ) * (2 * π) = θ - 2 * π + (((-(i:ℤ)) : ℤ) : ℝ) * (2 * π) by push_cast; ring, h1]
    rw [eq_sub_of_add_eq h2.symm]
    simp only [GluingData.torusLattice]; push_cast; ring

lemma realFourSpaceToComplexPair_collarChart {g : GluingData} (X : ExtendedCollar g) (y : RealFourSpace) :
    realFourSpaceToComplexPair (X.collarChart y) = ((X.heightFunction (y 2) : ℂ) + (y 3 : ℂ) * Complex.I, X.collarMap (y 1, y 0)) := by
  simp [ExtendedCollar.collarChart, realFourSpaceToComplexPair_complexPairToRealFourSpace]

lemma bounds_of_mem_prongChartDomain {y : RealFourSpace} (h : y ∈ prongChartDomain) : |y 0| < 10 ∧ y 2 ∈ Ioo (-11 : ℝ) 11 ∧ -y 2 ∈ Ioo (-11 : ℝ) 11 := by
  obtain ⟨h0, h1, h2⟩ := h
  have : (0:ℝ) < TubeModelGeometry.invTubeRadius := by norm_num [TubeModelGeometry.invTubeRadius]
  have : TubeModelGeometry.invTubeRadius < 1 := by norm_num [TubeModelGeometry.invTubeRadius]
  refine ⟨h0, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

lemma realFourSpace_ext {x y : RealFourSpace} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) (h3 : x 3 = y 3) : x = y := by
  ext i; fin_cases i <;> assumption

@[simp] lemma angleShift_apply_zero (a b : ℝ) (x : RealFourSpace) : TubeModelGeometry.angleShift a b x 0 = x 0 := by simp [TubeModelGeometry.angleShift]
@[simp] lemma angleShift_apply_one (a b : ℝ) (x : RealFourSpace) : TubeModelGeometry.angleShift a b x 1 = x 1 + a := by simp [TubeModelGeometry.angleShift]
@[simp] lemma angleShift_apply_two (a b : ℝ) (x : RealFourSpace) : TubeModelGeometry.angleShift a b x 2 = x 2 := by simp [TubeModelGeometry.angleShift]
@[simp] lemma angleShift_apply_three (a b : ℝ) (x : RealFourSpace) : TubeModelGeometry.angleShift a b x 3 = x 3 + b := by simp [TubeModelGeometry.angleShift]
@[simp] lemma negPlaneInvolution_apply_zero (x : RealFourSpace) : TubeModelGeometry.negPlaneInvolution x 0 = -x 0 := by simp [TubeModelGeometry.negPlaneInvolution]
@[simp] lemma negPlaneInvolution_apply_one (x : RealFourSpace) : TubeModelGeometry.negPlaneInvolution x 1 = x 1 := by simp [TubeModelGeometry.negPlaneInvolution]
@[simp] lemma negPlaneInvolution_apply_two (x : RealFourSpace) : TubeModelGeometry.negPlaneInvolution x 2 = -x 2 := by simp [TubeModelGeometry.negPlaneInvolution]
@[simp] lemma negPlaneInvolution_apply_three (x : RealFourSpace) : TubeModelGeometry.negPlaneInvolution x 3 = x 3 := by simp [TubeModelGeometry.negPlaneInvolution]

lemma isDeckOrFoldRelated_collarChart_iff {g : GluingData} (X : ExtendedCollar g) {y y' : RealFourSpace} (hy : y ∈ prongChartDomain) (hy' : y' ∈ prongChartDomain) :
    IsDeckOrFoldRelated g (X.collarChart y) (X.collarChart y') ↔ ∃ a b : ℤ,
      y' = TubeModelGeometry.angleShift (a * (2 * π)) (b * (2 * π)) y ∨ y' = TubeModelGeometry.angleShift (a * (2 * π)) (b * (2 * π)) (TubeModelGeometry.negPlaneInvolution y) := by
  obtain ⟨b0, b2, b2'⟩ := bounds_of_mem_prongChartDomain hy
  obtain ⟨b0', b2'', -⟩ := bounds_of_mem_prongChartDomain hy'
  have hM := heightFunction_strictMonoOn X
  constructor
  · rintro (⟨j, k, m, h⟩ | ⟨x'', ⟨hf1, hf2⟩, j, k, m, h⟩)
    · rw [realFourSpaceToComplexPair_collarChart, realFourSpaceToComplexPair_collarChart] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      have hre := congrArg Complex.re h1
      have him := congrArg Complex.im h1
      simp at hre him
      have e2 : y' 2 = y 2 := hM.injOn b2'' b2 hre
      obtain ⟨e0, m', e1⟩ := X.eq_of_collarMap_eq_add_torusLattice (y 1) (y 0) (y' 1) (y' 0) j k (by linarith [b0]) (by linarith [b0']) h2
      refine ⟨m', m, Or.inl (realFourSpace_ext ?_ ?_ ?_ ?_)⟩ <;> simp [e0, e1, e2]; linarith
    · rw [realFourSpaceToComplexPair_collarChart] at hf1 hf2
      rw [realFourSpaceToComplexPair_collarChart] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      have hr := X.isReflection_collarMap_neg (y 1) (y 0) (by linarith [abs_lt.1 b0])
      have e'' := isReflection_unique g hf2 hr
      rw [e''] at h2
      rw [hf1] at h1
      have hre := congrArg Complex.re h1
      have him := congrArg Complex.im h1
      simp at hre him
      rw [← X.heightFunction_neg] at hre
      have e2 : y' 2 = -y 2 := hM.injOn b2'' b2' hre
      have hn : |-y 0| < 11 := by rw [abs_neg]; linarith
      obtain ⟨e0, m', e1⟩ := X.eq_of_collarMap_eq_add_torusLattice (y 1) (-y 0) (y' 1) (y' 0) j k hn (by linarith [b0']) h2
      refine ⟨m', m, Or.inr (realFourSpace_ext ?_ ?_ ?_ ?_)⟩ <;> simp [e0, e1, e2] <;> linarith
  · rintro ⟨a, b, rfl | rfl⟩
    · refine Or.inl ⟨-a, 2 * a, b, ?_⟩
      rw [realFourSpaceToComplexPair_collarChart, realFourSpaceToComplexPair_collarChart]
      simp only [angleShift_apply_zero, angleShift_apply_one, angleShift_apply_two, angleShift_apply_three]
      rw [collarMap_add_int_mul_two_pi X a (y 0) (by linarith [b0]) (y 1)]
      refine Prod.ext ?_ ?_
      · apply Complex.ext <;> simp
      · simp
    · have hn : |-y 0| < 11 := by rw [abs_neg]; linarith
      refine Or.inr ⟨complexPairToRealFourSpace (-conj ((X.heightFunction (y 2) : ℂ) + (y 3 : ℂ) * Complex.I), X.collarMap (y 1, -y 0)), ⟨?_, ?_⟩, -a, 2 * a, b, ?_⟩
      · rw [realFourSpaceToComplexPair_complexPairToRealFourSpace, realFourSpaceToComplexPair_collarChart]
      · rw [realFourSpaceToComplexPair_complexPairToRealFourSpace, realFourSpaceToComplexPair_collarChart]; exact X.isReflection_collarMap_neg (y 1) (y 0) (by linarith [abs_lt.1 b0])
      · rw [realFourSpaceToComplexPair_collarChart, realFourSpaceToComplexPair_complexPairToRealFourSpace]
        simp only [angleShift_apply_zero, angleShift_apply_one, angleShift_apply_two, angleShift_apply_three, negPlaneInvolution_apply_zero, negPlaneInvolution_apply_one, negPlaneInvolution_apply_two, negPlaneInvolution_apply_three]
        rw [collarMap_add_int_mul_two_pi X a (-y 0) hn (y 1), X.heightFunction_neg]
        refine Prod.ext ?_ ?_
        · apply Complex.ext <;> simp
        · simp

end BranchedCoverQuotientCharts
end MonopoleEquations
