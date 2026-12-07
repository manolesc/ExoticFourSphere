import MonopoleEquations.RadialAndCylinderGauges.DefectDensityGaugeInvariance
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace DefectDensityGaugeInvariance
open PlanarFieldEquations

theorem quaternionExpJ_zero : quaternionExpJ 0 = 1 := by ext <;> simp [quaternionExpJ]

theorem rotationLift_zero_one : rotationLift 0 (1 : GaugeAmbientAlgebra 2 2) = 1 := by simp [rotationLift, quaternionExpJ_zero]

theorem fieldSymmetryAction_mul [Fact FrameChangeActionProperties] {k k' : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (hk' : k' ∈ unitary (SpinGaugeMonoid 2 2))
    (v : FieldSpace) : fieldSymmetryAction (k * k') v = fieldSymmetryAction k (fieldSymmetryAction k' v) := ((Fact.out : FrameChangeActionProperties).1 k k' hk hk').1 v

theorem fieldSymmetryAction_one [Fact FrameChangeActionProperties] (v : FieldSpace) : fieldSymmetryAction 1 v = v := (Fact.out : FrameChangeActionProperties).2.1 v

theorem rotationLift_add_mul [Fact FrameChangeActionProperties] (α β : ℝ) (h h' : GaugeAmbientAlgebra 2 2) : rotationLift (α + β) (h * h') = rotationLift α h * rotationLift β h' :=
  (Fact.out : FrameChangeActionProperties).2.2.2.2.2.1 α β h h'

theorem rotationLift_mem_unitary [Fact FrameChangeActionProperties] (α : ℝ) {h : GaugeAmbientAlgebra 2 2} (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) : rotationLift α h ∈ unitary (SpinGaugeMonoid 2 2) :=
  (Fact.out : FrameChangeActionProperties).2.2.2.2.1 α h hh

theorem torusExp_mem_unitary [Fact FrameChangeActionProperties] (y : Fin 4 → ℝ) (θ : ℝ) : torusExp y θ ∈ unitary (GaugeAmbientAlgebra 2 2) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h, -⟩ := (Fact.out : FrameChangeActionProperties); exact h y θ

theorem hasDerivAt_torusExp [Fact FrameChangeActionProperties] (y : Fin 4 → ℝ) (θ : ℝ) : HasDerivAt (torusExp y) (InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y) * torusExp y θ) θ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := (Fact.out : FrameChangeActionProperties); exact h y θ

theorem fieldSymmetryAction_rotationLift_fst [Fact FrameChangeActionProperties] (α : ℝ) (h : GaugeAmbientAlgebra 2 2) (v : FieldSpace) :
    (fieldSymmetryAction (rotationLift α h) v).fst 0 = InfinitesimalGaugeAlgebra.adjointAction h (Real.cos α • v.fst 0 + Real.sin α • v.fst 2) ∧
    (fieldSymmetryAction (rotationLift α h) v).fst 2 = InfinitesimalGaugeAlgebra.adjointAction h (-Real.sin α • v.fst 0 + Real.cos α • v.fst 2) ∧
    (fieldSymmetryAction (rotationLift α h) v).fst 1 = InfinitesimalGaugeAlgebra.adjointAction h (v.fst 1) ∧ (fieldSymmetryAction (rotationLift α h) v).fst 3 = InfinitesimalGaugeAlgebra.adjointAction h (v.fst 3) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := (Fact.out : FrameChangeActionProperties)
  exact h α _ v

theorem fieldSymmetryAction_rotationLift_neg_cancel [Fact FrameChangeActionProperties] (θ : ℝ) (x : FieldSpace) : fieldSymmetryAction (rotationLift (-θ) 1) (fieldSymmetryAction (rotationLift θ 1) x) = x := by
  rw [← fieldSymmetryAction_mul (rotationLift_one_mem_unitary _) (rotationLift_one_mem_unitary _), ← rotationLift_add_mul, mul_one, neg_add_cancel, rotationLift_zero_one, fieldSymmetryAction_one]

theorem fderiv_torusExpIm [Fact FrameChangeActionProperties] (y : Fin 4 → ℝ) (w v : ℂ) :
    fderiv ℝ (torusExpIm y) w v = v.im • (InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y) * torusExp y w.im) := by
  have h := (hasDerivAt_torusExp y w.im).hasFDerivAt.comp w Complex.imCLM.hasFDerivAt
  have : torusExpIm y = torusExp y ∘ Complex.im := rfl
  rw [this, h.fderiv]; simp

theorem fieldSpace_ext {v w : FieldSpace} (h0 : v.fst 0 = w.fst 0) (h1 : v.fst 1 = w.fst 1) (h2 : v.fst 2 = w.fst 2)
    (h3 : v.fst 3 = w.fst 3) (h4 : v.snd = w.snd) : v = w := by
  refine (WithLp.ext_iff 2).2 (Prod.ext ?_ h4)
  show v.fst = w.fst
  refine PiLp.ext fun i => ?_
  fin_cases i <;> assumption

theorem eq_of_exp_smul_eq {E : Type} [AddCommGroup E] [Module ℝ E] {s : ℝ} {a b : E} (h : Real.exp s • a = Real.exp s • b) :
    a = b := smul_right_injective E (Real.exp_pos s).ne' h

theorem toCylinderFrame_sub_referenceConfiguration_of_re_le [Fact FrameChangeActionProperties] [Fact GaugeActionCoordFormulas] [Fact CylinderCoverProperties] [Fact SeedReferenceProperties] [Fact InterpolatedMetricFamilyProperties] [Fact BranchedCylinderCoverProperties]
    {y : Fin 4 → ℝ} {c Y : ℂ → FieldSpace} (hTg : IsSmoothUnitaryGauge Set.univ (torusExpIm y)) (hY : ContDiff ℝ ∞ Y)
    (hcY : toCylinderFrame c = planarGaugeAction (cylinderMetric 0) (torusExpIm y) Y) (w : ℂ)
    (hw : w.re ≤ -1) : toCylinderFrame c w - toCylinderFrame (referenceConfiguration 0 y) w = fieldSymmetryAction (rotationLift 0 (torusExpIm y w)) (Y w) := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  set z := Complex.exp w with hzdef
  have hz0 : z ≠ 0 := Complex.exp_ne_zero w
  have hzO : z ∈ puncturedPlane := hz0
  have hr : ‖z‖ ≤ 1 / 2 := by
    rw [hzdef, Complex.norm_exp]
    have h1 : Real.exp w.re ≤ Real.exp (-1) := Real.exp_le_exp.2 hw
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [Real.exp_neg] at h1
    calc Real.exp w.re ≤ (Real.exp 1)⁻¹ := h1
      _ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) h2
  have hchi : radialCutoff z = 1 := ((Fact.out : InterpolatedMetricFamilyProperties).2.1 z).2.2.1 hr
  obtain ⟨-, -, hcrO⟩ := (Fact.out : SeedReferenceProperties).2.2.2.2.2.1 0 h0 y
  obtain ⟨-, -, hAt, hAh, ha1, ha3, hphc⟩ := hcrO z hzO
  obtain ⟨-, hphZ, hn, hAA, -⟩ := (Fact.out : CylinderCoverProperties).2.1 (referenceConfiguration 0 y)
  have hmC : (cylinderMetric 0).IsSmoothPositiveOn Set.univ := (Fact.out : BranchedCylinderCoverProperties).1.isSmoothPositiveOn_source
  have hYo : ContDiffOn ℝ ∞ Y Set.univ := hY.contDiffOn
  have e1 := potentialRe_gaugeAction hmC hTg hYo (Set.mem_univ w)
  have e2 := potentialIm_gaugeAction hmC hTg hYo (Set.mem_univ w)
  have e3 := firstFiberPotential_gaugeAction hmC hTg hYo (Set.mem_univ w)
  have e4 := secondFiberPotential_gaugeAction hmC hTg hYo (Set.mem_univ w)
  have e5 := spinorField_gaugeAction hmC hTg hYo (Set.mem_univ w)
  have hdt : derivAlongReal (torusExpIm y) w = 0 := by simp [derivAlongReal, fderiv_torusExpIm]
  have hdh : InfinitesimalGaugeAlgebra.ofGaugeAlgebra (derivAlongImag (torusExpIm y) w * star (torusExpIm y w)) = torusVector y := by
    simp only [derivAlongImag, fderiv_torusExpIm, Complex.I_im, one_smul]
    rw [mul_assoc, show torusExpIm y w = torusExp y w.im from rfl, Unitary.mul_star_self_of_mem (torusExp_mem_unitary y w.im), mul_one,
      InfinitesimalGaugeAlgebra.ofGaugeAlgebra_toGaugeAlgebra]
  rw [hdt, zero_mul, map_zero, sub_zero] at e1
  rw [hdh] at e2
  have hr2 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hpos : ‖z‖ ^ 2 ≠ 0 := by positivity
  have f1 : potentialRe (cylinderMetric 0) (toCylinderFrame (referenceConfiguration 0 y)) w = 0 := by
    rw [(hAA 0 w).1, ← hzdef, hAt, hAh, hchi, smul_smul, smul_smul, ← add_smul]
    convert zero_smul ℝ (torusVector y) using 2; ring
  have f2 : potentialIm (cylinderMetric 0) (toCylinderFrame (referenceConfiguration 0 y)) w = -torusVector y := by
    rw [(hAA 0 w).2, ← hzdef, hAt, hAh, hchi, smul_smul, smul_smul, ← add_smul, ← neg_one_smul ℝ (torusVector y)]
    congr 1; field_simp; linarith [hr2]
  have f3 : firstFiberPotential (toCylinderFrame (referenceConfiguration 0 y)) w = 0 := by rw [(hn w).2.1, ← hzdef, ha1, hchi]; simp
  have f4 : secondFiberPotential (toCylinderFrame (referenceConfiguration 0 y)) w = 0 := by rw [(hn w).2.2, ← hzdef, ha3, hchi]; simp
  have f5 : spinorField (toCylinderFrame (referenceConfiguration 0 y)) w = 0 := by
    have := hphZ w
    rw [← hzdef, hphc, hchi, sub_self, zero_smul] at this
    unfold spinorPlaneFrame at this
    rw [← norm_eq_zero, ← norm_quaternionMul_quaternionExpJ (w.im / 2), this, norm_zero]
  obtain ⟨r0, r2, r1, r3⟩ := fieldSymmetryAction_rotationLift_fst 0 (torusExpIm y w) (Y w)
  simp only [Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero, neg_zero, zero_add] at r0 r2
  rw [hcY]
  refine fieldSpace_ext ?_ ?_ ?_ ?_ ?_
  · rw [r0]
    apply eq_of_exp_smul_eq (s := (cylinderMetric 0).logConformalFactor w)
    change Real.exp ((cylinderMetric 0).logConformalFactor w) • ((planarGaugeAction (cylinderMetric 0) (torusExpIm y) Y w).fst 0 - (toCylinderFrame (referenceConfiguration 0 y) w).fst 0) = _
    rw [smul_sub]
    change potentialRe (cylinderMetric 0) (planarGaugeAction (cylinderMetric 0) (torusExpIm y) Y) w - potentialRe (cylinderMetric 0) (toCylinderFrame (referenceConfiguration 0 y)) w = _
    rw [e1, f1, sub_zero, potentialRe, map_smul]
  · rw [r1]
    change firstFiberPotential (planarGaugeAction (cylinderMetric 0) (torusExpIm y) Y) w - firstFiberPotential (toCylinderFrame (referenceConfiguration 0 y)) w = _
    rw [e3, f3, sub_zero]; rfl
  · rw [r2]
    apply eq_of_exp_smul_eq (s := (cylinderMetric 0).logConformalFactor w)
    change Real.exp ((cylinderMetric 0).logConformalFactor w) • ((planarGaugeAction (cylinderMetric 0) (torusExpIm y) Y w).fst 2 - (toCylinderFrame (referenceConfiguration 0 y) w).fst 2) = _
    rw [smul_sub]
    change potentialIm (cylinderMetric 0) (planarGaugeAction (cylinderMetric 0) (torusExpIm y) Y) w - potentialIm (cylinderMetric 0) (toCylinderFrame (referenceConfiguration 0 y)) w = _
    rw [e2, f2, potentialIm, map_smul]; abel
  · rw [r3]
    change secondFiberPotential (planarGaugeAction (cylinderMetric 0) (torusExpIm y) Y) w - secondFiberPotential (toCylinderFrame (referenceConfiguration 0 y)) w = _
    rw [e4, f4, sub_zero]; rfl
  · change spinorField (planarGaugeAction (cylinderMetric 0) (torusExpIm y) Y) w - spinorField (toCylinderFrame (referenceConfiguration 0 y)) w = bifundamentalDoubletFirstRep.positiveAction (rotationLift 0 (torusExpIm y w)) (Y w).snd
    rw [e5, f5, sub_zero]
    show _ = bifundamentalDoubletFirstRep.quaternionMul (quaternionExpJ (-0 / 2)) (bifundamentalDoubletFirstRep.groupAction (torusExpIm y w) (Y w).snd)
    rw [neg_zero, zero_div, quaternionExpJ_zero, bifundamentalDoubletFirstRep_isQuaternionicUnitary.quaternionMul_one]; rfl

end DefectDensityGaugeInvariance
end MonopoleEquations
