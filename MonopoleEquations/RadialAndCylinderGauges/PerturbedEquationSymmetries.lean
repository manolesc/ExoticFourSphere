import MonopoleEquations.RadialAndCylinderGauges.CylinderCoverGluing
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter
noncomputable section
namespace MonopoleEquations
namespace BranchedCoverPerturbedEquations
open PlanarFieldEquations

theorem mem_allTypes_of_mem_positiveClassTypes [Fact TypeClassificationProperties] {y : Fin 4 → ℝ} (hy : y ∈ positiveClassTypes) : y ∈ allTypes := (Fact.out : TypeClassificationProperties).2.2.2.1 hy

theorem boundedPolynomialMap_zero_eval (v : MatterSpace) : (0 : BoundedPolynomialMap).eval v = 0 := by simp [BoundedPolynomialMap.eval]

theorem perturbedEquations_eq_fieldEquations_of_eq_zero {t : GaugeFactor 2 2 → ℝ} {m : WarpedMetric} {e : ℂ → BoundedPolynomialMap} {c : ℂ → FieldSpace} {z : ℂ} (h : e z = 0) :
    perturbedEquations t m e c z = fieldEquations t m c z := by simp [perturbedEquations, h, boundedPolynomialMap_zero_eval]

theorem one_lt_rpow_two_thirds_of_two_le {R : ℝ} (hR : 2 ≤ R) : 1 < R ^ (2 / 3 : ℝ) :=
  Real.one_lt_rpow (by linarith) (by norm_num)

theorem polynomialToBranchedFrame_eq_zero_of_norm_le [Fact AdmissiblePerturbationOperations] {R₁ R₂ : ℝ} {e : ℂ → BoundedPolynomialMap} (hR : 2 ≤ R₁) (hP : AdmissiblePerturbation R₁ R₂ (-Real.pi) e)
    {u : ℂ} (hu : ‖u‖ ≤ R₁ ^ (2 / 3 : ℝ)) : polynomialToBranchedFrame e u = 0 :=
  ((Fact.out : AdmissiblePerturbationOperations).2.1 R₁ R₂ e hR hP).1.eq_zero_of_norm_le_or_ge u (Or.inl hu)

theorem eq_conjugate_rotationLift_neg_of_admissiblePerturbation {R₁ R₂ : ℝ} {e : ℂ → BoundedPolynomialMap} (hP : AdmissiblePerturbation R₁ R₂ (-Real.pi) e) :
    ∀ z, e z = (e (-z)).conjugate (rotationLift (-Real.pi) 1) := by
  intro z
  have h := hP.eq_conj_rotation z
  have h1 : Complex.exp (((-Real.pi : ℝ) : ℂ) * Complex.I) = -1 := by
    push_cast; rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
  rw [h1, neg_one_mul] at h
  exact h

theorem expTwoThirds_three_halves_mul_log {u : ℂ} (hu : u ≠ 0) : expTwoThirds (3 / 2 * Complex.log u) = u := by
  simp only [expTwoThirds]
  rw [show (2 : ℂ) / 3 * (3 / 2 * Complex.log u) = Complex.log u by ring, Complex.exp_log hu]

theorem expTwoThirds_add_three_mul_piMulI (w : ℂ) : expTwoThirds (w + 3 * piMulI) = expTwoThirds w := by
  simp only [expTwoThirds, piMulI]
  rw [show (2 : ℂ) / 3 * (w + 3 * ((Real.pi : ℂ) * Complex.I)) = 2 / 3 * w + 2 * Real.pi * Complex.I by ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

theorem exp_add_two_mul_piMulI (w : ℂ) : Complex.exp (w + 2 * piMulI) = Complex.exp w := by
  simp only [piMulI]
  rw [show w + 2 * ((Real.pi : ℂ) * Complex.I) = w + 2 * Real.pi * Complex.I by ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

theorem mem_puncturedPlane_of_ne_zero {z : ℂ} (h : z ≠ 0) : z ∈ puncturedPlane := Set.mem_compl_singleton_iff.mpr h

theorem rotationLift_mem_unitary [Fact FrameChangeActionProperties] (α : ℝ) {h : GaugeAmbientAlgebra 2 2} (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) :
    rotationLift α h ∈ unitary (SpinGaugeMonoid 2 2) := by
  obtain ⟨-, -, -, -, hr, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := (Fact.out : FrameChangeActionProperties)
  exact hr α h hh

theorem torusExp_mem_unitary [Fact FrameChangeActionProperties] (y : Fin 4 → ℝ) (θ : ℝ) : torusExp y θ ∈ unitary (GaugeAmbientAlgebra 2 2) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hr, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := (Fact.out : FrameChangeActionProperties)
  exact hr y θ

theorem contDiff_fieldSymmetryAction [Fact FrameChangeActionProperties] : ContDiff ℝ ∞ (fieldSymmetryAction : SpinGaugeMonoid 2 2 → FieldSpace →L[ℝ] FieldSpace) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hr, -⟩ := (Fact.out : FrameChangeActionProperties)
  exact hr

theorem norm_equationSymmetryAction_of_mem_unitary [Fact FrameChangeActionProperties] {k : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (y : EquationSpace) : ‖equationSymmetryAction k y‖ = ‖y‖ :=
  ((Fact.out : FrameChangeActionProperties).1 k 1 hk (one_mem _)).2.2.2.2.1 y

theorem norm_fieldSymmetryAction_of_mem_unitary [Fact FrameChangeActionProperties] {k : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (v : FieldSpace) : ‖fieldSymmetryAction k v‖ = ‖v‖ :=
  ((Fact.out : FrameChangeActionProperties).1 k 1 hk (one_mem _)).2.2.2.1 v

theorem fieldSymmetryAction_snd (k : SpinGaugeMonoid 2 2) (v : FieldSpace) : (fieldSymmetryAction k v).snd = bifundamentalDoubletFirstRep.positiveAction k v.snd := rfl

theorem norm_positiveAction_of_mem_unitary [Fact FrameChangeActionProperties] {k : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (w : MatterSpace) :
    ‖bifundamentalDoubletFirstRep.positiveAction k w‖ = ‖w‖ := by
  have h := norm_fieldSymmetryAction_of_mem_unitary hk (WithLp.toLp 2 (0, w) : FieldSpace)
  have e : (fieldSymmetryAction k (WithLp.toLp 2 (0, w) : FieldSpace)).fst = 0 := by
    simp [fieldSymmetryAction, orthogonalSumProd, orthogonalSumFst]
  rw [WithLp.prod_norm_eq_of_L2, WithLp.prod_norm_eq_of_L2, e, fieldSymmetryAction_snd] at h
  simpa using h

theorem contDiff_quaternionExpJ : ContDiff ℝ ∞ quaternionExpJ := by
  have e : quaternionExpJ = fun a => Real.cos a • (1 : ℍ) + Real.sin a • quaternionMk 0 0 1 0 := by
    funext a; ext <;> simp [quaternionExpJ]
  rw [e]
  exact (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)

theorem contDiff_rotationLift_im_one : ContDiff ℝ ∞ (fun w : ℂ => rotationLift w.im 1) := by
  have him : ContDiff ℝ ∞ (fun w : ℂ => w.im) := Complex.imCLM.contDiff
  exact (contDiff_quaternionExpJ.comp (him.neg.div_const 2)).prodMk ((contDiff_quaternionExpJ.comp (him.div_const 2)).prodMk contDiff_const)

theorem contDiff_toCylinderFrame_of_contDiffOn [Fact FrameChangeActionProperties] {c : ℂ → FieldSpace} (hc : ContDiffOn ℝ ∞ c puncturedPlane) : ContDiff ℝ ∞ (toCylinderFrame c) := by
  have hce : ContDiff ℝ ∞ (fun w => c (Complex.exp w)) :=
    hc.comp_contDiff Complex.contDiff_exp (fun w => mem_puncturedPlane_of_ne_zero (Complex.exp_ne_zero w))
  exact (contDiff_fieldSymmetryAction.comp contDiff_rotationLift_im_one).clm_apply hce

end BranchedCoverPerturbedEquations
end MonopoleEquations
