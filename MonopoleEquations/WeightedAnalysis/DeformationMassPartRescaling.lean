import MonopoleEquations.WeightedAnalysis.MassTermSymmetryAdjoint
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations.FibreMassTerm
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

variable (D : CouplingPath)

theorem inv_sqrt_mul_self (x : ℝ) : (√x)⁻¹ * x = √x := by
  rcases le_or_gt x 0 with h | h
  · rw [Real.sqrt_eq_zero'.2 h]; simp
  · have e := Real.mul_self_sqrt h.le
    have hs : 0 < √x := Real.sqrt_pos.2 h
    field_simp
    linarith
theorem invSqrtTwiceCoupling_mul_two_couplings (f : GaugeFactor 2 2) : D.invSqrtTwiceCoupling f * (2 * D.couplings f) = D.sqrtTwiceCoupling f := inv_sqrt_mul_self _
theorem couplings_pos (hD : D.IsAdmissible) (f : GaugeFactor 2 2) : 0 < D.couplings f := by
  have h1 := hD.one_le_firstCoupling
  have h2 := hD.two_lt_secondCoupling
  rcases f with i | i <;> fin_cases i <;> simp [CouplingPath.couplings, doubletCouplings] <;> linarith
theorem sqrtTwiceCoupling_pos (hD : D.IsAdmissible) (f : GaugeFactor 2 2) : 0 < D.sqrtTwiceCoupling f := Real.sqrt_pos.2 (by linarith [couplings_pos D hD f])
theorem eq_zero_of_couplingScale_sqrtTwiceCoupling_eq_zero (hD : D.IsAdmissible) (x : GaugeAlgebra) (h : InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling x = 0) : x = 0 := by
  ext α
  have e := congrArg (fun y : GaugeAlgebra => y α) h
  simp only [InfinitesimalGaugeAlgebra.couplingScale_apply, PiLp.zero_apply] at e
  rcases mul_eq_zero.1 e with h' | h'
  · exact absurd h' (sqrtTwiceCoupling_pos D hD _).ne'
  · simpa using h'

theorem infinitesimalActionDual_smul_basePointSpinor (c : ℝ) (φ : MatterSpace) : bifundamentalDoubletFirstRep.infinitesimalActionDual (c • basePointSpinor) φ = c • bifundamentalDoubletFirstRep.infinitesimalActionDual basePointSpinor φ := by
  ext α; simp [QuaternionicRepresentation.infinitesimalActionDual, map_smul, inner_smul_left]
theorem polarizedMomentMap_smul_basePointSpinor (k : Fin 3) (c : ℝ) (φ : MatterSpace) : bifundamentalDoubletFirstRep.polarizedMomentMap k (c • basePointSpinor) φ = c • bifundamentalDoubletFirstRep.polarizedMomentMap k basePointSpinor φ := by
  simp [map_smul]

theorem deformationMassPart_fst_fst (t : GaugeFactor 2 2 → ℝ) (Φ : MatterSpace) (v : FieldSpace) :
    (deformationMassPart t Φ v).fst.fst = (-2 : ℝ) • InfinitesimalGaugeAlgebra.couplingScale t (bifundamentalDoubletFirstRep.infinitesimalActionDual Φ v.snd) := rfl
theorem deformationMassPart_fst_snd (t : GaugeFactor 2 2 → ℝ) (Φ : MatterSpace) (v : FieldSpace) (k : Fin 3) :
    (deformationMassPart t Φ v).fst.snd k = (-2 : ℝ) • InfinitesimalGaugeAlgebra.couplingScale t (bifundamentalDoubletFirstRep.polarizedMomentMap k Φ v.snd) := rfl
theorem deformationMassPart_snd (t : GaugeFactor 2 2 → ℝ) (Φ : MatterSpace) (v : FieldSpace) : (deformationMassPart t Φ v).snd = ∑ i, bifundamentalDoubletFirstRep.symbol i (infinitesimalRepresentation (v.fst i) Φ) := rfl
theorem fieldCouplingScale_fst (a : GaugeFactor 2 2 → ℝ) (u : FieldSpace) (i : Fin 4) : (fieldCouplingScale a u).fst i = InfinitesimalGaugeAlgebra.couplingScale a (u.fst i) := rfl
theorem fieldCouplingScale_snd (a : GaugeFactor 2 2 → ℝ) (u : FieldSpace) : (fieldCouplingScale a u).snd = u.snd := rfl
theorem equationCouplingScale_fst (a : GaugeFactor 2 2 → ℝ) (y : EquationSpace) (k : Fin 3) : (equationCouplingScale a y).fst k = InfinitesimalGaugeAlgebra.couplingScale a (y.fst k) := rfl
theorem equationCouplingScale_snd (a : GaugeFactor 2 2 → ℝ) (y : EquationSpace) : (equationCouplingScale a y).snd = y.snd := rfl
theorem deformationGaugeIncl_fst_fst (a : GaugeAlgebra) : (deformationGaugeIncl a).fst.fst = a := rfl
theorem deformationGaugeIncl_fst_snd (a : GaugeAlgebra) (k : Fin 3) : (deformationGaugeIncl a).fst.snd k = 0 := rfl
theorem deformationGaugeIncl_snd (a : GaugeAlgebra) : (deformationGaugeIncl a).snd = 0 := rfl
theorem deformationEquationIncl_fst_fst (b : EquationSpace) : (deformationEquationIncl b).fst.fst = 0 := rfl
theorem deformationEquationIncl_equation (b : EquationSpace) (k : Fin 3) : (deformationEquationIncl b).fst.snd k = b.fst k := rfl
theorem deformationEquationIncl_spinor (b : EquationSpace) : (deformationEquationIncl b).snd = b.snd := rfl

theorem rescaled_deformationMassPart_eq_smul_massTerm : ∀ (u : FieldSpace) (c : ℝ), deformationGaugeIncl (InfinitesimalGaugeAlgebra.couplingScale D.invSqrtTwiceCoupling (deformationGaugeProj (deformationMassPart D.couplings (c • basePointSpinor) (fieldCouplingScale D.sqrtTwiceCoupling u)))) +
    deformationEquationIncl (equationCouplingScale D.invSqrtTwiceCoupling (deformationEquationProj (deformationMassPart D.couplings (c • basePointSpinor) (fieldCouplingScale D.sqrtTwiceCoupling u)))) = c • D.massTerm u := by
  intro u c
  apply deformationTarget_ext
  · rw [WithLp.add_fst, WithLp.add_fst, deformationGaugeIncl_fst_fst, deformationEquationIncl_fst_fst, WithLp.smul_fst, WithLp.smul_fst, massTerm_fst_fst, deformationGaugeProj_apply, deformationMassPart_fst_fst,
      fieldCouplingScale_snd, infinitesimalActionDual_smul_basePointSpinor]
    ext α
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, PiLp.zero_apply, InfinitesimalGaugeAlgebra.couplingScale_apply, smul_eq_mul]
    linear_combination (-(c * (bifundamentalDoubletFirstRep.infinitesimalActionDual basePointSpinor u.snd) α)) * invSqrtTwiceCoupling_mul_two_couplings D α.factor
  · intro k
    rw [WithLp.add_fst, WithLp.add_snd, PiLp.add_apply, deformationGaugeIncl_fst_snd, deformationEquationIncl_equation, equationCouplingScale_fst, deformationEquationProj_fst, deformationMassPart_fst_snd, WithLp.smul_fst,
      WithLp.smul_snd, PiLp.smul_apply, massTerm_fst_snd, fieldCouplingScale_snd, polarizedMomentMap_smul_basePointSpinor]
    ext α
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, PiLp.zero_apply, InfinitesimalGaugeAlgebra.couplingScale_apply, smul_eq_mul]
    linear_combination (-(c * (bifundamentalDoubletFirstRep.polarizedMomentMap k basePointSpinor u.snd) α)) * invSqrtTwiceCoupling_mul_two_couplings D α.factor
  · rw [WithLp.add_snd, deformationGaugeIncl_snd, deformationEquationIncl_spinor, equationCouplingScale_snd, deformationEquationProj_snd, deformationMassPart_snd, WithLp.smul_snd, massTerm_snd_eq_sum_symbol_gaugeAction, zero_add, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [fieldCouplingScale_fst, map_smul, map_smul]

end MonopoleEquations.FibreMassTerm
