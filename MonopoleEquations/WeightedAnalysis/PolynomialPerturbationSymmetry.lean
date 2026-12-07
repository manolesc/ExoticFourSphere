import MonopoleEquations.WeightedAnalysis.GenericPerturbations
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace PolynomialPerturbation
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

theorem continuousSMul_equationSpace : ContinuousSMul ℝ EquationSpace := IsBoundedSMul.continuousSMul
theorem continuousSMul_matterSpace : ContinuousSMul ℝ MatterSpace := IsBoundedSMul.continuousSMul
attribute [local instance] continuousSMul_equationSpace continuousSMul_matterSpace

theorem fieldNormalization_snd (D : CouplingPath) (s : ℝ) (z : ℂ) (w : FieldSpace) : (D.fieldNormalization s z w).snd = D.spinorWeight s z • w.snd := rfl
theorem fieldNegationSymmetry_snd (w : FieldSpace) : (fieldNegationSymmetry w).snd = bifundamentalDoubletFirstRep.positiveAction negationLift w.snd := rfl
theorem fieldSpace_add_snd (a b : FieldSpace) : (a + b).snd = a.snd + b.snd := rfl
theorem fieldSpace_smul_snd (c : ℝ) (b : FieldSpace) : (c • b).snd = c • b.snd := rfl
theorem gaugeAction_snd (m : WarpedMetric) (g : ℂ → GaugeAmbientAlgebra 2 2) (c : ℂ → FieldSpace) (z : ℂ) :
    (planarGaugeAction m g c z).snd = bifundamentalDoubletFirstRep.groupAction (g z) (c z).snd := rfl
theorem equationNormalization_snd (D : CouplingPath) (s : ℝ) (z : ℂ) (y : EquationSpace) : (D.equationNormalization s z y).snd = D.spinorDualWeight s z • y.snd := rfl
theorem equationNormalization_fst_apply (D : CouplingPath) (s : ℝ) (z : ℂ) (y : EquationSpace) (k : Fin 3) :
    (D.equationNormalization s z y).fst k = (![D.fiberConnectionDualWeight s z, D.baseConnectionDualWeight s z, D.fiberConnectionDualWeight s z] k) • InfinitesimalGaugeAlgebra.couplingScale D.invSqrtTwiceCoupling (y.fst k) := by
  fin_cases k <;> rfl
theorem mkField_snd (a : Fin 4 → GaugeAlgebra) (φ : MatterSpace) : (mkField a φ).snd = φ := rfl
theorem referenceConfigurationAt_snd (D : CouplingPath) (s : ℝ) (z : ℂ) : (D.referenceConfigurationAt s z).snd = (1 - diskCutoff z) • basePointSpinor := by
  change (1 - diskCutoff z) • basePointSpinor + (0 : MatterSpace) = _
  rw [add_zero]
theorem configuration_snd (D : CouplingPath) (s : ℝ) (u : ℂ → FieldSpace) (z : ℂ) :
    (D.configuration s u z).snd = (1 - diskCutoff z) • basePointSpinor + D.spinorWeight s z • (u z).snd := by
  change (D.referenceConfigurationAt s z).snd + (D.fieldNormalization s z (u z)).snd = _
  rw [referenceConfigurationAt_snd]; rfl
theorem variation_snd (D : CouplingPath) (s : ℝ) (u : ℂ → FieldSpace) (z : ℂ) : (D.variation s u z).snd = D.spinorWeight s z • (u z).snd := rfl
theorem neg_mem_puncturedPlane {z : ℂ} (hz : z ∈ originComplement) : -z ∈ originComplement := by
  simpa [originComplement] using hz
theorem zero_eval (v : MatterSpace) : (0 : BoundedPolynomialMap).eval v = 0 := by simp [BoundedPolynomialMap.eval]

section
variable [Fact FrameChangeActionProperties]
theorem negationLift_eq_rotationLift : negationLift = rotationLift (-Real.pi) imaginaryUnitGauge := (Fact.out : FrameChangeActionProperties).2.2.2.2.2.2.1
theorem imaginaryUnitGauge_mem_unitary : imaginaryUnitGauge ∈ unitary (GaugeAmbientAlgebra 2 2) := (Fact.out : FrameChangeActionProperties).2.2.2.2.2.2.2.2.1
theorem negationLift_mem_unitary : negationLift ∈ unitary (SpinGaugeMonoid 2 2) := by
  rw [negationLift_eq_rotationLift]; exact (Fact.out : FrameChangeActionProperties).2.2.2.2.1 _ _ imaginaryUnitGauge_mem_unitary
theorem positiveAction_negationLift_basePointSpinor : bifundamentalDoubletFirstRep.positiveAction negationLift basePointSpinor = basePointSpinor := (Fact.out : FrameChangeActionProperties).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem fieldNegationSymmetry_fieldNegationSymmetry (w : FieldSpace) : fieldNegationSymmetry (fieldNegationSymmetry w) = w := (Fact.out : FrameChangeActionProperties).2.2.2.2.2.2.2.2.2.2.2.2.2.1 w
theorem equationNegationSymmetry_equationNegationSymmetry (y : EquationSpace) : equationNegationSymmetry (equationNegationSymmetry y) = y := (Fact.out : FrameChangeActionProperties).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 y
theorem norm_fieldNegationSymmetry (w : FieldSpace) : ‖fieldNegationSymmetry w‖ = ‖w‖ := ((Fact.out : FrameChangeActionProperties).1 negationLift negationLift negationLift_mem_unitary negationLift_mem_unitary).2.2.2.1 w
theorem eval_conjugate_positiveAction (k : SpinGaugeMonoid 2 2) (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (p : BoundedPolynomialMap) (v : MatterSpace) :
    (p.conjugate k).eval (bifundamentalDoubletFirstRep.positiveAction k v) = equationSymmetryAction k (p.eval v) := ((Fact.out : FrameChangeActionProperties).1 k k hk hk).2.2.2.2.2.1 p v
theorem conjugate_eq_conjugate_of_isEquivariant (k : SpinGaugeMonoid 2 2) (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (p : BoundedPolynomialMap) (hp : p.IsEquivariant) :
    p.conjugate k = p.conjugate (k.1, k.2.1, 1) := (((Fact.out : FrameChangeActionProperties).1 k k hk hk).2.2.2.2.2.2.1 p hp).2
theorem contDiff_eval_uncurry : ContDiff ℝ ∞ (fun p : BoundedPolynomialMap × MatterSpace => p.1.eval p.2) := (Fact.out : FrameChangeActionProperties).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem positiveAction_negationLift_positiveAction_negationLift (v : MatterSpace) : bifundamentalDoubletFirstRep.positiveAction negationLift (bifundamentalDoubletFirstRep.positiveAction negationLift v) = v :=
  congrArg (fun w : FieldSpace => w.snd) (fieldNegationSymmetry_fieldNegationSymmetry (mkField 0 v))
theorem admissiblePerturbation_apply_neg {R₁ R₂ : ℝ} {e : ℂ → BoundedPolynomialMap} (he : AdmissiblePerturbation R₁ R₂ (-Real.pi) e) (z : ℂ) : e (-z) = (e z).conjugate negationLift := by
  have h1 := he.eq_conj_rotation (-z)
  have hexp : Complex.exp (((-Real.pi : ℝ) : ℂ) * Complex.I) * -z = z := by
    rw [show ((-Real.pi : ℝ) : ℂ) * Complex.I = -(Real.pi * Complex.I) by push_cast; ring, Complex.exp_neg,
      Complex.exp_pi_mul_I]
    simp
  rw [hexp] at h1
  rw [h1, conjugate_eq_conjugate_of_isEquivariant negationLift negationLift_mem_unitary (e z) (he.isEquivariant z), negationLift_eq_rotationLift]
  rfl
theorem differentiable_eval (p : BoundedPolynomialMap) : Differentiable ℝ p.eval :=
  (contDiff_eval_uncurry.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
theorem eval_conjugate_negationLift (p : BoundedPolynomialMap) (v : MatterSpace) : (p.conjugate negationLift).eval (bifundamentalDoubletFirstRep.positiveAction negationLift v) = equationNegationSymmetry (p.eval v) := eval_conjugate_positiveAction negationLift negationLift_mem_unitary p v
theorem fderiv_eval_conjugate_negationLift (p : BoundedPolynomialMap) (a h : MatterSpace) :
    fderiv ℝ (p.conjugate negationLift).eval (bifundamentalDoubletFirstRep.positiveAction negationLift a) (bifundamentalDoubletFirstRep.positiveAction negationLift h) = equationNegationSymmetry (fderiv ℝ p.eval a h) := by
  have h1 : HasFDerivAt (fun v => (p.conjugate negationLift).eval (bifundamentalDoubletFirstRep.positiveAction negationLift v))
      ((fderiv ℝ (p.conjugate negationLift).eval (bifundamentalDoubletFirstRep.positiveAction negationLift a)).comp (bifundamentalDoubletFirstRep.positiveAction negationLift)) a :=
    ((differentiable_eval (p.conjugate negationLift)) (bifundamentalDoubletFirstRep.positiveAction negationLift a)).hasFDerivAt.comp a (bifundamentalDoubletFirstRep.positiveAction negationLift).hasFDerivAt
  have h2 : HasFDerivAt (fun v => equationNegationSymmetry (p.eval v)) (equationNegationSymmetry.comp (fderiv ℝ p.eval a)) a :=
    equationNegationSymmetry.hasFDerivAt.comp a ((differentiable_eval p) a).hasFDerivAt
  have hf : (fun v => (p.conjugate negationLift).eval (bifundamentalDoubletFirstRep.positiveAction negationLift v)) = fun v => equationNegationSymmetry (p.eval v) :=
    funext fun v => eval_conjugate_negationLift p v
  rw [hf] at h1
  have h4 := DFunLike.congr_fun (h1.unique h2) h
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply] at h4
  exact h4
theorem spinGaugeMonoid_mk_mem_unitary {h : GaugeAmbientAlgebra 2 2} (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) : ((1, 1, h) : SpinGaugeMonoid 2 2) ∈ unitary (SpinGaugeMonoid 2 2) := by
  rw [Unitary.mem_iff]
  refine ⟨Prod.ext (by simp) (Prod.ext (by simp) ?_), Prod.ext (by simp) (Prod.ext (by simp) ?_)⟩
  · simpa using Unitary.star_mul_self_of_mem hh
  · simpa using Unitary.mul_star_self_of_mem hh
theorem eval_groupAction_of_isEquivariant {p : BoundedPolynomialMap} (hp : p.IsEquivariant) {h : GaugeAmbientAlgebra 2 2} (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) (v : MatterSpace) :
    p.eval (bifundamentalDoubletFirstRep.groupAction h v) = equationSymmetryAction (1, 1, h) (p.eval v) := by
  have := eval_conjugate_positiveAction (1, 1, h) (spinGaugeMonoid_mk_mem_unitary hh) p v
  rw [hp h hh] at this
  rw [← this]
  congr 1
  change bifundamentalDoubletFirstRep.groupAction h v = bifundamentalDoubletFirstRep.quaternionMul 1 (bifundamentalDoubletFirstRep.groupAction h v)
  rw [QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary.quaternionMul_one]; rfl
end

theorem equationSymmetryAction_gauge_fst (g : GaugeAmbientAlgebra 2 2) (w : EquationSpace) (a : Fin 3) : (equationSymmetryAction (1, 1, g) w).fst a = InfinitesimalGaugeAlgebra.adjointAction g (w.fst a) := by
  change selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction g) w.fst a = _
  simp [selfDualTensorMap, conjImMatrix_one, ite_smul]
theorem equationSymmetryAction_gauge_snd (g : GaugeAmbientAlgebra 2 2) (w : EquationSpace) : (equationSymmetryAction (1, 1, g) w).snd = bifundamentalDoubletFirstRep.groupAction g w.snd := by
  change bifundamentalDoubletFirstRep.quaternionMul 1 (bifundamentalDoubletFirstRep.groupAction g w.snd) = _
  rw [QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary.quaternionMul_one]; rfl
theorem equationSpace_ext {w w' : EquationSpace} (h1 : ∀ a, w.fst a = w'.fst a) (h2 : w.snd = w'.snd) : w = w' := by
  apply WithLp.ofLp_injective 2
  exact Prod.ext (PiLp.ext h1) h2
section
variable [Fact FieldComponentProperties]
theorem equationNegationSymmetry_equationNormalization (D : CouplingPath) (s : ℝ) (z : ℂ) (y : EquationSpace) : equationNegationSymmetry (D.equationNormalization s z y) = D.equationNormalization s z (equationNegationSymmetry y) := by
  have a1 := congrArg (fun L => L (equationCouplingScale D.invSqrtTwiceCoupling y)) ((Fact.out : FieldComponentProperties).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (D.baseConnectionDualWeight s z) (D.fiberConnectionDualWeight s z) (D.spinorDualWeight s z)).2.1
  have a2 := congrArg (fun L => L y) ((Fact.out : FieldComponentProperties).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 D.invSqrtTwiceCoupling).2.1
  simp only [ContinuousLinearMap.comp_apply] at a1 a2
  show equationNegationSymmetry (equationDiagonal _ _ _ (equationCouplingScale D.invSqrtTwiceCoupling y)) = equationDiagonal _ _ _ (equationCouplingScale D.invSqrtTwiceCoupling (equationNegationSymmetry y))
  rw [a2, a1]
theorem equationNormalization_equationSymmetryAction (D : CouplingPath) (s : ℝ) (z : ℂ) {h : GaugeAmbientAlgebra 2 2} (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) (y : EquationSpace) :
    D.equationNormalization s z (equationSymmetryAction (1, 1, h) y) = equationSymmetryAction (1, 1, h) (D.equationNormalization s z y) := by
  apply equationSpace_ext
  · intro k
    rw [equationNormalization_fst_apply, equationSymmetryAction_gauge_fst, equationSymmetryAction_gauge_fst, equationNormalization_fst_apply, map_smul, ((Fact.out : FieldComponentProperties).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 D.invSqrtTwiceCoupling).2.2.2.2.2.2 h hh]
  · rw [equationNormalization_snd, equationSymmetryAction_gauge_snd, equationSymmetryAction_gauge_snd, equationNormalization_snd, map_smul]
theorem actOnEquation_gaugeToFibreAlgebra {h : GaugeAmbientAlgebra 2 2} (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) (y : EquationSpace) :
    (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra h).actOnEquation y = equationSymmetryAction (1, 1, h) y := ((Fact.out : FieldComponentProperties).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h hh).2 y
end
end PolynomialPerturbation
end MonopoleEquations
