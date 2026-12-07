import MonopoleEquations.RadialAndCylinderGauges.CylinderCoverGluing
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace LinearizedDbarForm
open PlanarFieldEquations

def mkField (x0 x1 x2 x3 : GaugeAlgebra) (y : MatterSpace) : FieldSpace := WithLp.toLp 2 (WithLp.toLp 2 ![x0, x1, x2, x3], y)

@[simp] lemma mkField_fst_zero (x0 x1 x2 x3 : GaugeAlgebra) (y : MatterSpace) : (mkField x0 x1 x2 x3 y).fst 0 = x0 := rfl
@[simp] lemma mkField_fst_one (x0 x1 x2 x3 : GaugeAlgebra) (y : MatterSpace) : (mkField x0 x1 x2 x3 y).fst 1 = x1 := rfl
@[simp] lemma mkField_fst_two (x0 x1 x2 x3 : GaugeAlgebra) (y : MatterSpace) : (mkField x0 x1 x2 x3 y).fst 2 = x2 := rfl
@[simp] lemma mkField_fst_three (x0 x1 x2 x3 : GaugeAlgebra) (y : MatterSpace) : (mkField x0 x1 x2 x3 y).fst 3 = x3 := rfl
@[simp] lemma mkField_snd (x0 x1 x2 x3 : GaugeAlgebra) (y : MatterSpace) : (mkField x0 x1 x2 x3 y).snd = y := rfl

lemma fieldSpace_ext {u w : FieldSpace} (h0 : u.fst 0 = w.fst 0) (h1 : u.fst 1 = w.fst 1) (h2 : u.fst 2 = w.fst 2)
    (h3 : u.fst 3 = w.fst 3) (hs : u.snd = w.snd) : u = w := by
  apply WithLp.ofLp_injective
  refine Prod.ext ?_ hs
  refine PiLp.ext fun i => ?_
  fin_cases i <;> assumption

section
lemma star_imaginaryUnits_one : star (imaginaryUnits 1) = -imaginaryUnits 1 := by
  ext <;> simp [imaginaryUnits]

lemma imaginaryUnits_one_mul_self : imaginaryUnits 1 * imaginaryUnits 1 = -1 := by
  ext <;> simp [imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]

lemma imaginaryUnitAction_one_apply_apply (ψ : MatterSpace) : imaginaryUnitAction 1 (imaginaryUnitAction 1 ψ) = -ψ := by
  have hv : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)
  show (bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 1) * bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 1)) ψ = -ψ
  rw [← hv.quaternionMul_mul, imaginaryUnits_one_mul_self, map_neg, hv.quaternionMul_one]; rfl

lemma inner_imaginaryUnitAction_one_left (ψ φ : MatterSpace) : ⟪imaginaryUnitAction 1 ψ, φ⟫ = -⟪ψ, imaginaryUnitAction 1 φ⟫ := by
  have hv : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)
  rw [imaginaryUnitAction, hv.inner_quaternionMul_left, star_imaginaryUnits_one, map_neg, ContinuousLinearMap.neg_apply, inner_neg_right]

def complexStructureLinear : FieldSpace →ₗ[ℝ] FieldSpace where
  toFun w := mkField (-w.fst 2) (-w.fst 3) (w.fst 0) (w.fst 1) (imaginaryUnitAction 1 w.snd)
  map_add' u w := by
    apply fieldSpace_ext <;> simp only [mkField_fst_zero, mkField_fst_one, mkField_fst_two, mkField_fst_three, mkField_snd, WithLp.add_fst, WithLp.add_snd,
      PiLp.add_apply, map_add, neg_add]
  map_smul' r w := by
    apply fieldSpace_ext <;> simp only [mkField_fst_zero, mkField_fst_one, mkField_fst_two, mkField_fst_three, mkField_snd, WithLp.smul_fst, WithLp.smul_snd,
      PiLp.smul_apply, map_smul, smul_neg, RingHom.id_apply]

section
local instance instContinuousSMulFieldSpace : ContinuousSMul ℝ FieldSpace := IsBoundedSMul.continuousSMul
def complexStructure : FieldSpace →L[ℝ] FieldSpace := LinearMap.toContinuousLinearMap complexStructureLinear
end

@[simp] lemma complexStructure_apply (w : FieldSpace) : complexStructure w = mkField (-w.fst 2) (-w.fst 3) (w.fst 0) (w.fst 1) (imaginaryUnitAction 1 w.snd) := rfl

lemma inner_fieldSpace (u w : FieldSpace) : ⟪u, w⟫ = ⟪u.fst 0, w.fst 0⟫ + ⟪u.fst 1, w.fst 1⟫ + ⟪u.fst 2, w.fst 2⟫ +
    ⟪u.fst 3, w.fst 3⟫ + ⟪u.snd, w.snd⟫ := by
  rw [WithLp.prod_inner_apply, PiLp.inner_apply, Fin.sum_univ_four]; rfl

lemma isOrthogonalComplexStructure_complexStructure : IsOrthogonalComplexStructure complexStructure := by
  constructor
  · intro w
    apply fieldSpace_ext <;> simp [imaginaryUnitAction_one_apply_apply]
  · intro u w
    rw [inner_fieldSpace, inner_fieldSpace]
    simp only [complexStructure_apply, mkField_fst_zero, mkField_fst_one, mkField_fst_two, mkField_fst_three, mkField_snd, inner_neg_left, inner_neg_right,
      inner_imaginaryUnitAction_one_left]
    ring
end

section
variable (t : GaugeFactor 2 2 → ℝ)

lemma infinitesimalActionDual_add_left (x y w : MatterSpace) : bifundamentalDoubletFirstRep.infinitesimalActionDual (x + y) w = bifundamentalDoubletFirstRep.infinitesimalActionDual x w + bifundamentalDoubletFirstRep.infinitesimalActionDual y w := by
  refine PiLp.ext fun α => ?_; simp [QuaternionicRepresentation.infinitesimalActionDual, inner_add_left]
lemma infinitesimalActionDual_add_right (x w w' : MatterSpace) : bifundamentalDoubletFirstRep.infinitesimalActionDual x (w + w') = bifundamentalDoubletFirstRep.infinitesimalActionDual x w + bifundamentalDoubletFirstRep.infinitesimalActionDual x w' := by
  refine PiLp.ext fun α => ?_; simp [QuaternionicRepresentation.infinitesimalActionDual, inner_add_right]
lemma infinitesimalActionDual_smul_left (r : ℝ) (x w : MatterSpace) : bifundamentalDoubletFirstRep.infinitesimalActionDual (r • x) w = r • bifundamentalDoubletFirstRep.infinitesimalActionDual x w := by
  refine PiLp.ext fun α => ?_; simp [QuaternionicRepresentation.infinitesimalActionDual, real_inner_smul_left]
lemma infinitesimalActionDual_smul_right (r : ℝ) (x w : MatterSpace) : bifundamentalDoubletFirstRep.infinitesimalActionDual x (r • w) = r • bifundamentalDoubletFirstRep.infinitesimalActionDual x w := by
  refine PiLp.ext fun α => ?_; simp [QuaternionicRepresentation.infinitesimalActionDual, real_inner_smul_right]

abbrev ZerothOrderParams : Type := (ℝ × ℝ) × FieldSpace × (MatterSpace →L[ℝ] EquationSpace)

def zerothOrderTerm (p : ZerothOrderParams) (w : FieldSpace) : FieldSpace :=
  mkField
   (-InfinitesimalGaugeAlgebra.bracket (p.2.1.fst 0) (w.fst 0) - InfinitesimalGaugeAlgebra.bracket (p.2.1.fst 2) (w.fst 2) - p.1.1 • w.fst 0 - p.1.2 • w.fst 2 -
      InfinitesimalGaugeAlgebra.bracket (p.2.1.fst 1) (w.fst 1) - InfinitesimalGaugeAlgebra.bracket (p.2.1.fst 3) (w.fst 3) - (2 : ℝ) • InfinitesimalGaugeAlgebra.couplingScale t (bifundamentalDoubletFirstRep.infinitesimalActionDual p.2.1.snd w.snd))
   ((p.2.2 w.snd).fst 0 + (2 : ℝ) • InfinitesimalGaugeAlgebra.couplingScale t (bifundamentalDoubletFirstRep.polarizedMomentMap 0 p.2.1.snd w.snd) - InfinitesimalGaugeAlgebra.bracket (p.2.1.fst 0) (w.fst 1) -
      p.1.1 • w.fst 1 - InfinitesimalGaugeAlgebra.bracket (p.2.1.fst 2) (w.fst 3) - p.1.2 • w.fst 3 + InfinitesimalGaugeAlgebra.bracket (p.2.1.fst 1) (w.fst 0) +
      InfinitesimalGaugeAlgebra.bracket (p.2.1.fst 3) (w.fst 2))
   ((p.2.2 w.snd).fst 1 + (2 : ℝ) • InfinitesimalGaugeAlgebra.couplingScale t (bifundamentalDoubletFirstRep.polarizedMomentMap 1 p.2.1.snd w.snd) - InfinitesimalGaugeAlgebra.bracket (p.2.1.fst 0) (w.fst 2) +
      InfinitesimalGaugeAlgebra.bracket (p.2.1.fst 2) (w.fst 0) - InfinitesimalGaugeAlgebra.bracket (p.2.1.fst 3) (w.fst 1) + InfinitesimalGaugeAlgebra.bracket (p.2.1.fst 1) (w.fst 3))
   ((p.2.2 w.snd).fst 2 + (2 : ℝ) • InfinitesimalGaugeAlgebra.couplingScale t (bifundamentalDoubletFirstRep.polarizedMomentMap 2 p.2.1.snd w.snd) - InfinitesimalGaugeAlgebra.bracket (p.2.1.fst 0) (w.fst 3) +
      InfinitesimalGaugeAlgebra.bracket (p.2.1.fst 2) (w.fst 1) + InfinitesimalGaugeAlgebra.bracket (p.2.1.fst 3) (w.fst 0) - InfinitesimalGaugeAlgebra.bracket (p.2.1.fst 1) (w.fst 2))
   ((p.2.2 w.snd).snd - (bifundamentalDoubletFirstRep.symbol 0 (infinitesimalRepresentation (w.fst 0) p.2.1.snd) + bifundamentalDoubletFirstRep.symbol 1 (infinitesimalRepresentation (w.fst 1) p.2.1.snd) +
      bifundamentalDoubletFirstRep.symbol 2 (infinitesimalRepresentation (w.fst 2) p.2.1.snd) + bifundamentalDoubletFirstRep.symbol 3 (infinitesimalRepresentation (w.fst 3) p.2.1.snd)) - infinitesimalRepresentation (p.2.1.fst 0) w.snd +
      imaginaryUnitAction 1 (infinitesimalRepresentation (p.2.1.fst 2) w.snd) - (1 / 2 : ℝ) • (p.1.1 • w.snd - p.1.2 • imaginaryUnitAction 1 w.snd) +
      imaginaryUnitAction 0 (infinitesimalRepresentation (p.2.1.fst 1) w.snd) + imaginaryUnitAction 2 (infinitesimalRepresentation (p.2.1.fst 3) w.snd))

def zerothOrderTermBilinear : ZerothOrderParams →ₗ[ℝ] FieldSpace →ₗ[ℝ] FieldSpace :=
  LinearMap.mk₂ ℝ (zerothOrderTerm t)
    (fun p p' w => by
      apply fieldSpace_ext <;> simp only [zerothOrderTerm, mkField_fst_zero, mkField_fst_one, mkField_fst_two, mkField_fst_three, mkField_snd, Prod.fst_add, Prod.snd_add,
        WithLp.add_fst, WithLp.add_snd, PiLp.add_apply, map_add, ContinuousLinearMap.add_apply, infinitesimalActionDual_add_left,
        add_smul, smul_add] <;> module)
    (fun r p w => by
      apply fieldSpace_ext <;> simp only [zerothOrderTerm, mkField_fst_zero, mkField_fst_one, mkField_fst_two, mkField_fst_three, mkField_snd, Prod.smul_fst, Prod.smul_snd,
        WithLp.smul_fst, WithLp.smul_snd, PiLp.smul_apply, map_smul, ContinuousLinearMap.smul_apply, infinitesimalActionDual_smul_left,
        smul_eq_mul, mul_smul, smul_add, smul_sub, smul_neg] <;> module)
    (fun p w w' => by
      apply fieldSpace_ext <;> simp only [zerothOrderTerm, mkField_fst_zero, mkField_fst_one, mkField_fst_two, mkField_fst_three, mkField_snd,
        WithLp.add_fst, WithLp.add_snd, PiLp.add_apply, map_add, ContinuousLinearMap.add_apply, infinitesimalActionDual_add_right,
        smul_add] <;> module)
    (fun r p w => by
      apply fieldSpace_ext <;> simp only [zerothOrderTerm, mkField_fst_zero, mkField_fst_one, mkField_fst_two, mkField_fst_three, mkField_snd,
        WithLp.smul_fst, WithLp.smul_snd, PiLp.smul_apply, map_smul, ContinuousLinearMap.smul_apply, infinitesimalActionDual_smul_right,
        smul_add, smul_sub, smul_neg] <;> module)

section
local instance instContinuousSMulRealFieldSpace : ContinuousSMul ℝ FieldSpace := IsBoundedSMul.continuousSMul
local instance instContinuousSMulZerothOrderParams : ContinuousSMul ℝ ZerothOrderParams := IsBoundedSMul.continuousSMul
local instance instContinuousSMulFieldSpaceCLM : ContinuousSMul ℝ (FieldSpace →L[ℝ] FieldSpace) := IsBoundedSMul.continuousSMul
def zerothOrderTermCLM : ZerothOrderParams →L[ℝ] FieldSpace →L[ℝ] FieldSpace :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (FieldSpace →ₗ[ℝ] FieldSpace) ≃ₗ[ℝ] (FieldSpace →L[ℝ] FieldSpace)).toLinearMap ∘ₗ zerothOrderTermBilinear t)
end

lemma zerothOrderTermCLM_apply (p : ZerothOrderParams) (w : FieldSpace) : zerothOrderTermCLM t p w = zerothOrderTerm t p w := rfl
end

end LinearizedDbarForm
end MonopoleEquations
