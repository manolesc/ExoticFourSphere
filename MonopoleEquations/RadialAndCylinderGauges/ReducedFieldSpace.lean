import MonopoleEquations.RadialAndCylinderGauges.CylinderCoverGluing
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentations
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations
namespace ReducedFieldEquations

abbrev ReducedFieldSpace : Type := OrthogonalSum (OrthogonalSum GaugeAlgebra GaugeAlgebra) MatterSpace

lemma withLp_prod_ext {α β : Type} [AddCommGroup α] [AddCommGroup β] {x y : WithLp 2 (α × β)}
    (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y := by
  obtain ⟨x⟩ := x; obtain ⟨y⟩ := y
  simp only [WithLp.toLp_fst, WithLp.toLp_snd] at h1 h2
  rw [Prod.ext h1 h2]

def reducedFieldMk (x y : GaugeAlgebra) (p : MatterSpace) : ReducedFieldSpace := WithLp.toLp 2 (WithLp.toLp 2 (x, y), p)
@[simp] lemma reducedFieldMk_fst_fst (x y : GaugeAlgebra) (p : MatterSpace) : (reducedFieldMk x y p).fst.fst = x := rfl
@[simp] lemma reducedFieldMk_fst_snd (x y : GaugeAlgebra) (p : MatterSpace) : (reducedFieldMk x y p).fst.snd = y := rfl
@[simp] lemma reducedFieldMk_snd (x y : GaugeAlgebra) (p : MatterSpace) : (reducedFieldMk x y p).snd = p := rfl
lemma reducedFieldMk_add (x y : GaugeAlgebra) (p : MatterSpace) (x' y' : GaugeAlgebra) (p' : MatterSpace) :
    reducedFieldMk x y p + reducedFieldMk x' y' p' = reducedFieldMk (x + x') (y + y') (p + p') := rfl
lemma reducedFieldMk_smul (c : ℝ) (x y : GaugeAlgebra) (p : MatterSpace) : c • reducedFieldMk x y p = reducedFieldMk (c • x) (c • y) (c • p) := rfl
lemma reducedFieldMk_eta (e : ReducedFieldSpace) : reducedFieldMk e.fst.fst e.fst.snd e.snd = e := rfl

section
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
def bilinearCLM (f : X → Y → Z) (h1 : ∀ x x' y, f (x + x') y = f x y + f x' y) (h2 : ∀ (c : ℝ) x y, f (c • x) y = c • f x y)
    (h3 : ∀ x y y', f x (y + y') = f x y + f x y') (h4 : ∀ (c : ℝ) x y, f x (c • y) = c • f x y) :
    X →L[ℝ] Y →L[ℝ] Z :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ LinearMap.mk₂ ℝ f h1 h2 h3 h4)
@[simp] lemma bilinearCLM_apply (f : X → Y → Z) h1 h2 h3 h4 (x : X) (y : Y) : bilinearCLM f h1 h2 h3 h4 x y = f x y := rfl
end

def reducedFieldProj : FieldSpace →L[ℝ] ReducedFieldSpace :=
  orthogonalSumProd (orthogonalSumProd (piLpProj GaugeAlgebra 1 ∘L orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace) (piLpProj GaugeAlgebra 3 ∘L orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace)) (orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace)
lemma reducedFieldProj_apply (v : FieldSpace) : reducedFieldProj v = reducedFieldMk (v.fst 1) (v.fst 3) v.snd := rfl

def reducedComplexStructure : ReducedFieldSpace →L[ℝ] ReducedFieldSpace :=
  orthogonalSumProd (orthogonalSumProd (-(orthogonalSumSnd GaugeAlgebra GaugeAlgebra ∘L orthogonalSumFst (OrthogonalSum GaugeAlgebra GaugeAlgebra) MatterSpace)) (orthogonalSumFst GaugeAlgebra GaugeAlgebra ∘L orthogonalSumFst (OrthogonalSum GaugeAlgebra GaugeAlgebra) MatterSpace)) (imaginaryUnitAction 1 ∘L orthogonalSumSnd (OrthogonalSum GaugeAlgebra GaugeAlgebra) MatterSpace)
lemma reducedComplexStructure_apply (e : ReducedFieldSpace) : reducedComplexStructure e = reducedFieldMk (-e.fst.snd) e.fst.fst (imaginaryUnitAction 1 e.snd) := rfl

def scaledMomentMapBilinear (t : GaugeFactor 2 2 → ℝ) (k : Fin 3) : MatterSpace →L[ℝ] MatterSpace →L[ℝ] GaugeAlgebra :=
  bilinearCLM (fun v w => scaledPolarizedMomentMap t v w k) (by intros; simp [scaledPolarizedMomentMap]) (by intros; simp [scaledPolarizedMomentMap]) (by intros; simp [scaledPolarizedMomentMap])
    (by intros; simp [scaledPolarizedMomentMap])
@[simp] lemma scaledMomentMapBilinear_apply (t : GaugeFactor 2 2 → ℝ) (k : Fin 3) (v w : MatterSpace) : scaledMomentMapBilinear t k v w = scaledPolarizedMomentMap t v w k := rfl

def reducedGaugeAction : GaugeAlgebra →L[ℝ] ReducedFieldSpace →L[ℝ] ReducedFieldSpace :=
  bilinearCLM (fun a e => reducedFieldMk (-InfinitesimalGaugeAlgebra.bracket a e.fst.fst) (-InfinitesimalGaugeAlgebra.bracket a e.fst.snd) (-infinitesimalRepresentation a e.snd))
    (by intros; simp only [reducedFieldMk_add, map_add, ContinuousLinearMap.add_apply, neg_add])
    (by intros; simp only [reducedFieldMk_smul, map_smul, ContinuousLinearMap.smul_apply, smul_neg])
    (by intros; simp only [reducedFieldMk_add, map_add, ContinuousLinearMap.add_apply, neg_add, WithLp.add_fst, WithLp.add_snd])
    (by intros; simp only [reducedFieldMk_smul, map_smul, ContinuousLinearMap.smul_apply, smul_neg, WithLp.smul_fst, WithLp.smul_snd])
def twistedReducedGaugeAction : GaugeAlgebra →L[ℝ] ReducedFieldSpace →L[ℝ] ReducedFieldSpace :=
  bilinearCLM (fun b e => reducedFieldMk (-InfinitesimalGaugeAlgebra.bracket b e.fst.snd) (InfinitesimalGaugeAlgebra.bracket b e.fst.fst) (imaginaryUnitAction 1 (infinitesimalRepresentation b e.snd)))
    (by intros; simp only [reducedFieldMk_add, map_add, ContinuousLinearMap.add_apply, neg_add])
    (by intros; simp only [reducedFieldMk_smul, map_smul, ContinuousLinearMap.smul_apply, smul_neg])
    (by intros; simp only [reducedFieldMk_add, map_add, ContinuousLinearMap.add_apply, neg_add, WithLp.add_fst, WithLp.add_snd])
    (by intros; simp only [reducedFieldMk_smul, map_smul, ContinuousLinearMap.smul_apply, smul_neg, WithLp.smul_fst, WithLp.smul_snd])
def quadraticReducedTerm (t : GaugeFactor 2 2 → ℝ) : ReducedFieldSpace →L[ℝ] ReducedFieldSpace →L[ℝ] ReducedFieldSpace :=
  bilinearCLM (fun e e' => (3 / 2 : ℝ) • reducedFieldMk (scaledPolarizedMomentMap t e.snd e'.snd 0) (scaledPolarizedMomentMap t e.snd e'.snd 2)
      (imaginaryUnitAction 0 (infinitesimalRepresentation e.fst.fst e'.snd) + imaginaryUnitAction 2 (infinitesimalRepresentation e.fst.snd e'.snd)))
    (by intros; simp only [map_add, ContinuousLinearMap.add_apply, scaledPolarizedMomentMap, WithLp.add_fst, WithLp.add_snd]; rw [← smul_add, reducedFieldMk_add]; congr 2; abel)
    (by intros; simp only [reducedFieldMk_smul, smul_comm _ (3 / 2 : ℝ), map_smul, ContinuousLinearMap.smul_apply, smul_add, scaledPolarizedMomentMap, WithLp.smul_fst, WithLp.smul_snd])
    (by intros; simp only [map_add, ContinuousLinearMap.add_apply, scaledPolarizedMomentMap, WithLp.add_fst, WithLp.add_snd]; rw [← smul_add, reducedFieldMk_add]; congr 2; abel)
    (by intros; simp only [reducedFieldMk_smul, smul_comm _ (3 / 2 : ℝ), map_smul, ContinuousLinearMap.smul_apply, smul_add, scaledPolarizedMomentMap, WithLp.smul_fst, WithLp.smul_snd])
def quadraticGaugeTerm (t : GaugeFactor 2 2 → ℝ) : ReducedFieldSpace →L[ℝ] ReducedFieldSpace →L[ℝ] GaugeAlgebra :=
  bilinearCLM (fun e e' => (9 / 4 : ℝ) • (scaledPolarizedMomentMap t e.snd e'.snd 1 - InfinitesimalGaugeAlgebra.bracket e.fst.snd e'.fst.fst))
    (by intros; simp only [map_add, ContinuousLinearMap.add_apply, scaledPolarizedMomentMap, WithLp.add_fst, WithLp.add_snd, smul_add, smul_sub]; abel)
    (by intros; simp only [map_smul, ContinuousLinearMap.smul_apply, scaledPolarizedMomentMap, WithLp.smul_fst, WithLp.smul_snd, smul_sub, smul_comm _ (9 / 4 : ℝ)])
    (by intros; simp only [map_add, ContinuousLinearMap.add_apply, scaledPolarizedMomentMap, WithLp.add_fst, WithLp.add_snd, smul_add, smul_sub]; abel)
    (by intros; simp only [map_smul, ContinuousLinearMap.smul_apply, scaledPolarizedMomentMap, WithLp.smul_fst, WithLp.smul_snd, smul_sub, smul_comm _ (9 / 4 : ℝ)])

lemma reducedGaugeAction_apply (a : GaugeAlgebra) (e : ReducedFieldSpace) : reducedGaugeAction a e = reducedFieldMk (-InfinitesimalGaugeAlgebra.bracket a e.fst.fst) (-InfinitesimalGaugeAlgebra.bracket a e.fst.snd) (-infinitesimalRepresentation a e.snd) := rfl
lemma twistedReducedGaugeAction_apply (b : GaugeAlgebra) (e : ReducedFieldSpace) : twistedReducedGaugeAction b e = reducedFieldMk (-InfinitesimalGaugeAlgebra.bracket b e.fst.snd) (InfinitesimalGaugeAlgebra.bracket b e.fst.fst) (imaginaryUnitAction 1 (infinitesimalRepresentation b e.snd)) := rfl
lemma quadraticReducedTerm_apply (t : GaugeFactor 2 2 → ℝ) (e e' : ReducedFieldSpace) : quadraticReducedTerm t e e' = (3 / 2 : ℝ) • reducedFieldMk (scaledPolarizedMomentMap t e.snd e'.snd 0) (scaledPolarizedMomentMap t e.snd e'.snd 2)
    (imaginaryUnitAction 0 (infinitesimalRepresentation e.fst.fst e'.snd) + imaginaryUnitAction 2 (infinitesimalRepresentation e.fst.snd e'.snd)) := rfl
lemma quadraticGaugeTerm_apply (t : GaugeFactor 2 2 → ℝ) (e e' : ReducedFieldSpace) :
    quadraticGaugeTerm t e e' = (9 / 4 : ℝ) • (scaledPolarizedMomentMap t e.snd e'.snd 1 - InfinitesimalGaugeAlgebra.bracket e.fst.snd e'.fst.fst) := rfl

lemma imaginaryUnits_one_mul_self : imaginaryUnits 1 * imaginaryUnits 1 = -1 := by
  ext <;> simp [imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
lemma star_imaginaryUnits_one : star (imaginaryUnits 1) = -imaginaryUnits 1 := by
  ext <;> simp [imaginaryUnits]

lemma inner_reducedFieldSpace_eq (e e' : ReducedFieldSpace) : ⟪e, e'⟫ = ⟪e.fst.fst, e'.fst.fst⟫ + ⟪e.fst.snd, e'.fst.snd⟫ + ⟪e.snd, e'.snd⟫ := by
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]; rfl

lemma isOrthogonalComplexStructure_imaginaryUnitAction_one [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] : IsOrthogonalComplexStructure (imaginaryUnitAction 1) := by
  have hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)
  refine ⟨fun v => ?_, fun v w => ?_⟩
  · show bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 1) (bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 1) v) = -v
    rw [← ContinuousLinearMap.mul_apply, ← hV.quaternionMul_mul, imaginaryUnits_one_mul_self, map_neg, hV.quaternionMul_one]; rfl
  · show ⟪bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 1) v, w⟫ = -⟪v, bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 1) w⟫
    rw [hV.inner_quaternionMul_left, star_imaginaryUnits_one, map_neg, ContinuousLinearMap.neg_apply, inner_neg_right]

lemma isOrthogonalComplexStructure_reducedComplexStructure [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] : IsOrthogonalComplexStructure reducedComplexStructure := by
  obtain ⟨h1, h2⟩ := isOrthogonalComplexStructure_imaginaryUnitAction_one
  refine ⟨fun e => ?_, fun e e' => ?_⟩
  · rw [reducedComplexStructure_apply, reducedComplexStructure_apply]
    apply withLp_prod_ext
    · apply withLp_prod_ext <;> simp
    · simp [h1]
  · rw [inner_reducedFieldSpace_eq, inner_reducedFieldSpace_eq]
    simp only [reducedComplexStructure_apply, reducedFieldMk_fst_fst, reducedFieldMk_fst_snd, reducedFieldMk_snd, h2, inner_neg_left, inner_neg_right]
    ring

def fieldOfComponents : GaugeAlgebra × GaugeAlgebra × ReducedFieldSpace →L[ℝ] FieldSpace :=
  orthogonalSumProd (piLpCLM ![(2 / 3 : ℝ) • ContinuousLinearMap.fst ℝ GaugeAlgebra (GaugeAlgebra × ReducedFieldSpace),
    orthogonalSumFst GaugeAlgebra GaugeAlgebra ∘L orthogonalSumFst (OrthogonalSum GaugeAlgebra GaugeAlgebra) MatterSpace ∘L ContinuousLinearMap.snd ℝ GaugeAlgebra ReducedFieldSpace ∘L ContinuousLinearMap.snd ℝ GaugeAlgebra (GaugeAlgebra × ReducedFieldSpace),
    (2 / 3 : ℝ) • (ContinuousLinearMap.fst ℝ GaugeAlgebra ReducedFieldSpace ∘L ContinuousLinearMap.snd ℝ GaugeAlgebra (GaugeAlgebra × ReducedFieldSpace)),
    orthogonalSumSnd GaugeAlgebra GaugeAlgebra ∘L orthogonalSumFst (OrthogonalSum GaugeAlgebra GaugeAlgebra) MatterSpace ∘L ContinuousLinearMap.snd ℝ GaugeAlgebra ReducedFieldSpace ∘L ContinuousLinearMap.snd ℝ GaugeAlgebra (GaugeAlgebra × ReducedFieldSpace)])
  (orthogonalSumSnd (OrthogonalSum GaugeAlgebra GaugeAlgebra) MatterSpace ∘L ContinuousLinearMap.snd ℝ GaugeAlgebra ReducedFieldSpace ∘L ContinuousLinearMap.snd ℝ GaugeAlgebra (GaugeAlgebra × ReducedFieldSpace))

lemma fieldOfComponents_reducedFieldProj (v : FieldSpace) : fieldOfComponents ((3 / 2 : ℝ) • v.fst 0, (3 / 2 : ℝ) • v.fst 2, reducedFieldProj v) = v := by
  apply withLp_prod_ext
  · refine PiLp.ext fun i => ?_
    fin_cases i
    · show (2 / 3 : ℝ) • (3 / 2 : ℝ) • v.fst 0 = v.fst 0
      rw [smul_smul]; norm_num
    · rfl
    · show (2 / 3 : ℝ) • (3 / 2 : ℝ) • v.fst 2 = v.fst 2
      rw [smul_smul]; norm_num
    · rfl
  · rfl

end ReducedFieldEquations
end MonopoleEquations
