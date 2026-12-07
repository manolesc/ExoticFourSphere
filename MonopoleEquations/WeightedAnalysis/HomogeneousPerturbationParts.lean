import MonopoleEquations.WeightedAnalysis.PolynomialPerturbationSymmetry
import MonopoleEquations.WeightedAnalysis.WeightedScaleEstimates
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace PolynomialPerturbation
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath
attribute [local instance] continuousSMul_equationSpace continuousSMul_matterSpace
private theorem continuousSMul_real : ContinuousSMul ℝ FieldSpace := IsBoundedSMul.continuousSMul
attribute [local instance] continuousSMul_real

theorem contDiffOn_of_isWeightFamily {m : ℝ → ℂ → ℝ} (h : IsWeightFamily m) (s : ℝ) : ContDiffOn ℝ ∞ (m s) originComplement :=
  h.contDiffOn.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hz => Set.mk_mem_prod trivial hz)
theorem lengthScale_slowWeight_of_one_le_norm [Fact ScaleFunctionsProperties] {z : ℂ} (h : 1 ≤ ‖z‖) : lengthScale z = 1 ∧ ‖z‖ ≤ slowWeight z ∧ slowWeight z ≤ 1 + ‖z‖ :=
  ((Fact.out : ScaleFunctionsProperties).2.2.1 z).2.2.2.2.2.2 h
theorem cutoff_eq_zero_of_one_le_norm [Fact ScaleFunctionsProperties] {z : ℂ} (h : 1 ≤ ‖z‖) : diskCutoff z = 0 :=
  ((Fact.out : ScaleFunctionsProperties).2.1 z).2.2.2 h
theorem spinorWeight_neg [Fact WeightProperties] (D : CouplingPath) (hD : D.IsAdmissible) (s : ℝ) (z : ℂ) : D.spinorWeight s (-z) = D.spinorWeight s z :=
  (((Fact.out : WeightProperties).2.2.2.2.2.2 D hD).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 s z).2.2.1
theorem equationNormalization_neg [Fact WeightProperties] (D : CouplingPath) (hD : D.IsAdmissible) (s : ℝ) (z : ℂ) : D.equationNormalization s (-z) = D.equationNormalization s z := by
  have h := ((Fact.out : WeightProperties).2.2.2.2.2.2 D hD).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 s z
  simp only [CouplingPath.equationNormalization, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1]
theorem normalizations_eq_zero_of_one_le_norm [Fact WeightProperties] (D : CouplingPath) (hD : D.IsAdmissible) (s : ℝ) {z : ℂ} (h : 1 ≤ ‖z‖) :
    D.fieldNormalization s z = D.fieldNormalization 0 z ∧ D.equationNormalization s z = D.equationNormalization 0 z := by
  have h' := (((Fact.out : WeightProperties).2.2.2.2.2.2 D hD).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 s z).2.2.2.2.2.2.2.2.2.2.2 h 0
  exact ⟨h'.1, h'.2.1⟩
theorem contDiffOn_equationNormalization [Fact WeightProperties] [Fact FieldComponentProperties] (D : CouplingPath) (hD : D.IsAdmissible) (s : ℝ) :
    ContDiffOn ℝ ∞ (fun z => D.equationNormalization s z) originComplement := by
  obtain ⟨L, hL⟩ := (Fact.out : FieldComponentProperties).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h1 : ContDiffOn ℝ ∞ (fun z => L (D.baseConnectionDualWeight s z, D.fiberConnectionDualWeight s z, D.spinorDualWeight s z)) originComplement :=
    L.contDiff.comp_contDiffOn ((contDiffOn_of_isWeightFamily ((Fact.out : WeightProperties).2.2.2.2.2.2 D hD).2.2.2.2.2.2.2.2.2.1 s).prodMk ((contDiffOn_of_isWeightFamily ((Fact.out : WeightProperties).2.2.2.2.2.2 D hD).2.2.2.2.2.2.2.2.2.2.1 s).prodMk (contDiffOn_of_isWeightFamily ((Fact.out : WeightProperties).2.2.2.2.2.2 D hD).2.2.2.2.2.2.2.2.2.2.2.1 s)))
  exact (h1.clm_comp (contDiffOn_const (c := equationCouplingScale D.invSqrtTwiceCoupling))).congr fun z _ => by simp [CouplingPath.equationNormalization, hL]
theorem perturbation_eq_zero_of_not_mem_annulus [Fact ScaleFunctionsProperties] {R₁ R₂ α : ℝ} {e : ℂ → BoundedPolynomialMap} (he : AdmissiblePerturbation R₁ R₂ α e) (hR : 1 ≤ R₁) (z : ℂ)
    (h : ¬ (R₁ < ‖z‖ ∧ ‖z‖ < R₂)) : e z = 0 := by
  apply he.eq_zero_of_norm_le_or_ge
  by_contra hc
  push Not at hc
  exact h ⟨hc.1, hc.2⟩
theorem one_le_norm_and_slowWeight_lt_of_mem_annulus [Fact ScaleFunctionsProperties] {R₁ R₂ : ℝ} (hR : 1 ≤ R₁) {z : ℂ} (h : R₁ < ‖z‖ ∧ ‖z‖ < R₂) :
    1 ≤ ‖z‖ ∧ slowWeight z < 1 + R₂ := by
  have h1 : 1 ≤ ‖z‖ := by linarith [h.1]
  exact ⟨h1, by linarith [(lengthScale_slowWeight_of_one_le_norm h1).2.2, h.2]⟩

def homogeneousPart (D : CouplingPath) (e : ℂ → BoundedPolynomialMap) (d : Fin 6) (z : ℂ) : ContinuousMultilinearMap ℝ (fun _ : Fin d => FieldSpace) EquationSpace :=
  (D.spinorWeight 0 z ^ (d : ℕ)) • (D.equationNormalization 0 z).compContinuousMultilinearMap ((e z d).compContinuousLinearMap fun _ => spinorComponent)
def symmetrizedHomogeneousPart (D : CouplingPath) (e : ℂ → BoundedPolynomialMap) (d : Fin 6) (z : ℂ) : ContinuousMultilinearMap ℝ (fun _ : Fin d => FieldSpace) EquationSpace :=
  (1 / 2 : ℝ) • (homogeneousPart D e d z + equationNegationSymmetry.compContinuousMultilinearMap ((homogeneousPart D e d (-z)).compContinuousLinearMap fun _ => fieldNegationSymmetry))

theorem homogeneousPart_apply_const (D : CouplingPath) (e : ℂ → BoundedPolynomialMap) (d : Fin 6) (z : ℂ) (x : FieldSpace) :
    homogeneousPart D e d z (fun _ => x) = D.equationNormalization 0 z (e z d (fun _ => D.spinorWeight 0 z • x.snd)) := by
  have h := (e z d).map_smul_univ (fun _ => D.spinorWeight 0 z) (fun _ => x.snd)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  rw [h, map_smul]
  rfl
theorem sum_homogeneousPart_apply_const (D : CouplingPath) (e : ℂ → BoundedPolynomialMap) (z : ℂ) (x : FieldSpace) :
    ∑ d, homogeneousPart D e d z (fun _ => x) = D.equationNormalization 0 z ((e z).eval (D.spinorWeight 0 z • x.snd)) := by
  simp only [homogeneousPart_apply_const, ← map_sum]
  rfl
theorem symmetrizedHomogeneousPart_apply (D : CouplingPath) (e : ℂ → BoundedPolynomialMap) (d : Fin 6) (z : ℂ) (v : Fin d → FieldSpace) :
    symmetrizedHomogeneousPart D e d z v = (1 / 2 : ℝ) • (homogeneousPart D e d z v + equationNegationSymmetry (homogeneousPart D e d (-z) fun i => fieldNegationSymmetry (v i))) := rfl

section
variable [Fact FrameChangeActionProperties] [Fact FieldComponentProperties] [Fact WeightProperties] [Fact ScaleFunctionsProperties]

theorem sum_symmetrizedHomogeneousPart_apply_const (D : CouplingPath) (hD : D.IsAdmissible) {R₁ R₂ : ℝ} {e : ℂ → BoundedPolynomialMap} (he : AdmissiblePerturbation R₁ R₂ (-Real.pi) e) (z : ℂ) (x : FieldSpace) :
    ∑ d, symmetrizedHomogeneousPart D e d z (fun _ => x) = D.equationNormalization 0 z ((e z).eval (D.spinorWeight 0 z • x.snd)) := by
  simp only [symmetrizedHomogeneousPart_apply, ← Finset.smul_sum, Finset.sum_add_distrib, ← map_sum, sum_homogeneousPart_apply_const]
  rw [equationNormalization_neg D hD, spinorWeight_neg D hD, admissiblePerturbation_apply_neg he z, fieldNegationSymmetry_snd, ← map_smul, eval_conjugate_negationLift, equationNegationSymmetry_equationNormalization, equationNegationSymmetry_equationNegationSymmetry]
  rw [← two_smul ℝ (D.equationNormalization 0 z _), smul_smul]
  norm_num

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem contDiffOn_homogeneousPart (D : CouplingPath) (hD : D.IsAdmissible) {R₁ R₂ α : ℝ} {e : ℂ → BoundedPolynomialMap} (he : AdmissiblePerturbation R₁ R₂ α e) (d : Fin 6) :
    ContDiffOn ℝ ∞ (homogeneousPart D e d) originComplement := by
  have h1 : ContDiffOn ℝ ∞ (fun z => ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin d => FieldSpace) EquationSpace EquationSpace
      (D.equationNormalization 0 z)) originComplement :=
    (ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin d => FieldSpace) EquationSpace EquationSpace).contDiff.comp_contDiffOn (contDiffOn_equationNormalization D hD 0)
  have h2 : ContDiffOn ℝ ∞ (fun z => ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin d => spinorComponent) (e z d)) originComplement :=
    ((ContinuousMultilinearMap.compContinuousLinearMapL (F := EquationSpace) (fun _ : Fin d => spinorComponent)).contDiff.comp (contDiff_pi.1 he.contDiff d)).contDiffOn
  have h3 := (((contDiffOn_of_isWeightFamily ((Fact.out : WeightProperties).2.2.2.2.2.2 D hD).2.2.2.2.2.2.2.2.1 0).pow (d : ℕ)).smul (h1.clm_apply h2))
  exact h3.congr fun z _ => by simp [homogeneousPart]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem contDiffOn_symmetrizedHomogeneousPart (D : CouplingPath) (hD : D.IsAdmissible) {R₁ R₂ α : ℝ} {e : ℂ → BoundedPolynomialMap} (he : AdmissiblePerturbation R₁ R₂ α e) (d : Fin 6) :
    ContDiffOn ℝ ∞ (symmetrizedHomogeneousPart D e d) originComplement := by
  have hb := contDiffOn_homogeneousPart D hD he d
  have hn : ContDiffOn ℝ ∞ (fun z => homogeneousPart D e d (-z)) originComplement := hb.comp contDiff_neg.contDiffOn fun z hz => neg_mem_puncturedPlane hz
  have h2 : ContDiffOn ℝ ∞ (fun z => ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin d => FieldSpace) EquationSpace EquationSpace equationNegationSymmetry
      (ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin d => fieldNegationSymmetry) (homogeneousPart D e d (-z)))) originComplement :=
    (((ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin d => FieldSpace) EquationSpace EquationSpace) equationNegationSymmetry).contDiff.comp
      (ContinuousMultilinearMap.compContinuousLinearMapL (F := EquationSpace) (fun _ : Fin d => fieldNegationSymmetry)).contDiff).comp_contDiffOn hn
  exact ((hb.add h2).const_smul (1 / 2 : ℝ)).congr fun z _ => by simp [symmetrizedHomogeneousPart]

theorem symmetrizedHomogeneousPart_eq_zero (D : CouplingPath) {e : ℂ → BoundedPolynomialMap} (d : Fin 6) (z : ℂ) (h1 : e z = 0) (h2 : e (-z) = 0) :
    symmetrizedHomogeneousPart D e d z = 0 :=
  ContinuousMultilinearMap.ext fun v => by simp [symmetrizedHomogeneousPart_apply, homogeneousPart, h1, h2]

theorem symmetrizedHomogeneousPart_map_fieldNegationSymmetry (D : CouplingPath) (e : ℂ → BoundedPolynomialMap) (d : Fin 6) (z : ℂ) (v : Fin d → FieldSpace) :
    symmetrizedHomogeneousPart D e d z (fun i => fieldNegationSymmetry (v i)) = equationNegationSymmetry (symmetrizedHomogeneousPart D e d (-z) v) := by
  simp only [symmetrizedHomogeneousPart_apply, fieldNegationSymmetry_fieldNegationSymmetry, neg_neg, map_smul, map_add, equationNegationSymmetry_equationNegationSymmetry]
  rw [add_comm]
end
end PolynomialPerturbation
end MonopoleEquations
