import MonopoleEquations.WeightedAnalysis.HomogeneousPerturbationParts
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace PolynomialPerturbation
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath
private theorem continuousSMul_real : ContinuousSMul ℝ FieldSpace := IsBoundedSMul.continuousSMul
attribute [local instance] continuousSMul_equationSpace continuousSMul_matterSpace continuousSMul_real

theorem mkField_fst (a : Fin 4 → GaugeAlgebra) (φ : MatterSpace) (i : Fin 4) : (mkField a φ).fst i = a i := rfl

theorem extendsSmoothly_finset_sum [Fact SmoothLiftCalculus] {SX S : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup S] [Module ℝ S]
    (σ : InnerProductScale SX) (σ' : InnerProductScale S) (F : Fin 6 → SX → S) (hF : ∀ d, σ.ExtendsSmoothly σ' fun _ => F d) (s : Finset (Fin 6)) :
    σ.ExtendsSmoothly σ' fun _ u => ∑ d ∈ s, F d u := by
  classical
  have hL := (Fact.out : SmoothLiftCalculus) SX σ S σ' S σ' S σ'
  induction s using Finset.induction_on with
  | empty =>
    have := hL.2.2.1 (fun _ => 0) (fun k => by simp only [map_zero]; exact contDiff_const)
    simpa using this
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact hL.2.2.2.1 _ _ (hF a) ih

section
variable [Fact FrameChangeActionProperties] [Fact FieldComponentProperties] [Fact WeightProperties] [Fact ScaleFunctionsProperties]

def constantFieldProfile (D : CouplingPath) (z : ℂ) : FieldSpace := (D.spinorWeight 0 z)⁻¹ • mkField 0 basePointSpinor

theorem fieldNegationSymmetry_mkField_zero (φ : MatterSpace) : fieldNegationSymmetry (mkField 0 φ) = mkField 0 (bifundamentalDoubletFirstRep.positiveAction negationLift φ) := by
  rw [(Fact.out : FieldComponentProperties).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (mkField 0 φ)]
  congr 1
  funext i
  fin_cases i <;> simp [mkField_fst]

theorem constantFieldProfile_eq_fieldNegationSymmetry_neg (D : CouplingPath) (hD : D.IsAdmissible) (z : ℂ) : constantFieldProfile D z = fieldNegationSymmetry (constantFieldProfile D (-z)) := by
  rw [constantFieldProfile, constantFieldProfile, spinorWeight_neg D hD, map_smul, fieldNegationSymmetry_mkField_zero, positiveAction_negationLift_basePointSpinor]

theorem contDiffOn_constantFieldProfile (D : CouplingPath) (hD : D.IsAdmissible) : ContDiffOn ℝ ∞ (constantFieldProfile D) originComplement :=
  (contDiffOn_of_isWeightFamily ((Fact.out : WeightProperties).2.2.2.2.2.2 D hD).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0).smul contDiffOn_const

def cutoffConstantFieldProfile [Fact CutoffProperties] (D : CouplingPath) (hD : D.IsAdmissible) (n : ℕ) : rapidEquivariantSubmodule fieldNegationSymmetry :=
  ⟨fun z => exhaustionCutoff n z • constantFieldProfile D z,
    ((Fact.out : CutoffProperties).2.2 FieldSpace fieldNegationSymmetry (constantFieldProfile D) (contDiffOn_constantFieldProfile D hD) (fun z _ => constantFieldProfile_eq_fieldNegationSymmetry_neg D hD z)).1 n⟩

theorem perturbation_eq_zero_and_neg_of_lt_slowWeight {R₁ R₂ : ℝ} {e : ℂ → BoundedPolynomialMap} (he : AdmissiblePerturbation R₁ R₂ (-Real.pi) e) (hR : 1 ≤ R₁) {z : ℂ}
    (hr : 1 + R₂ < slowWeight z) : e z = 0 ∧ e (-z) = 0 := by
  have hm : ¬ (R₁ < ‖z‖ ∧ ‖z‖ < R₂) := fun hm => absurd hr (not_lt.2 (one_le_norm_and_slowWeight_lt_of_mem_annulus hR hm).2.le)
  refine ⟨perturbation_eq_zero_of_not_mem_annulus he hR z hm, perturbation_eq_zero_of_not_mem_annulus he hR (-z) ?_⟩
  rw [norm_neg]; exact hm

theorem exists_nonlinearOperator_extendsSmoothly [Fact CutoffProperties] [Fact MultilinearMapLifts] [Fact SmoothLiftCalculus] (D : CouplingPath) (hD : D.IsAdmissible) (𝒮 : D.GaugeSliceSystem) (h𝒮 : D.IsConcreteRealization 𝒮)
    {R₁ R₂ : ℝ} {e : ℂ → BoundedPolynomialMap} (hR : 2 ≤ R₁) (he : AdmissiblePerturbation R₁ R₂ (-Real.pi) e) :
    ∃ N : ℝ → rapidEquivariantSubmodule fieldNegationSymmetry → rapidEquivariantSubmodule equationNegationSymmetry, (∀ s u, ∀ z ∈ originComplement, (N s u).1 z = D.equationNormalization s z ((e z).eval (D.configuration s u.1 z).snd)) ∧
      𝒮.configScale.ExtendsSmoothly 𝒮.equationScale N := by
  have hR1 : (1 : ℝ) ≤ R₁ := by linarith
  set n := ⌈R₂⌉₊ with hn
  have hpl : ∀ d : Fin 6, ∃ N : rapidEquivariantSubmodule fieldNegationSymmetry → rapidEquivariantSubmodule equationNegationSymmetry,
      (∀ u, ∀ z ∈ originComplement, (N u).1 z = symmetrizedHomogeneousPart D e d z fun _ => (cutoffConstantFieldProfile D hD n).1 z + u.1 z) ∧ 𝒮.configScale.ExtendsSmoothly 𝒮.equationScale fun _ => N :=
    fun d => (Fact.out : MultilinearMapLifts) FieldSpace EquationSpace fieldNegationSymmetry equationNegationSymmetry 𝒮.configScale 𝒮.equationScale h𝒮.configScale_isStandard h𝒮.equationScale_isStandard fieldNegationSymmetry_fieldNegationSymmetry norm_fieldNegationSymmetry d (symmetrizedHomogeneousPart D e d) (1 + R₂)
      (contDiffOn_symmetrizedHomogeneousPart D hD he d) (fun z _ hr => symmetrizedHomogeneousPart_eq_zero D d z (perturbation_eq_zero_and_neg_of_lt_slowWeight he hR1 hr).1 (perturbation_eq_zero_and_neg_of_lt_slowWeight he hR1 hr).2)
      (fun z _ v => symmetrizedHomogeneousPart_map_fieldNegationSymmetry D e d z v) (cutoffConstantFieldProfile D hD n)
  choose Nd hNd using hpl
  refine ⟨fun _ u => ∑ d, Nd d u, fun s u z hz => ?_, extendsSmoothly_finset_sum 𝒮.configScale 𝒮.equationScale Nd (fun d => (hNd d).2) Finset.univ⟩
  show (∑ d, Nd d u).1 z = _
  rw [Submodule.coe_sum, Finset.sum_apply, Finset.sum_congr rfl fun d _ => (hNd d).1 u z hz, sum_symmetrizedHomogeneousPart_apply_const D hD he]
  by_cases hmid : R₁ < ‖z‖ ∧ ‖z‖ < R₂
  · obtain ⟨h1, hr⟩ := one_le_norm_and_slowWeight_lt_of_mem_annulus hR1 hmid
    obtain ⟨hω, hν⟩ := normalizations_eq_zero_of_one_le_norm D hD s h1
    have hcut : exhaustionCutoff n z = 1 := (((Fact.out : CutoffProperties).1 n).2.2.2 z).2.2.2.1 hz (by
      have := Nat.le_ceil R₂
      rw [← hn] at this
      linarith)
    have hwf : D.spinorWeight 0 z ≠ 0 := (((Fact.out : WeightProperties).2.2.2.2.2.2 D hD).2.2.2.2.2.2.2.2.1.pos 0 z hz).ne'
    rw [hν]
    congr 2
    change D.spinorWeight 0 z • (exhaustionCutoff n z • ((D.spinorWeight 0 z)⁻¹ • basePointSpinor) + (u.1 z).snd) = (D.referenceConfigurationAt s z).snd + (D.fieldNormalization s z (u.1 z)).snd
    rw [hω, referenceConfigurationAt_snd, cutoff_eq_zero_of_one_le_norm h1, fieldNormalization_snd, hcut]
    simp [smul_add, smul_smul, hwf]
  · have h0 : e z = 0 := perturbation_eq_zero_of_not_mem_annulus he hR1 z hmid
    rw [h0]
    simp [zero_eval]
end
end PolynomialPerturbation
end MonopoleEquations
