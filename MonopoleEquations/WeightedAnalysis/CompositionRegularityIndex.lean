import MonopoleEquations.WeightedAnalysis.InnerProductScaleProperties
import MonopoleEquations.ThickenedFiniteIndexSystems.AdjointCompositionKernel
import MonopoleEquations.ThickenedFiniteIndexSystems.IndexContinuousExtension
open scoped Topology RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace NormScaleComposition
open InnerProductScale

variable {S S' S'' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
  [AddCommGroup S''] [Module ℝ S'']

theorem continuousExtension_comp (hE : ContinuousExtensionProperties) {σ : InnerProductScale S} {σ' : InnerProductScale S'} {σ'' : InnerProductScale S''} {P : S →ₗ[ℝ] S'}
    {R : S' →ₗ[ℝ] S''} (hP : HasEllipticRegularity σ σ' 1 P) (hR : HasEllipticRegularity σ' σ'' 1 R) (k : ℕ) :
    σ.continuousExtension σ'' (k + 2) k (R ∘ₗ P) = σ'.continuousExtension σ'' (k + 1) k R ∘L σ.continuousExtension σ' (k + 1 + 1) (k + 1) P :=
  AdjointCompositionRegularity.continuousExtension_comp hE (hP.isBoundedLinear (k + 1)) (hR.isBoundedLinear k)

theorem isFiniteIndex_continuousExtension_comp_and_index_eq_add (hE : ContinuousExtensionProperties) (hI : IndexCalculus) {σ : InnerProductScale S} {σ' : InnerProductScale S'} {σ'' : InnerProductScale S''}
    {P : S →ₗ[ℝ] S'} {R : S' →ₗ[ℝ] S''} (hP : HasEllipticRegularity σ σ' 1 P) (hR : HasEllipticRegularity σ' σ'' 1 R) (k : ℕ) :
    IsFiniteIndex (σ.continuousExtension σ'' (k + 2) k (R ∘ₗ P)) ∧ index (σ.continuousExtension σ'' (k + 2) k (R ∘ₗ P)) = algebraicIndex R + algebraicIndex P := by
  rw [continuousExtension_comp hE hP hR]
  obtain ⟨f1, i1⟩ := hR.isFiniteIndex_and_index_eq k
  obtain ⟨f2, i2⟩ := hP.isFiniteIndex_and_index_eq (k + 1)
  obtain ⟨f, i⟩ := (hI (σ.CompletedLevel (k + 1 + 1)) (σ'.CompletedLevel (k + 1)) (σ.continuousExtension σ' (k + 1 + 1) (k + 1) P)).2.2.2.2.1
    (σ''.CompletedLevel k) (σ'.continuousExtension σ'' (k + 1) k R) f2 f1
  exact ⟨f, by rw [i, i1, i2]⟩

theorem exists_inclusion_eq_of_continuousExtension_comp_eq_inclusion (hE : ContinuousExtensionProperties) {σ : InnerProductScale S} {σ' : InnerProductScale S'} {σ'' : InnerProductScale S''}
    {P : S →ₗ[ℝ] S'} {R : S' →ₗ[ℝ] S''} (hP : HasEllipticRegularity σ σ' 1 P) (hR : HasEllipticRegularity σ' σ'' 1 R) (k : ℕ)
    (x : σ.CompletedLevel (k + 2)) (y : σ''.CompletedLevel (k + 1))
    (h : σ.continuousExtension σ'' (k + 2) k (R ∘ₗ P) x = σ''.inclusion (k + 1) k y) :
    ∃ z : σ.CompletedLevel (k + 1 + 2), σ.inclusion (k + 1 + 2) (k + 2) z = x := by
  rw [continuousExtension_comp hE hP hR, ContinuousLinearMap.comp_apply] at h
  obtain ⟨z1, hz1⟩ := hR.exists_inclusion_eq_of_extension_eq_inclusion k _ y h
  obtain ⟨z, hz⟩ := hP.exists_inclusion_eq_of_extension_eq_inclusion (k + 1) x z1 hz1.symm
  exact ⟨z, hz⟩

theorem isBoundedLinear_comp (hE : ContinuousExtensionProperties) {σ : InnerProductScale S} {σ' : InnerProductScale S'} {σ'' : InnerProductScale S''}
    {P : S →ₗ[ℝ] S'} {R : S' →ₗ[ℝ] S''} (hP : HasEllipticRegularity σ σ' 1 P) (hR : HasEllipticRegularity σ' σ'' 1 R) (k : ℕ) :
    σ.IsBoundedLinear σ'' (k + 2) k (R ∘ₗ P) :=
  AdjointCompositionRegularity.isBoundedLinear_comp hE (hP.isBoundedLinear (k + 1)) (hR.isBoundedLinear k)

theorem hasEllipticRegularity_comp_and_algebraicIndex_eq_add (hE : ContinuousExtensionProperties) (hI : IndexCalculus) (hC : InclusionProperties) {σ : InnerProductScale S} {σ' : InnerProductScale S'}
    {σ'' : InnerProductScale S''} {P : S →ₗ[ℝ] S'} {R : S' →ₗ[ℝ] S''} (hσ : σ.IsAdmissible) (hσ'' : σ''.IsAdmissible)
    (hP : HasEllipticRegularity σ σ' 1 P) (hR : HasEllipticRegularity σ' σ'' 1 R) :
    HasEllipticRegularity σ σ'' 2 (R ∘ₗ P) ∧ algebraicIndex (R ∘ₗ P) = algebraicIndex R + algebraicIndex P := by
  have : Fact ContinuousExtensionProperties := ⟨hE⟩
  have : Fact InclusionProperties := ⟨hC⟩
  have hind : algebraicIndex (R ∘ₗ P) = algebraicIndex R + algebraicIndex P := by
    obtain ⟨f, i⟩ := isFiniteIndex_continuousExtension_comp_and_index_eq_add hE hI hP hR 0
    rw [← i]
    exact (NormScaleExtension.index_continuousExtension_eq_algebraicIndex σ σ'' 2 (R ∘ₗ P) hσ hσ'' (isBoundedLinear_comp hE hP hR)
      (exists_inclusion_eq_of_continuousExtension_comp_eq_inclusion hE hP hR) 0 f.isClosed_range f.finiteDimensional_cokernel).symm
  refine ⟨⟨isBoundedLinear_comp hE hP hR, fun k => ?_, exists_inclusion_eq_of_continuousExtension_comp_eq_inclusion hE hP hR⟩, hind⟩
  obtain ⟨f, i⟩ := isFiniteIndex_continuousExtension_comp_and_index_eq_add hE hI hP hR k
  exact ⟨f, by rw [i, hind]⟩

end NormScaleComposition

theorem regularityIndexComp_holds [Fact ContinuousExtensionProperties] [Fact IndexCalculus] [Fact InclusionProperties] : RegularityIndexComp := by
  intro S _ _ σ S' _ _ σ' S'' _ _ σ'' P R hσ _ hσ'' hP hR
  exact NormScaleComposition.hasEllipticRegularity_comp_and_algebraicIndex_eq_add (Fact.out : ContinuousExtensionProperties) (Fact.out : IndexCalculus) (Fact.out : InclusionProperties) hσ hσ'' hP hR

instance instFactRegularityIndexComp [Fact ContinuousExtensionProperties] [Fact IndexCalculus] [Fact InclusionProperties] :
    Fact RegularityIndexComp := ⟨regularityIndexComp_holds⟩

end MonopoleEquations
