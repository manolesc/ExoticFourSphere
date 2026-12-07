import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.UnitSpeedHeightFlow
import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.RelativeHomologyEmptyAndHomeomorph

universe v u' u

open scoped Topology unitInterval
open Set Function CategoryTheory CategoryTheory.Limits

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad

open ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

variable {n : ℕ} {C : ManifoldTriad.{u} n} {f : C.total → ℝ} {a : ℝ}

namespace SublevelProductFlow

variable (L : C.SublevelProductFlow f a)

include L

lemma eq_zero_of_mem_range_incomingInclusion (ha : 0 ≤ a) {w : C.total} (hw : w ∈ range C.incomingInclusion) : f w = 0 := by
  have h := L.apply_flow_eq w hw 0 ⟨le_rfl, ha⟩
  rwa [L.flow_zero w hw] at h

lemma range_incomingInclusion_subset (ha : 0 ≤ a) : range C.incomingInclusion ⊆ f ⁻¹' Iic a := fun w hw => by
  rw [mem_preimage, mem_Iic, L.eq_zero_of_mem_range_incomingInclusion ha hw]; exact ha

lemma foot_eq_self_of_mem_range (ha : 0 ≤ a) {w : C.total} (hw : w ∈ range C.incomingInclusion) : L.foot w = w := by
  have hwa : f w ≤ a := by rw [L.eq_zero_of_mem_range_incomingInclusion ha hw]; exact ha
  have h1 := L.flow_foot w hwa
  rw [L.eq_zero_of_mem_range_incomingInclusion ha hw, L.flow_zero _ (L.foot_mem_range w hwa)] at h1
  exact h1

def deformationRetraction (hf : Continuous f) (hf0 : ∀ w, 0 ≤ f w) : C(I × ↥(f ⁻¹' Iic a), ↥(f ⁻¹' Iic a)) where
  toFun p := ⟨L.flow (L.foot p.2, (1 - (p.1 : ℝ)) * f p.2), by
    have hw : f p.2 ≤ a := p.2.2
    have hle : (1 - (p.1 : ℝ)) * f p.2 ≤ a := (mul_le_of_le_one_left (hf0 _) (sub_le_self _ p.1.2.1)).trans hw
    rw [mem_preimage, mem_Iic, L.apply_flow_eq _ (L.foot_mem_range _ hw) _ ⟨mul_nonneg (sub_nonneg.2 p.1.2.2) (hf0 _), hle⟩]
    exact hle⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    have hg : Continuous fun p : I × ↥(f ⁻¹' Iic a) => (L.foot p.2, (1 - (p.1 : ℝ)) * f p.2) := by
      refine Continuous.prodMk ?_ ?_
      · exact (L.contMDiffOn_foot.continuousOn.comp_continuous (continuous_subtype_val.comp continuous_snd)
          fun p => p.2.2)
      · exact ((continuous_const.sub (continuous_induced_dom.comp continuous_fst)).mul
          (hf.comp (continuous_subtype_val.comp continuous_snd)))
    refine L.contMDiffOn_flow.continuousOn.comp_continuous hg fun p => ⟨L.foot_mem_range _ p.2.2, ?_, ?_⟩
    · exact mul_nonneg (sub_nonneg.2 p.1.2.2) (hf0 _)
    · exact (mul_le_of_le_one_left (hf0 _) (sub_le_self _ p.1.2.1)).trans p.2.2

variable (hf : Continuous f) (hf0 : ∀ w, 0 ≤ f w)

lemma deformationRetraction_apply (t : I) (w : ↥(f ⁻¹' Iic a)) :
    (L.deformationRetraction hf hf0 (t, w) : C.total) = L.flow (L.foot w, (1 - (t : ℝ)) * f w) := rfl

lemma deformationRetraction_zero (w : ↥(f ⁻¹' Iic a)) : L.deformationRetraction hf hf0 (0, w) = w := by
  apply Subtype.ext
  rw [deformationRetraction_apply]
  simp only [Set.Icc.coe_zero, sub_zero, one_mul]
  exact L.flow_foot w w.2

lemma deformationRetraction_one_mem_range (w : ↥(f ⁻¹' Iic a)) : (L.deformationRetraction hf hf0 (1, w) : C.total) ∈ range C.incomingInclusion := by
  rw [deformationRetraction_apply]
  simp only [Set.Icc.coe_one, sub_self, zero_mul]
  rw [L.flow_zero _ (L.foot_mem_range w w.2)]
  exact L.foot_mem_range w w.2

lemma deformationRetraction_of_mem_range (ha : 0 ≤ a) (t : I) (w : ↥(f ⁻¹' Iic a)) (hw : (w : C.total) ∈ range C.incomingInclusion) :
    L.deformationRetraction hf hf0 (t, w) = w := by
  apply Subtype.ext
  rw [deformationRetraction_apply, L.eq_zero_of_mem_range_incomingInclusion ha hw, mul_zero, L.flow_zero _ (L.foot_mem_range w w.2), L.foot_eq_self_of_mem_range ha hw]

def retractToIncomingRange (hf : Continuous f) (hf0 : ∀ w, 0 ≤ f w) : C(↥(f ⁻¹' Iic a), ↥(range C.incomingInclusion)) where
  toFun w := ⟨L.deformationRetraction hf hf0 (1, w), L.deformationRetraction_one_mem_range hf hf0 w⟩
  continuous_toFun := ((continuous_subtype_val.comp (L.deformationRetraction hf hf0).continuous).comp
    (Continuous.prodMk continuous_const continuous_id)).subtype_mk _

def homotopyEquivSublevel (hf : Continuous f) (hf0 : ∀ w, 0 ≤ f w) (ha : 0 ≤ a) :
    ContinuousMap.HomotopyEquiv ↥(range C.incomingInclusion) ↥(f ⁻¹' Iic a) where
  toFun := ⟨Set.inclusion (L.range_incomingInclusion_subset ha), continuous_inclusion _⟩
  invFun := L.retractToIncomingRange hf hf0
  left_inv := by
    have heq : (L.retractToIncomingRange hf hf0).comp ⟨Set.inclusion (L.range_incomingInclusion_subset ha), continuous_inclusion _⟩ =
        ContinuousMap.id _ := by
      ext w
      change ((L.deformationRetraction hf hf0 (1, ⟨w, _⟩) : ↥(f ⁻¹' Iic a)) : C.total) = w
      rw [L.deformationRetraction_of_mem_range hf hf0 ha 1 _ w.2]
    rw [heq]
  right_inv := ⟨{
    toFun := fun p => L.deformationRetraction hf hf0 (unitInterval.symm p.1, p.2)
    continuous_toFun := (L.deformationRetraction hf hf0).continuous.comp
      ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)
    map_zero_left := fun w => by
      change L.deformationRetraction hf hf0 (unitInterval.symm 0, w) = _
      rw [unitInterval.symm_zero]; rfl
    map_one_left := fun w => by
      change L.deformationRetraction hf hf0 (unitInterval.symm 1, w) = w
      rw [unitInterval.symm_one]
      exact L.deformationRetraction_zero hf hf0 w }⟩

lemma homotopyEquivSublevel_apply (ha : 0 ≤ a) (w : ↥(range C.incomingInclusion)) : ((L.homotopyEquivSublevel hf hf0 ha) w : C.total) = w := rfl

variable (ha : 0 ≤ a) (Cat : Type u') [Category.{v} Cat] [Abelian Cat] [HasCoproducts.{u} Cat] (R : Cat)

include hf hf0

theorem isIso_singularHomologyMap_inclusion (k : ℕ) :
    IsIso (singularHomologyMap Cat R (subspaceInclusionOfSubset (X := TopCat.of C.total) (L.range_incomingInclusion_subset ha)) k) :=
  isIso_singularHomologyMap_inclusion_of_homotopyEquiv Cat R _ (L.homotopyEquivSublevel hf hf0 ha)
    (L.homotopyEquivSublevel_apply hf hf0 ha) k

def relativeSingularHomologyRangeIsoSublevel (k : ℕ) :
    relativeSingularHomology Cat R (subspaceInclusion (TopCat.of C.total) (range C.incomingInclusion)) k ≅
      relativeSingularHomology Cat R (subspaceInclusion (TopCat.of C.total) (f ⁻¹' Iic a)) k :=
  relativeSingularHomologyIsoOfSubset Cat R (TopCat.of C.total) (L.range_incomingInclusion_subset ha) (L.isIso_singularHomologyMap_inclusion hf hf0 ha Cat R) k

end SublevelProductFlow

section

variable (C) (Cat : Type u') [Category.{v} Cat] [Abelian Cat] [HasCoproducts.{u} Cat] (R : Cat)

def incomingInclusionToRange : TopCat.of C.bottom ⟶ TopCat.of ↥(range C.incomingInclusion) :=
  TopCat.ofHom ⟨fun v => ⟨C.incomingInclusion v, mem_range_self v⟩, C.continuous_incomingInclusion.subtype_mk _⟩

instance instIsIsoIncomingInclusionToRange : IsIso (incomingInclusionToRange C) := by
  let e : C.bottom ≃ₜ ↥(range C.incomingInclusion) := C.isSmoothEmbedding_incomingInclusion.isEmbedding.toHomeomorph
  change IsIso (TopCat.isoOfHomeo (X := TopCat.of C.bottom) (Y := TopCat.of ↥(range C.incomingInclusion)) e).hom
  infer_instance

def relativeSingularHomologyBottomIsoRange (k : ℕ) :
    relativeSingularHomology Cat R (TopCat.ofHom C.incomingInclusionContinuousMap) k ≅ relativeSingularHomology Cat R (subspaceInclusion (TopCat.of C.total) (range C.incomingInclusion)) k :=
  relativeSingularHomologyIsoOfIsIsoPair Cat R (TopCat.ofHom C.incomingInclusionContinuousMap) (subspaceInclusion (TopCat.of C.total) (range C.incomingInclusion)) (incomingInclusionToRange C)
    (𝟙 _) rfl C.injective_incomingInclusion (subspaceInclusion_injective _ _) k

end

def SublevelProductFlow.relativeSingularHomologyBottomIsoSublevel (L : C.SublevelProductFlow f a) (hf : Continuous f) (hf0 : ∀ w, 0 ≤ f w) (ha : 0 ≤ a)
    (Cat : Type u') [Category.{v} Cat] [Abelian Cat] [HasCoproducts.{u} Cat] (R : Cat) (k : ℕ) :
    relativeSingularHomology Cat R (TopCat.ofHom C.incomingInclusionContinuousMap) k ≅ relativeSingularHomology Cat R (subspaceInclusion (TopCat.of C.total) (f ⁻¹' Iic a)) k :=
  relativeSingularHomologyBottomIsoRange C Cat R k ≪≫ L.relativeSingularHomologyRangeIsoSublevel hf hf0 ha Cat R k

end ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad
