import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.AlteredFieldOrbits
import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.CriticalPointSpheres

open scoped Manifold Topology ContDiff Bundle
open Set Function Filter VectorField

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement

open ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

namespace GradientSlabData

theorem mem_orbitsMeetingLevel_of_regular (S : GradientSlabData I M) {lo hi : ℝ} (hreg : ∀ c ∈ Ioo lo hi, S.RegularInteriorLevel c) {x : M}
    (hx : S.heightFunction x ∈ Ioo lo hi) {c : ℝ} (hc : c ∈ Ioo lo hi) : x ∈ S.orbitsMeetingLevel c := by
  rcases S.mem_orbitsMeetingLevel_or_below_or_above (b := c) x with hS | hB | hA
  · exact hS
  · exfalso
    have h1 : S.forwardLimit x ≤ c := S.forwardLimit_le_of_forall_le fun t => (hB t).le
    have h2 : S.heightFunction x ≤ S.forwardLimit x := S.heightFunction_le_forwardLimit x
    obtain ⟨z, hz, hzv⟩ := S.exists_isCriticalPoint_of_forwardLimit_mem
      ⟨(hreg _ hx).level_mem_Ioo.1.trans_le h2, h1.trans_lt (hreg _ hc).level_mem_Ioo.2⟩
    exact (hreg (S.forwardLimit x) ⟨hx.1.trans_le h2, h1.trans_lt hc.2⟩).not_isCriticalPoint z hzv hz
  · exfalso
    have h1 : c ≤ S.backwardLimit x := S.le_backwardLimit_of_forall_le fun t => (hA t).le
    have h2 : S.backwardLimit x ≤ S.heightFunction x := S.backwardLimit_le_heightFunction x
    obtain ⟨z, hz, hzv⟩ := S.exists_isCriticalPoint_of_backwardLimit_mem
      ⟨(hreg _ hc).level_mem_Ioo.1.trans_le h1, h2.trans_lt (hreg _ hx).level_mem_Ioo.2⟩
    exact (hreg (S.backwardLimit x) ⟨hc.1.trans_le h1, h2.trans_lt hx.2⟩).not_isCriticalPoint z hzv hz

variable {S : GradientSlabData I M} {b : ℝ}

structure SlabIsotopyData (b : ℝ) where
  slabLower : ℝ
  cutoffMargin : ℝ
  regularLower : ℝ
  regularUpper : ℝ
  lower_add_two_mul_margin_le_regularLower : S.lower + 2 * S.margin ≤ regularLower
  regularUpper_le_upper_sub_two_mul_margin : regularUpper ≤ S.upper - 2 * S.margin
  regularLower_lt_slabLower : regularLower < slabLower
  lt_regularUpper : b < regularUpper
  cutoffMargin_pos : 0 < cutoffMargin
  slabLower_add_cutoffMargin_lt_sub_cutoffMargin : slabLower + cutoffMargin < b - cutoffMargin
  regularInteriorLevel_of_mem_Ioo : ∀ c ∈ Ioo regularLower regularUpper, S.RegularInteriorLevel c
  levelIsotopy : S.LevelSetDeformation b

namespace SlabIsotopyData

variable (A : S.SlabIsotopyData b)
include A

lemma slabLower_lt : A.slabLower < b := by linarith [A.slabLower_add_cutoffMargin_lt_sub_cutoffMargin, A.cutoffMargin_pos]

def levelCutoff (s : ℝ) : ℝ := smoothLevelCutoff A.slabLower b A.cutoffMargin s

lemma levelCutoff_eq_zero_of_le {s : ℝ} (hs : s ≤ A.slabLower + A.cutoffMargin) : A.levelCutoff s = 0 := smoothLevelCutoff_eq_zero_of_le A.slabLower_add_cutoffMargin_lt_sub_cutoffMargin hs
lemma levelCutoff_eq_one_of_ge {s : ℝ} (hs : b - A.cutoffMargin ≤ s) : A.levelCutoff s = 1 := smoothLevelCutoff_eq_one_of_ge A.slabLower_add_cutoffMargin_lt_sub_cutoffMargin hs
lemma contDiff_levelCutoff : ContDiff ℝ ∞ A.levelCutoff := contDiff_smoothLevelCutoff _ _ _

lemma slabUpper_mem_Ioo : b ∈ Ioo A.regularLower A.regularUpper := ⟨A.regularLower_lt_slabLower.trans A.slabLower_lt, A.lt_regularUpper⟩

lemma regularInteriorLevel_of_mem {c : ℝ} (hc : c ∈ Ioo A.regularLower A.regularUpper) : S.RegularInteriorLevel c := A.regularInteriorLevel_of_mem_Ioo c hc

lemma forall_regularInteriorLevel : ∀ c ∈ Ioo A.regularLower A.regularUpper, S.RegularInteriorLevel c := A.regularInteriorLevel_of_mem_Ioo

lemma regularInteriorLevel_slabUpper : S.RegularInteriorLevel b := A.regularInteriorLevel_of_mem A.slabUpper_mem_Ioo

lemma mem_orbitsMeetingLevel_of_mem {x : M} (hx : S.heightFunction x ∈ Ioo A.regularLower A.regularUpper) {c : ℝ} (hc : c ∈ Ioo A.regularLower A.regularUpper) : x ∈ S.orbitsMeetingLevel c :=
  S.mem_orbitsMeetingLevel_of_regular (fun c' hc' => A.regularInteriorLevel_of_mem_Ioo c' hc') hx hc

lemma mem_orbitsMeetingLevel_of_heightFunction_eq {z : M} (hz : S.heightFunction z = b) {c : ℝ} (hc : c ∈ Ioo A.regularLower A.regularUpper) : z ∈ S.orbitsMeetingLevel c :=
  A.mem_orbitsMeetingLevel_of_mem (hz ▸ A.slabUpper_mem_Ioo) hc

def openSlab : Set M := S.heightFunction ⁻¹' Ioo A.slabLower b

lemma isOpen_openSlab : IsOpen A.openSlab := isOpen_Ioo.preimage S.contMDiff_heightFunction.continuous

lemma mem_openSlab_iff {x : M} : x ∈ A.openSlab ↔ S.heightFunction x ∈ Ioo A.slabLower b := Iff.rfl

lemma heightFunction_mem_Ioo_of_mem_openSlab {x : M} (hx : x ∈ A.openSlab) : S.heightFunction x ∈ Ioo A.regularLower A.regularUpper :=
  ⟨A.regularLower_lt_slabLower.trans hx.1, hx.2.trans A.lt_regularUpper⟩

lemma mem_orbitsMeetingLevel_of_mem_openSlab {x : M} (hx : x ∈ A.openSlab) : x ∈ S.orbitsMeetingLevel b := A.mem_orbitsMeetingLevel_of_mem (A.heightFunction_mem_Ioo_of_mem_openSlab hx) A.slabUpper_mem_Ioo

lemma derivAlongCutoffField_pos_of_mem_openSlab {x : M} (hx : x ∈ A.openSlab) : 0 < S.derivAlongCutoffField x :=
  (A.regularInteriorLevel_of_mem (A.heightFunction_mem_Ioo_of_mem_openSlab hx)).derivAlongCutoffField_pos rfl

def slabMap (x : M) : M := S.levelProjection (S.heightFunction x) (A.levelIsotopy.map (A.levelCutoff (S.heightFunction x)) (S.levelProjection b x))

def slabInvMap (x : M) : M := S.levelProjection (S.heightFunction x) (A.levelIsotopy.invMap (A.levelCutoff (S.heightFunction x)) (S.levelProjection b x))

lemma heightFunction_slabMap {x : M} (hx : x ∈ A.openSlab) : S.heightFunction (A.slabMap x) = S.heightFunction x := by
  have hz : S.heightFunction (A.levelIsotopy.map (A.levelCutoff (S.heightFunction x)) (S.levelProjection b x)) = b := A.levelIsotopy.map_mem_level _ _ (heightFunction_levelProjection (A.mem_orbitsMeetingLevel_of_mem_openSlab hx))
  exact heightFunction_levelProjection (A.mem_orbitsMeetingLevel_of_heightFunction_eq hz (A.heightFunction_mem_Ioo_of_mem_openSlab hx))

lemma heightFunction_slabInvMap {x : M} (hx : x ∈ A.openSlab) : S.heightFunction (A.slabInvMap x) = S.heightFunction x := by
  have hz : S.heightFunction (A.levelIsotopy.invMap (A.levelCutoff (S.heightFunction x)) (S.levelProjection b x)) = b := A.levelIsotopy.invMap_mem_level _ _ (heightFunction_levelProjection (A.mem_orbitsMeetingLevel_of_mem_openSlab hx))
  exact heightFunction_levelProjection (A.mem_orbitsMeetingLevel_of_heightFunction_eq hz (A.heightFunction_mem_Ioo_of_mem_openSlab hx))

lemma slabMap_mem_openSlab {x : M} (hx : x ∈ A.openSlab) : A.slabMap x ∈ A.openSlab := by
  rw [mem_openSlab_iff, A.heightFunction_slabMap hx]; exact hx

lemma slabInvMap_mem_openSlab {x : M} (hx : x ∈ A.openSlab) : A.slabInvMap x ∈ A.openSlab := by
  rw [mem_openSlab_iff, A.heightFunction_slabInvMap hx]; exact hx

lemma levelProjection_slabMap {x : M} (hx : x ∈ A.openSlab) : S.levelProjection b (A.slabMap x) = A.levelIsotopy.map (A.levelCutoff (S.heightFunction x)) (S.levelProjection b x) := by
  have hz : S.heightFunction (A.levelIsotopy.map (A.levelCutoff (S.heightFunction x)) (S.levelProjection b x)) = b := A.levelIsotopy.map_mem_level _ _ (heightFunction_levelProjection (A.mem_orbitsMeetingLevel_of_mem_openSlab hx))
  rw [slabMap, A.regularInteriorLevel_slabUpper.levelProjection_levelProjection ⟨0, by rw [S.cutoffFlow_zero]; exact hz⟩]
  exact A.regularInteriorLevel_slabUpper.levelProjection_eq_self hz

lemma levelProjection_slabInvMap {x : M} (hx : x ∈ A.openSlab) : S.levelProjection b (A.slabInvMap x) = A.levelIsotopy.invMap (A.levelCutoff (S.heightFunction x)) (S.levelProjection b x) := by
  have hz : S.heightFunction (A.levelIsotopy.invMap (A.levelCutoff (S.heightFunction x)) (S.levelProjection b x)) = b := A.levelIsotopy.invMap_mem_level _ _ (heightFunction_levelProjection (A.mem_orbitsMeetingLevel_of_mem_openSlab hx))
  rw [slabInvMap, A.regularInteriorLevel_slabUpper.levelProjection_levelProjection ⟨0, by rw [S.cutoffFlow_zero]; exact hz⟩]
  exact A.regularInteriorLevel_slabUpper.levelProjection_eq_self hz

lemma slabMap_slabInvMap {x : M} (hx : x ∈ A.openSlab) : A.slabMap (A.slabInvMap x) = x := by
  have hxS := A.mem_orbitsMeetingLevel_of_mem_openSlab hx
  rw [slabMap, A.heightFunction_slabInvMap hx, A.levelProjection_slabInvMap hx, A.levelIsotopy.right_inv _ _ (heightFunction_levelProjection hxS)]
  exact (A.regularInteriorLevel_of_mem (A.heightFunction_mem_Ioo_of_mem_openSlab hx)).levelProjection_levelProjection_eq_self rfl b

lemma slabInvMap_slabMap {x : M} (hx : x ∈ A.openSlab) : A.slabInvMap (A.slabMap x) = x := by
  have hxS := A.mem_orbitsMeetingLevel_of_mem_openSlab hx
  rw [slabInvMap, A.heightFunction_slabMap hx, A.levelProjection_slabMap hx, A.levelIsotopy.left_inv _ _ (heightFunction_levelProjection hxS)]
  exact (A.regularInteriorLevel_of_mem (A.heightFunction_mem_Ioo_of_mem_openSlab hx)).levelProjection_levelProjection_eq_self rfl b

lemma contMDiffAt_levelProjection_twist {K : ℝ → M → M} (hK : ∀ t z, S.heightFunction z = b → S.heightFunction (K t z) = b)
    (hKs : ∀ t, ∀ x ∈ S.orbitsMeetingLevel b, ContMDiffAt (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => K p.1 (S.levelProjection b p.2)) (t, x))
    {x : M} (hx : x ∈ A.openSlab) :
    ContMDiffAt I I ∞ (fun y => S.levelProjection (S.heightFunction y) (K (A.levelCutoff (S.heightFunction y)) (S.levelProjection b y))) x := by
  have hxS := A.mem_orbitsMeetingLevel_of_mem_openSlab hx
  have h1 : ContMDiffAt I (𝓘(ℝ, ℝ).prod I) ∞ (fun y => (A.levelCutoff (S.heightFunction y), y)) x :=
    ((A.contDiff_levelCutoff.comp_contMDiff S.contMDiff_heightFunction) x).prodMk contMDiffAt_id
  have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => K p.1 (S.levelProjection b p.2)) (A.levelCutoff (S.heightFunction x), x) :=
    hKs _ _ hxS
  have h3 : ContMDiffAt I I ∞ (fun y => K (A.levelCutoff (S.heightFunction y)) (S.levelProjection b y)) x :=
    h2.comp (f := fun y => (A.levelCutoff (S.heightFunction y), y)) x h1
  have h4 : ContMDiffAt I (I.prod 𝓘(ℝ, ℝ)) ∞ (fun y => (K (A.levelCutoff (S.heightFunction y)) (S.levelProjection b y), S.heightFunction y)) x :=
    h3.prodMk (S.contMDiff_heightFunction x)
  have hw : K (A.levelCutoff (S.heightFunction x)) (S.levelProjection b x) ∈ S.orbitsMeetingLevel (S.heightFunction x) :=
    A.mem_orbitsMeetingLevel_of_heightFunction_eq (hK _ _ (heightFunction_levelProjection hxS)) (A.heightFunction_mem_Ioo_of_mem_openSlab hx)
  have h5 := contMDiffAt_flow_crossingTime A.forall_regularInteriorLevel (A.heightFunction_mem_Ioo_of_mem_openSlab hx) hw
  exact h5.comp x h4

theorem contMDiffAt_slabMap {x : M} (hx : x ∈ A.openSlab) : ContMDiffAt I I ∞ A.slabMap x :=
  A.contMDiffAt_levelProjection_twist A.levelIsotopy.map_mem_level A.levelIsotopy.contMDiffAt_map_levelProjection hx

theorem contMDiffAt_slabInvMap {x : M} (hx : x ∈ A.openSlab) : ContMDiffAt I I ∞ A.slabInvMap x :=
  A.contMDiffAt_levelProjection_twist A.levelIsotopy.invMap_mem_level A.levelIsotopy.contMDiffAt_invMap_levelProjection hx

lemma slabMap_comp_slabInvMap_eventuallyEq {x : M} (hx : x ∈ A.openSlab) : A.slabMap ∘ A.slabInvMap =ᶠ[𝓝 x] id := by
  filter_upwards [A.isOpen_openSlab.mem_nhds hx] with y hy using A.slabMap_slabInvMap hy

lemma slabInvMap_comp_slabMap_eventuallyEq {x : M} (hx : x ∈ A.openSlab) : A.slabInvMap ∘ A.slabMap =ᶠ[𝓝 x] id := by
  filter_upwards [A.isOpen_openSlab.mem_nhds hx] with y hy using A.slabInvMap_slabMap hy

lemma mfderiv_slabMap_comp_mfderiv_slabInvMap {x : M} (hx : x ∈ A.openSlab) :
    (mfderiv I I A.slabMap (A.slabInvMap x)).comp (mfderiv I I A.slabInvMap x) = ContinuousLinearMap.id ℝ _ := by
  have h1 : MDifferentiableAt I I A.slabInvMap x := (A.contMDiffAt_slabInvMap hx).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt I I A.slabMap (A.slabInvMap x) :=
    (A.contMDiffAt_slabMap (A.slabInvMap_mem_openSlab hx)).mdifferentiableAt (by simp)
  rw [← mfderiv_comp x h2 h1, (A.slabMap_comp_slabInvMap_eventuallyEq hx).mfderiv_eq, mfderiv_id]

lemma mfderiv_slabInvMap_comp_mfderiv_slabMap {x : M} (hx : x ∈ A.openSlab) :
    (mfderiv I I A.slabInvMap (A.slabMap x)).comp (mfderiv I I A.slabMap x) = ContinuousLinearMap.id ℝ _ := by
  have h1 : MDifferentiableAt I I A.slabMap x := (A.contMDiffAt_slabMap hx).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt I I A.slabInvMap (A.slabMap x) :=
    (A.contMDiffAt_slabInvMap (A.slabMap_mem_openSlab hx)).mdifferentiableAt (by simp)
  rw [← mfderiv_comp x h2 h1, (A.slabInvMap_comp_slabMap_eventuallyEq hx).mfderiv_eq, mfderiv_id]

theorem isInvertible_mfderiv_slabInvMap {x : M} (hx : x ∈ A.openSlab) : (mfderiv I I A.slabInvMap x).IsInvertible := by
  refine ContinuousLinearMap.IsInvertible.of_inverse (g := mfderiv I I A.slabMap (A.slabInvMap x)) ?_ ?_
  · have := A.mfderiv_slabInvMap_comp_mfderiv_slabMap (A.slabInvMap_mem_openSlab hx)
    rw [A.slabMap_slabInvMap hx] at this
    exact this
  · exact A.mfderiv_slabMap_comp_mfderiv_slabInvMap hx

lemma inverse_mfderiv_slabInvMap {x : M} (hx : x ∈ A.openSlab) :
    (mfderiv I I A.slabInvMap x).inverse = mfderiv I I A.slabMap (A.slabInvMap x) := by
  have h1 := A.mfderiv_slabMap_comp_mfderiv_slabInvMap hx
  have h2 := A.mfderiv_slabInvMap_comp_mfderiv_slabMap (A.slabInvMap_mem_openSlab hx)
  rw [A.slabMap_slabInvMap hx] at h2
  exact ContinuousLinearMap.inverse_eq h2 h1

def pushforwardUnitSpeedField : (x : M) → TangentSpace I x := mpullback I I A.slabInvMap S.unitSpeedField

lemma pushforwardUnitSpeedField_apply {x : M} (hx : x ∈ A.openSlab) :
    A.pushforwardUnitSpeedField x = mfderiv I I A.slabMap (A.slabInvMap x) (S.unitSpeedField (A.slabInvMap x)) := by
  rw [pushforwardUnitSpeedField, mpullback_apply, A.inverse_mfderiv_slabInvMap hx]; rfl

theorem contMDiffAt_pushforwardUnitSpeedField {x : M} (hx : x ∈ A.openSlab) :
    ContMDiffAt I I.tangent ∞ (fun y => (⟨y, A.pushforwardUnitSpeedField y⟩ : TangentBundle I M)) x := by
  have hν : ContMDiffAt I I.tangent ∞ (fun y => (⟨y, S.unitSpeedField y⟩ : TangentBundle I M)) (A.slabInvMap x) :=
    S.contMDiffAt_unitSpeedField (A.derivAlongCutoffField_pos_of_mem_openSlab (A.slabInvMap_mem_openSlab hx)).ne'
  exact hν.mpullback_vectorField_preimage (A.contMDiffAt_slabInvMap hx) (A.isInvertible_mfderiv_slabInvMap hx) (by simp)

theorem directionalDeriv_pushforwardUnitSpeedField {x : M} (hx : x ∈ A.openSlab) : tangentDeriv I S.heightFunction x (A.pushforwardUnitSpeedField x) = 1 := by
  have hy := A.slabInvMap_mem_openSlab hx
  rw [A.pushforwardUnitSpeedField_apply hx]
  have h1 : MDifferentiableAt I I A.slabMap (A.slabInvMap x) := (A.contMDiffAt_slabMap hy).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt I 𝓘(ℝ, ℝ) S.heightFunction (A.slabMap (A.slabInvMap x)) := S.mdifferentiable_heightFunction _
  have hcomp := mfderiv_comp (A.slabInvMap x) h2 h1
  have hFH : S.heightFunction ∘ A.slabMap =ᶠ[𝓝 (A.slabInvMap x)] S.heightFunction := by
    filter_upwards [A.isOpen_openSlab.mem_nhds hy] with y hy' using A.heightFunction_slabMap hy'
  rw [hFH.mfderiv_eq, A.slabMap_slabInvMap hx] at hcomp
  have key : tangentDeriv I S.heightFunction x (mfderiv I I A.slabMap (A.slabInvMap x) (S.unitSpeedField (A.slabInvMap x))) =
      tangentDeriv I S.heightFunction (A.slabInvMap x) (S.unitSpeedField (A.slabInvMap x)) := by
    simp only [tangentDeriv]; rw [hcomp]; rfl
  rw [key]
  exact S.directionalDeriv_unitSpeedField_eq_one (A.derivAlongCutoffField_pos_of_mem_openSlab hy).ne'

def alteredVectorField (x : M) : TangentSpace I x := by
  classical
  exact if x ∈ A.openSlab then S.derivAlongCutoffField x • A.pushforwardUnitSpeedField x else S.vectorField x

lemma alteredVectorField_of_mem {x : M} (hx : x ∈ A.openSlab) : A.alteredVectorField x = S.derivAlongCutoffField x • A.pushforwardUnitSpeedField x := by
  classical
  unfold alteredVectorField; exact if_pos hx

lemma alteredVectorField_of_not_mem {x : M} (hx : x ∉ A.openSlab) : A.alteredVectorField x = S.vectorField x := by
  classical
  unfold alteredVectorField; exact if_neg hx

theorem directionalDeriv_alteredVectorField_of_mem {x : M} (hx : x ∈ A.openSlab) : tangentDeriv I S.heightFunction x (A.alteredVectorField x) = S.derivAlongCutoffField x := by
  rw [A.alteredVectorField_of_mem hx, directionalDeriv_smul, A.directionalDeriv_pushforwardUnitSpeedField hx, mul_one]

lemma heightFunction_mem_Icc_of_mem_Ioo {x : M} (hx : S.heightFunction x ∈ Ioo A.regularLower A.regularUpper) :
    S.heightFunction x ∈ Icc (S.lower + 2 * S.margin) (S.upper - 2 * S.margin) :=
  ⟨A.lower_add_two_mul_margin_le_regularLower.trans hx.1.le, hx.2.le.trans A.regularUpper_le_upper_sub_two_mul_margin⟩

lemma cutoffField_eq_vectorField {x : M} (hx : S.heightFunction x ∈ Ioo A.regularLower A.regularUpper) : S.cutoffField x = S.vectorField x := by
  rw [S.cutoffField_apply, S.cutoff_eq_one (A.heightFunction_mem_Icc_of_mem_Ioo hx), one_smul]

lemma slabInvMap_eq_self {x : M} (hx : x ∈ A.openSlab) (hxa : S.heightFunction x ≤ A.slabLower + A.cutoffMargin) : A.slabInvMap x = x := by
  rw [slabInvMap, A.levelCutoff_eq_zero_of_le hxa, A.levelIsotopy.invMap_zero_apply (heightFunction_levelProjection (A.mem_orbitsMeetingLevel_of_mem_openSlab hx))]
  exact (A.regularInteriorLevel_of_mem (A.heightFunction_mem_Ioo_of_mem_openSlab hx)).levelProjection_levelProjection_eq_self rfl b

theorem alteredVectorField_eq_of_lt {x : M} (hxa : S.heightFunction x < A.slabLower + A.cutoffMargin) : A.alteredVectorField x = S.vectorField x := by
  by_cases hx : x ∈ A.openSlab
  · have hev : A.slabInvMap =ᶠ[𝓝 x] id := by
      filter_upwards [A.isOpen_openSlab.mem_nhds hx,
        (isOpen_Iio.preimage S.contMDiff_heightFunction.continuous).mem_nhds (show x ∈ S.heightFunction ⁻¹' Iio (A.slabLower + A.cutoffMargin) from hxa)]
        with y hy hya using A.slabInvMap_eq_self hy (le_of_lt hya)
    have hν : A.pushforwardUnitSpeedField x = S.unitSpeedField x := by
      rw [pushforwardUnitSpeedField, mpullback_apply, hev.mfderiv_eq, mfderiv_id, A.slabInvMap_eq_self hx hxa.le]
      exact congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x => L (S.unitSpeedField x))
        ContinuousLinearMap.inverse_id
    rw [A.alteredVectorField_of_mem hx, hν, unitSpeedField_apply, smul_smul, mul_inv_cancel₀ (A.derivAlongCutoffField_pos_of_mem_openSlab hx).ne', one_smul,
      A.cutoffField_eq_vectorField (A.heightFunction_mem_Ioo_of_mem_openSlab hx)]
  · exact A.alteredVectorField_of_not_mem hx

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] A in
lemma mfderiv_velocity_eq {γ₁ γ₂ : ℝ → M} {g : M → M} {r : ℝ} {v : TangentSpace I (γ₁ r)}
    {w : TangentSpace I (γ₂ r)} (h₁ : HasMFDerivAt 𝓘(ℝ, ℝ) I γ₁ r ((1 : ℝ →L[ℝ] ℝ).smulRight v))
    (h₂ : HasMFDerivAt 𝓘(ℝ, ℝ) I γ₂ r ((1 : ℝ →L[ℝ] ℝ).smulRight w))
    (hg : MDifferentiableAt I I g (γ₁ r)) (hcomm : g ∘ γ₁ =ᶠ[𝓝 r] γ₂) :
    (mfderiv I I g (γ₁ r) v : E) = (w : E) := by
  have hc := hg.hasMFDerivAt.comp r h₁
  have h₂' : HasMFDerivAt 𝓘(ℝ, ℝ) I (g ∘ γ₁) r ((1 : ℝ →L[ℝ] ℝ).smulRight w) :=
    h₂.congr_of_eventuallyEq hcomm
  have key := hc.mfderiv.symm.trans h₂'.mfderiv
  have := DFunLike.congr_fun key (1 : ℝ)
  change (mfderiv I I g (γ₁ r)) (((1 : ℝ →L[ℝ] ℝ) (1 : ℝ)) • v) = ((1 : ℝ →L[ℝ] ℝ) (1 : ℝ)) • w at this
  simpa using this

lemma slabInvMap_of_ge {y : M} (hyb : b - A.cutoffMargin ≤ S.heightFunction y) :
    A.slabInvMap y = S.levelProjection (S.heightFunction y) (A.levelIsotopy.invMap 1 (S.levelProjection b y)) := by
  rw [slabInvMap, A.levelCutoff_eq_one_of_ge hyb]

lemma mfderiv_slabInvMap_unitSpeedField {x : M} (hx : x ∈ A.openSlab) (hxb : b - A.cutoffMargin < S.heightFunction x) :
    (mfderiv I I A.slabInvMap x (S.unitSpeedField x) : E) = (S.unitSpeedField (A.slabInvMap x) : E) := by
  have hxS := A.mem_orbitsMeetingLevel_of_mem_openSlab hx
  have hFx := A.heightFunction_mem_Ioo_of_mem_openSlab hx
  have hreg := A.forall_regularInteriorLevel
  have hregx : S.RegularInteriorLevel (S.heightFunction x) := A.regularInteriorLevel_of_mem hFx
  set w := A.levelIsotopy.invMap 1 (S.levelProjection b x) with hw
  have hwb : S.heightFunction w = b := A.levelIsotopy.invMap_mem_level _ _ (heightFunction_levelProjection hxS)
  have hwS : w ∈ S.orbitsMeetingLevel (S.heightFunction x) := A.mem_orbitsMeetingLevel_of_heightFunction_eq hwb hFx
  have hxS' : x ∈ S.orbitsMeetingLevel (S.heightFunction x) := ⟨0, by rw [S.cutoffFlow_zero]⟩
  have hγx : S.levelProjection (S.heightFunction x) x = x := hregx.levelProjection_eq_self rfl
  have h₁ := hasMFDerivAt_levelProjection_level hreg hFx hxS'
  have h₂ := hasMFDerivAt_levelProjection_level hreg hFx hwS
  have hcomm : (A.slabInvMap ∘ fun s => S.levelProjection s x) =ᶠ[𝓝 (S.heightFunction x)] fun s => S.levelProjection s w := by
    filter_upwards [Ioo_mem_nhds hxb hx.2, hregx.eventually_mem_orbitsMeetingLevel hxS'] with s hs hsS
    have hF : S.heightFunction (S.levelProjection s x) = s := heightFunction_levelProjection hsS
    rw [comp_apply, A.slabInvMap_of_ge (by rw [hF]; exact hs.1.le), hF, A.regularInteriorLevel_slabUpper.levelProjection_levelProjection hxS]
  have hg : MDifferentiableAt I I A.slabInvMap (S.levelProjection (S.heightFunction x) x) := by
    rw [hγx]; exact (A.contMDiffAt_slabInvMap hx).mdifferentiableAt (by simp)
  have key := mfderiv_velocity_eq h₁ h₂ hg hcomm
  have he : S.levelProjection (S.heightFunction x) w = A.slabInvMap x := by rw [A.slabInvMap_of_ge hxb.le]
  rw [hγx, he] at key
  exact key

theorem pushforwardUnitSpeedField_eq_of_gt {x : M} (hx : x ∈ A.openSlab) (hxb : b - A.cutoffMargin < S.heightFunction x) : A.pushforwardUnitSpeedField x = S.unitSpeedField x := by
  rw [pushforwardUnitSpeedField, mpullback_apply]
  have h := A.mfderiv_slabInvMap_unitSpeedField hx hxb
  have hinv := A.mfderiv_slabMap_comp_mfderiv_slabInvMap hx
  rw [A.inverse_mfderiv_slabInvMap hx]
  have : (mfderiv I I A.slabMap (A.slabInvMap x)) (mfderiv I I A.slabInvMap x (S.unitSpeedField x)) = S.unitSpeedField x := by
    have := DFunLike.congr_fun hinv (S.unitSpeedField x)
    rw [ContinuousLinearMap.coe_comp', comp_apply] at this
    exact this
  rw [← this]
  exact congrArg (mfderiv I I A.slabMap (A.slabInvMap x)) h.symm

theorem alteredVectorField_eq_of_gt {x : M} (hxb : b - A.cutoffMargin < S.heightFunction x) : A.alteredVectorField x = S.vectorField x := by
  by_cases hx : x ∈ A.openSlab
  · rw [A.alteredVectorField_of_mem hx, A.pushforwardUnitSpeedField_eq_of_gt hx hxb, unitSpeedField_apply, smul_smul,
      mul_inv_cancel₀ (A.derivAlongCutoffField_pos_of_mem_openSlab hx).ne', one_smul, A.cutoffField_eq_vectorField (A.heightFunction_mem_Ioo_of_mem_openSlab hx)]
  · exact A.alteredVectorField_of_not_mem hx

lemma lt_or_mem_openSlab_or_gt (x : M) : S.heightFunction x < A.slabLower + A.cutoffMargin ∨ x ∈ A.openSlab ∨ b - A.cutoffMargin < S.heightFunction x := by
  by_cases h1 : S.heightFunction x < A.slabLower + A.cutoffMargin
  · exact Or.inl h1
  by_cases h2 : b - A.cutoffMargin < S.heightFunction x
  · exact Or.inr (Or.inr h2)
  · push Not at h1 h2
    exact Or.inr (Or.inl ⟨by linarith [A.cutoffMargin_pos], by linarith [A.cutoffMargin_pos]⟩)

theorem contMDiff_alteredVectorField : ContMDiff I I.tangent ∞ (fun x => (⟨x, A.alteredVectorField x⟩ : TangentBundle I M)) := by
  intro x
  rcases A.lt_or_mem_openSlab_or_gt x with h | h | h
  · refine (S.contMDiff_vectorField x).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_Iio.preimage S.contMDiff_heightFunction.continuous).mem_nhds (show x ∈ S.heightFunction ⁻¹' Iio _ from h)]
      with y hy
    simp only [A.alteredVectorField_eq_of_lt hy]
  · have h1 : ContMDiffAt I I.tangent ∞ (fun y => (⟨y, S.derivAlongCutoffField y • A.pushforwardUnitSpeedField y⟩ : TangentBundle I M)) x :=
      (S.contMDiff_derivAlongCutoffField x).smul_section (A.contMDiffAt_pushforwardUnitSpeedField h)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [A.isOpen_openSlab.mem_nhds h] with y hy
    simp only [A.alteredVectorField_of_mem hy]
  · refine (S.contMDiff_vectorField x).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_Ioi.preimage S.contMDiff_heightFunction.continuous).mem_nhds (show x ∈ S.heightFunction ⁻¹' Ioi _ from h)]
      with y hy
    simp only [A.alteredVectorField_eq_of_gt hy]

lemma alteredVectorField_eventuallyEq_of_isCriticalPoint {r : M} (hr : IsCriticalPoint I S.heightFunction r) : A.alteredVectorField =ᶠ[𝓝 r] S.vectorField := by
  have hval : S.heightFunction r < A.slabLower + A.cutoffMargin ∨ b - A.cutoffMargin < S.heightFunction r := by
    have hnot : S.heightFunction r ∉ Ioo A.regularLower A.regularUpper := fun h => (A.regularInteriorLevel_of_mem_Ioo _ h).not_isCriticalPoint r rfl hr
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at hnot
    rcases hnot with h | h
    · exact Or.inl (by linarith [A.regularLower_lt_slabLower, A.cutoffMargin_pos])
    · exact Or.inr (by linarith [A.lt_regularUpper, A.cutoffMargin_pos])
  rcases hval with h | h
  · filter_upwards [(isOpen_Iio.preimage S.contMDiff_heightFunction.continuous).mem_nhds (show r ∈ S.heightFunction ⁻¹' Iio _ from h)]
      with y hy using A.alteredVectorField_eq_of_lt hy
  · filter_upwards [(isOpen_Ioi.preimage S.contMDiff_heightFunction.continuous).mem_nhds (show r ∈ S.heightFunction ⁻¹' Ioi _ from h)]
      with y hy using A.alteredVectorField_eq_of_gt hy

theorem isGradientLike_alteredVectorField : IsGradientAdaptedField I S.heightFunction A.alteredVectorField where
  directionalDeriv_pos x hx := by
    by_cases h : x ∈ A.openSlab
    · rw [A.directionalDeriv_alteredVectorField_of_mem h]; exact A.derivAlongCutoffField_pos_of_mem_openSlab h
    · rw [A.alteredVectorField_of_not_mem h]; exact S.isGradientLike.directionalDeriv_pos x hx
  exists_normalFormChart r hr := by
    obtain ⟨Ψ, hΨ⟩ := S.isGradientLike.exists_normalFormChart r hr
    obtain ⟨O, hO, hOo, hrO⟩ := mem_nhds_iff.1 (A.alteredVectorField_eventuallyEq_of_isCriticalPoint hr)
    refine ⟨Ψ.restrOpen O hOo hrO, fun x hx => ?_⟩
    rw [QuadraticFormChart.restrOpen_chart_source] at hx
    rw [QuadraticFormChart.restrOpen_chart_coe, show A.alteredVectorField x = S.vectorField x from hO hx.2]
    exact hΨ x hx.1

def alteredData : GradientSlabData I M :=
  { S with vectorField := A.alteredVectorField, contMDiff_vectorField := A.contMDiff_alteredVectorField, isGradientLike := A.isGradientLike_alteredVectorField }

@[simp] lemma alteredData_heightFunction : A.alteredData.heightFunction = S.heightFunction := rfl
@[simp] lemma alteredData_vectorField : A.alteredData.vectorField = A.alteredVectorField := rfl
@[simp] lemma alteredData_lower : A.alteredData.lower = S.lower := rfl
@[simp] lemma alteredData_upper : A.alteredData.upper = S.upper := rfl
@[simp] lemma alteredData_margin : A.alteredData.margin = S.margin := rfl

theorem alteredVectorField_eq_of_not_mem {x : M} (hx : S.heightFunction x ∉ Icc (A.slabLower + A.cutoffMargin) (b - A.cutoffMargin)) : A.alteredVectorField x = S.vectorField x := by
  rw [mem_Icc, not_and_or, not_le, not_le] at hx
  rcases hx with h | h
  · exact A.alteredVectorField_eq_of_lt h
  · exact A.alteredVectorField_eq_of_gt h

theorem alteredData_regularInteriorLevel_of_mem_Ioo : ∀ c ∈ Ioo A.regularLower A.regularUpper, A.alteredData.RegularInteriorLevel c := fun c hc =>
  ⟨(A.regularInteriorLevel_of_mem_Ioo c hc).level_mem_Ioo, (A.regularInteriorLevel_of_mem_Ioo c hc).not_isCriticalPoint⟩

lemma alteredData_regularInteriorLevel : A.alteredData.RegularInteriorLevel b := A.alteredData_regularInteriorLevel_of_mem_Ioo b A.slabUpper_mem_Ioo

end SlabIsotopyData

namespace SlabIsotopyData

variable (A : S.SlabIsotopyData b)

lemma cutoffField_alteredData_eq_of_gt {y : M} (hy : b - A.cutoffMargin < S.heightFunction y) : A.alteredData.cutoffField y = S.cutoffField y := by
  show A.alteredData.cutoff (A.alteredData.heightFunction y) • A.alteredData.vectorField y = S.cutoff (S.heightFunction y) • S.vectorField y
  simp only [alteredData_heightFunction, alteredData_vectorField, A.alteredVectorField_eq_of_gt hy]; rfl

lemma cutoffField_alteredData_eq_of_lt {y : M} (hy : S.heightFunction y < A.slabLower + A.cutoffMargin) : A.alteredData.cutoffField y = S.cutoffField y := by
  show A.alteredData.cutoff (A.alteredData.heightFunction y) • A.alteredData.vectorField y = S.cutoff (S.heightFunction y) • S.vectorField y
  simp only [alteredData_heightFunction, alteredData_vectorField, A.alteredVectorField_eq_of_lt hy]; rfl

theorem flow_alteredData_eq_of_gt {x : M} (hx : b - A.cutoffMargin < S.heightFunction x) {t : ℝ} (ht : 0 ≤ t) : A.alteredData.cutoffFlow t x = S.cutoffFlow t x := by
  obtain ⟨η, hη, hball⟩ : ∃ η > 0, ∀ s, |s| < η → b - A.cutoffMargin < S.heightFunction (S.cutoffFlow s x) := by
    have := ((S.continuous_heightFunction_flow x).continuousAt (x := 0)).eventually (Ioi_mem_nhds (show b - A.cutoffMargin < S.heightFunction (S.cutoffFlow 0 x) by rwa [S.cutoffFlow_zero]))
    obtain ⟨η, hη, h⟩ := Metric.eventually_nhds_iff.1 this
    exact ⟨η, hη, fun s hs => h (by simpa [Real.dist_eq] using hs)⟩
  refine flow_eq_of_cutoffField_eq S A.alteredData (O := S.heightFunction ⁻¹' Ioi (b - A.cutoffMargin)) (fun y hy => A.cutoffField_alteredData_eq_of_gt hy)
    (t₁ := -η) (t₂ := t + 1) ⟨by linarith, by linarith⟩ (fun s hs => ?_) ⟨by linarith, by linarith⟩
  show b - A.cutoffMargin < S.heightFunction (S.cutoffFlow s x)
  rcases le_or_gt 0 s with h | h
  · exact hx.trans_le (by simpa [S.cutoffFlow_zero] using S.monotone_heightFunction_flow x h)
  · exact hball s (by rw [abs_of_neg h]; linarith [hs.1])

theorem flow_alteredData_eq_of_lt {x : M} (hx : S.heightFunction x < A.slabLower + A.cutoffMargin) {t : ℝ} (ht : t ≤ 0) : A.alteredData.cutoffFlow t x = S.cutoffFlow t x := by
  obtain ⟨η, hη, hball⟩ : ∃ η > 0, ∀ s, |s| < η → S.heightFunction (S.cutoffFlow s x) < A.slabLower + A.cutoffMargin := by
    have := ((S.continuous_heightFunction_flow x).continuousAt (x := 0)).eventually (Iio_mem_nhds (show S.heightFunction (S.cutoffFlow 0 x) < A.slabLower + A.cutoffMargin by rwa [S.cutoffFlow_zero]))
    obtain ⟨η, hη, h⟩ := Metric.eventually_nhds_iff.1 this
    exact ⟨η, hη, fun s hs => h (by simpa [Real.dist_eq] using hs)⟩
  refine flow_eq_of_cutoffField_eq S A.alteredData (O := S.heightFunction ⁻¹' Iio (A.slabLower + A.cutoffMargin)) (fun y hy => A.cutoffField_alteredData_eq_of_lt hy)
    (t₁ := t - 1) (t₂ := η) ⟨by linarith, hη⟩ (fun s hs => ?_) ⟨by linarith, by linarith⟩
  show S.heightFunction (S.cutoffFlow s x) < A.slabLower + A.cutoffMargin
  rcases le_or_gt s 0 with h | h
  · exact (by simpa [S.cutoffFlow_zero] using S.monotone_heightFunction_flow x h : S.heightFunction (S.cutoffFlow s x) ≤ S.heightFunction x).trans_lt hx
  · exact hball s (by rw [abs_of_pos h]; exact hs.2)

lemma pushforwardUnitSpeedField_eq_smul_cutoffField {y : M} (hy : y ∈ A.openSlab) : A.pushforwardUnitSpeedField y = (S.derivAlongCutoffField y)⁻¹ • A.alteredData.cutoffField y := by
  have hsp := (A.derivAlongCutoffField_pos_of_mem_openSlab hy).ne'
  have : A.alteredData.cutoffField y = S.derivAlongCutoffField y • A.pushforwardUnitSpeedField y := by
    show A.alteredData.cutoff (A.alteredData.heightFunction y) • A.alteredData.vectorField y = S.derivAlongCutoffField y • A.pushforwardUnitSpeedField y
    simp only [alteredData_heightFunction, alteredData_vectorField, A.alteredVectorField_of_mem hy]
    show S.cutoff (S.heightFunction y) • S.derivAlongCutoffField y • A.pushforwardUnitSpeedField y = S.derivAlongCutoffField y • A.pushforwardUnitSpeedField y
    rw [S.cutoff_eq_one (A.heightFunction_mem_Icc_of_mem_Ioo (A.heightFunction_mem_Ioo_of_mem_openSlab hy)), one_smul]
  rw [this, smul_smul, inv_mul_cancel₀ hsp, one_smul]

lemma mem_orbitsMeetingLevel_alteredData_of_mem_Ioo {y : M} (hy : S.heightFunction y ∈ Ioo A.regularLower A.regularUpper) {c : ℝ} (hc : c ∈ Ioo A.regularLower A.regularUpper) :
    y ∈ A.alteredData.orbitsMeetingLevel c :=
  A.alteredData.mem_orbitsMeetingLevel_of_regular A.alteredData_regularInteriorLevel_of_mem_Ioo hy hc

lemma mem_orbitsMeetingLevel_alteredData_of_mem_openSlab {y : M} (hy : y ∈ A.openSlab) : y ∈ A.alteredData.orbitsMeetingLevel b :=
  A.mem_orbitsMeetingLevel_alteredData_of_mem_Ioo (A.heightFunction_mem_Ioo_of_mem_openSlab hy) A.slabUpper_mem_Ioo

theorem levelProjection_alteredData_slabMap_levelProjection_eq {w : M} (hw : S.heightFunction w = b) {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Ioo A.slabLower b) (hs₂ : s₂ ∈ Ioo A.slabLower b) :
    A.alteredData.levelProjection b (A.slabMap (S.levelProjection s₁ w)) = A.alteredData.levelProjection b (A.slabMap (S.levelProjection s₂ w)) := by
  refine eq_of_hasMFDerivAt_zero (I := I) (f := fun s => A.alteredData.levelProjection b (A.slabMap (S.levelProjection s w))) (a₁ := A.slabLower) (a₂ := b)
    (fun s hs => ?_) hs₁ hs₂
  have hsI : s ∈ Ioo A.regularLower A.regularUpper := ⟨A.regularLower_lt_slabLower.trans hs.1, hs.2.trans A.lt_regularUpper⟩
  have hwS : w ∈ S.orbitsMeetingLevel s := A.mem_orbitsMeetingLevel_of_heightFunction_eq hw hsI
  have hyU : S.levelProjection s w ∈ A.openSlab := by rw [mem_openSlab_iff, heightFunction_levelProjection hwS]; exact hs
  have hcU : A.slabMap (S.levelProjection s w) ∈ A.openSlab := A.slabMap_mem_openSlab hyU
  have h1 := hasMFDerivAt_levelProjection_level A.forall_regularInteriorLevel hsI hwS
  have hH : MDifferentiableAt I I A.slabMap (S.levelProjection s w) := (A.contMDiffAt_slabMap hyU).mdifferentiableAt (by simp)
  have h2 := hH.hasMFDerivAt.comp s h1
  have hP : MDifferentiableAt I I (A.alteredData.levelProjection b) (A.slabMap (S.levelProjection s w)) :=
    (A.alteredData_regularInteriorLevel.contMDiffAt_levelProjection (A.mem_orbitsMeetingLevel_alteredData_of_mem_openSlab hcU)).mdifferentiableAt (by simp)
  have h3 := hP.hasMFDerivAt.comp s h2
  have hvel : (mfderiv I I A.slabMap (S.levelProjection s w) (S.unitSpeedField (S.levelProjection s w)) : E) = (A.pushforwardUnitSpeedField (A.slabMap (S.levelProjection s w)) : E) := by
    have e := A.pushforwardUnitSpeedField_apply hcU
    have e' : (A.pushforwardUnitSpeedField (A.slabMap (S.levelProjection s w)) : E) =
        (mfderiv I I A.slabMap (A.slabInvMap (A.slabMap (S.levelProjection s w))) (S.unitSpeedField (A.slabInvMap (A.slabMap (S.levelProjection s w)))) : E) :=
      congrArg (fun v => (v : E)) e
    rw [A.slabInvMap_slabMap hyU] at e'
    exact e'.symm
  have hzero : (mfderiv I I (A.alteredData.levelProjection b) (A.slabMap (S.levelProjection s w)))
      (mfderiv I I A.slabMap (S.levelProjection s w) (S.unitSpeedField (S.levelProjection s w))) = 0 := by
    have h0 := mfderiv_levelProjection_cutoffField A.alteredData A.alteredData_regularInteriorLevel (A.mem_orbitsMeetingLevel_alteredData_of_mem_openSlab hcU)
    have : (mfderiv I I A.slabMap (S.levelProjection s w) (S.unitSpeedField (S.levelProjection s w)) : E) =
        ((S.derivAlongCutoffField (A.slabMap (S.levelProjection s w)))⁻¹ • A.alteredData.cutoffField (A.slabMap (S.levelProjection s w)) : E) := by
      rw [hvel, A.pushforwardUnitSpeedField_eq_smul_cutoffField hcU]
    rw [show mfderiv I I A.slabMap (S.levelProjection s w) (S.unitSpeedField (S.levelProjection s w)) =
        (S.derivAlongCutoffField (A.slabMap (S.levelProjection s w)))⁻¹ • A.alteredData.cutoffField (A.slabMap (S.levelProjection s w)) from this, map_smul, h0, smul_zero]
  have heq : (mfderiv I I (A.alteredData.levelProjection b) (A.slabMap (S.levelProjection s w))).comp
      ((mfderiv I I A.slabMap (S.levelProjection s w)).comp ((1 : ℝ →L[ℝ] ℝ).smulRight (S.unitSpeedField (S.levelProjection s w)))) = 0 := by
    apply ContinuousLinearMap.ext_ring
    change (mfderiv I I (A.alteredData.levelProjection b) (A.slabMap (S.levelProjection s w)))
      ((mfderiv I I A.slabMap (S.levelProjection s w)) (((1 : ℝ →L[ℝ] ℝ) (1 : ℝ)) • S.unitSpeedField (S.levelProjection s w))) = (0 : ℝ →L[ℝ] _) 1
    simp [hzero]
  exact h3.congr_mfderiv heq

theorem stableSetInLevel_alteredData (q : M) : A.alteredData.stableSetInLevel q b = S.stableSetInLevel q b := by
  ext z
  constructor
  · rintro ⟨hz, h⟩
    have hz' : S.heightFunction z = b := hz
    refine ⟨hz', ?_⟩
    refine (Filter.tendsto_congr' ?_).1 h
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using A.flow_alteredData_eq_of_gt (by rw [hz']; linarith [A.cutoffMargin_pos]) ht
  · rintro ⟨hz, h⟩
    refine ⟨hz, ?_⟩
    refine (Filter.tendsto_congr' ?_).2 h
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using A.flow_alteredData_eq_of_gt (by rw [hz]; linarith [A.cutoffMargin_pos]) ht

theorem tendsto_flow_alteredData_levelIsotopy_iff [SigmaCompactSpace M] {w : M} (hw : S.heightFunction w = b) (p : M) :
    Tendsto (fun t => A.alteredData.cutoffFlow t (A.levelIsotopy.map 1 w)) atBot (𝓝 p) ↔ Tendsto (fun t => S.cutoffFlow t w) atBot (𝓝 p) := by
  set s₀ := b - A.cutoffMargin / 2 with hs₀
  set s₁ := A.slabLower + A.cutoffMargin / 2 with hs₁
  have hε := A.cutoffMargin_pos
  have hab := A.slabLower_add_cutoffMargin_lt_sub_cutoffMargin
  have hs₀I : s₀ ∈ Ioo A.slabLower b := ⟨by rw [hs₀]; linarith, by rw [hs₀]; linarith⟩
  have hs₁I : s₁ ∈ Ioo A.slabLower b := ⟨by rw [hs₁]; linarith, by rw [hs₁]; linarith⟩
  have hs₀pq : s₀ ∈ Ioo A.regularLower A.regularUpper := ⟨A.regularLower_lt_slabLower.trans hs₀I.1, hs₀I.2.trans A.lt_regularUpper⟩
  have hs₁pq : s₁ ∈ Ioo A.regularLower A.regularUpper := ⟨A.regularLower_lt_slabLower.trans hs₁I.1, hs₁I.2.trans A.lt_regularUpper⟩
  set zbar := A.levelIsotopy.map 1 w with hz
  have hzb : S.heightFunction zbar = b := A.levelIsotopy.map_mem_level 1 w hw
  have hw₀ : w ∈ S.orbitsMeetingLevel s₀ := A.mem_orbitsMeetingLevel_of_heightFunction_eq hw hs₀pq
  have hw₁ : w ∈ S.orbitsMeetingLevel s₁ := A.mem_orbitsMeetingLevel_of_heightFunction_eq hw hs₁pq
  have hz₀ : zbar ∈ S.orbitsMeetingLevel s₀ := A.mem_orbitsMeetingLevel_of_heightFunction_eq hzb hs₀pq
  have hy₀ : A.slabMap (S.levelProjection s₀ w) = S.levelProjection s₀ zbar := by
    rw [slabMap, heightFunction_levelProjection hw₀, A.regularInteriorLevel_slabUpper.levelProjection_levelProjection ⟨0, by rw [S.cutoffFlow_zero]; exact hw⟩,
      A.regularInteriorLevel_slabUpper.levelProjection_eq_self hw, A.levelCutoff_eq_one_of_ge (by rw [hs₀]; linarith)]
  have hy₁ : A.slabMap (S.levelProjection s₁ w) = S.levelProjection s₁ w := by
    rw [slabMap, heightFunction_levelProjection hw₁, A.regularInteriorLevel_slabUpper.levelProjection_levelProjection ⟨0, by rw [S.cutoffFlow_zero]; exact hw⟩,
      A.regularInteriorLevel_slabUpper.levelProjection_eq_self hw, A.levelCutoff_eq_zero_of_le (by rw [hs₁]; linarith), A.levelIsotopy.map_zero w hw]
  have hproj := A.levelProjection_alteredData_slabMap_levelProjection_eq hw hs₀I hs₁I
  rw [hy₀, hy₁] at hproj
  set t₀ := S.crossingTime s₀ zbar with ht₀
  have ht₀le : t₀ ≤ 0 := by
    by_contra h
    push Not at h
    have := S.monotone_heightFunction_flow zbar h.le
    simp only [S.cutoffFlow_zero] at this
    rw [hzb] at this
    have h2 : S.heightFunction (S.cutoffFlow t₀ zbar) = s₀ := heightFunction_flow_crossingTime hz₀
    linarith [hs₀I.2]
  have hzy₀ : A.alteredData.cutoffFlow (-t₀) (S.levelProjection s₀ zbar) = zbar := by
    rw [A.flow_alteredData_eq_of_gt (by rw [heightFunction_levelProjection hz₀, hs₀]; linarith) (by linarith), GradientSlabData.levelProjection, S.flow_neg_flow]
  have hy₀Sat : S.levelProjection s₀ zbar ∈ A.alteredData.orbitsMeetingLevel b := A.mem_orbitsMeetingLevel_alteredData_of_mem_Ioo (by rw [heightFunction_levelProjection hz₀]; exact hs₀pq) A.slabUpper_mem_Ioo
  have hy₁Sat : S.levelProjection s₁ w ∈ A.alteredData.orbitsMeetingLevel b := A.mem_orbitsMeetingLevel_alteredData_of_mem_Ioo (by rw [heightFunction_levelProjection hw₁]; exact hs₁pq) A.slabUpper_mem_Ioo
  have hpz : A.alteredData.levelProjection b (S.levelProjection s₀ zbar) = zbar := by
    rw [← A.alteredData_regularInteriorLevel.levelProjection_flow hy₀Sat (-t₀), hzy₀]
    exact A.alteredData_regularInteriorLevel.levelProjection_eq_self hzb
  have hz₁ : A.alteredData.cutoffFlow (A.alteredData.crossingTime b (S.levelProjection s₁ w)) (S.levelProjection s₁ w) = zbar := by
    rw [← hpz, hproj]; rfl
  have e1 : Tendsto (fun t => A.alteredData.cutoffFlow t zbar) atBot (𝓝 p) ↔
      Tendsto (fun t => A.alteredData.cutoffFlow t (S.levelProjection s₁ w)) atBot (𝓝 p) := by
    rw [← hz₁]; exact A.alteredData.tendsto_flow_flow_backward_iff _ _
  have e2 : Tendsto (fun t => A.alteredData.cutoffFlow t (S.levelProjection s₁ w)) atBot (𝓝 p) ↔
      Tendsto (fun t => S.cutoffFlow t (S.levelProjection s₁ w)) atBot (𝓝 p) := by
    refine Filter.tendsto_congr' ?_
    filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
    exact A.flow_alteredData_eq_of_lt (by rw [heightFunction_levelProjection hw₁, hs₁]; linarith) ht
  have e3 : Tendsto (fun t => S.cutoffFlow t (S.levelProjection s₁ w)) atBot (𝓝 p) ↔ Tendsto (fun t => S.cutoffFlow t w) atBot (𝓝 p) :=
    S.tendsto_flow_flow_backward_iff _ _
  exact e1.trans (e2.trans e3)

theorem unstableSetInLevel_alteredData [SigmaCompactSpace M] (p : M) : A.alteredData.unstableSetInLevel p b = A.levelIsotopy.map 1 '' S.unstableSetInLevel p b := by
  ext zbar
  constructor
  · rintro ⟨hzb, h⟩
    have hzb' : S.heightFunction zbar = b := hzb
    have hwb : S.heightFunction (A.levelIsotopy.invMap 1 zbar) = b := A.levelIsotopy.invMap_mem_level 1 zbar hzb'
    refine ⟨A.levelIsotopy.invMap 1 zbar, ⟨hwb, ?_⟩, A.levelIsotopy.right_inv 1 zbar hzb'⟩
    rw [← A.tendsto_flow_alteredData_levelIsotopy_iff hwb, A.levelIsotopy.right_inv 1 zbar hzb']
    exact h
  · rintro ⟨w, ⟨hwb, hw⟩, rfl⟩
    exact ⟨A.levelIsotopy.map_mem_level 1 w hwb, (A.tendsto_flow_alteredData_levelIsotopy_iff hwb p).2 hw⟩

theorem levelProjection_alteredData_eq_map_levelProjection [SigmaCompactSpace M] {y : M} (hyS : y ∈ S.orbitsMeetingLevel b) (hy : S.heightFunction y ≤ A.slabLower + A.cutoffMargin / 2) :
    A.alteredData.levelProjection b y = A.levelIsotopy.map 1 (S.levelProjection b y) := by
  set s₀ := b - A.cutoffMargin / 2 with hs₀
  set s₁ := A.slabLower + A.cutoffMargin / 2 with hs₁
  have hε := A.cutoffMargin_pos
  have hab := A.slabLower_add_cutoffMargin_lt_sub_cutoffMargin
  have hs₀I : s₀ ∈ Ioo A.slabLower b := ⟨by rw [hs₀]; linarith, by rw [hs₀]; linarith⟩
  have hs₁I : s₁ ∈ Ioo A.slabLower b := ⟨by rw [hs₁]; linarith, by rw [hs₁]; linarith⟩
  have hs₀pq : s₀ ∈ Ioo A.regularLower A.regularUpper := ⟨A.regularLower_lt_slabLower.trans hs₀I.1, hs₀I.2.trans A.lt_regularUpper⟩
  have hs₁pq : s₁ ∈ Ioo A.regularLower A.regularUpper := ⟨A.regularLower_lt_slabLower.trans hs₁I.1, hs₁I.2.trans A.lt_regularUpper⟩
  set w := S.levelProjection b y with hw_def
  have hw : S.heightFunction w = b := heightFunction_levelProjection hyS
  set zbar := A.levelIsotopy.map 1 w with hz
  have hzb : S.heightFunction zbar = b := A.levelIsotopy.map_mem_level 1 w hw
  have hw₀ : w ∈ S.orbitsMeetingLevel s₀ := A.mem_orbitsMeetingLevel_of_heightFunction_eq hw hs₀pq
  have hw₁ : w ∈ S.orbitsMeetingLevel s₁ := A.mem_orbitsMeetingLevel_of_heightFunction_eq hw hs₁pq
  have hz₀ : zbar ∈ S.orbitsMeetingLevel s₀ := A.mem_orbitsMeetingLevel_of_heightFunction_eq hzb hs₀pq
  have hy₀ : A.slabMap (S.levelProjection s₀ w) = S.levelProjection s₀ zbar := by
    rw [slabMap, heightFunction_levelProjection hw₀, A.regularInteriorLevel_slabUpper.levelProjection_levelProjection ⟨0, by rw [S.cutoffFlow_zero]; exact hw⟩,
      A.regularInteriorLevel_slabUpper.levelProjection_eq_self hw, A.levelCutoff_eq_one_of_ge (by rw [hs₀]; linarith)]
  have hy₁ : A.slabMap (S.levelProjection s₁ w) = S.levelProjection s₁ w := by
    rw [slabMap, heightFunction_levelProjection hw₁, A.regularInteriorLevel_slabUpper.levelProjection_levelProjection ⟨0, by rw [S.cutoffFlow_zero]; exact hw⟩,
      A.regularInteriorLevel_slabUpper.levelProjection_eq_self hw, A.levelCutoff_eq_zero_of_le (by rw [hs₁]; linarith), A.levelIsotopy.map_zero w hw]
  have hproj := A.levelProjection_alteredData_slabMap_levelProjection_eq hw hs₀I hs₁I
  rw [hy₀, hy₁] at hproj
  set t₀ := S.crossingTime s₀ zbar with ht₀
  have ht₀le : t₀ ≤ 0 := by
    by_contra h
    push Not at h
    have := S.monotone_heightFunction_flow zbar h.le
    simp only [S.cutoffFlow_zero] at this
    rw [hzb] at this
    have h2 : S.heightFunction (S.cutoffFlow t₀ zbar) = s₀ := heightFunction_flow_crossingTime hz₀
    linarith [hs₀I.2]
  have hzy₀ : A.alteredData.cutoffFlow (-t₀) (S.levelProjection s₀ zbar) = zbar := by
    rw [A.flow_alteredData_eq_of_gt (by rw [heightFunction_levelProjection hz₀, hs₀]; linarith) (by linarith), GradientSlabData.levelProjection, S.flow_neg_flow]
  have hy₀Sat : S.levelProjection s₀ zbar ∈ A.alteredData.orbitsMeetingLevel b := A.mem_orbitsMeetingLevel_alteredData_of_mem_Ioo (by rw [heightFunction_levelProjection hz₀]; exact hs₀pq) A.slabUpper_mem_Ioo
  have hpz : A.alteredData.levelProjection b (S.levelProjection s₀ zbar) = zbar := by
    rw [← A.alteredData_regularInteriorLevel.levelProjection_flow hy₀Sat (-t₀), hzy₀]
    exact A.alteredData_regularInteriorLevel.levelProjection_eq_self hzb
  have hyw : y = S.cutoffFlow (-S.crossingTime b y) w := by rw [hw_def, GradientSlabData.levelProjection, S.flow_neg_flow]
  have hy₁y : S.levelProjection s₁ w = S.cutoffFlow (S.crossingTime s₁ w) w := rfl
  have hregs₁ := A.regularInteriorLevel_of_mem hs₁pq
  have hyS₁ : y ∈ S.orbitsMeetingLevel s₁ := by
    obtain ⟨t, ht⟩ := hyS
    have ht0 : 0 ≤ t := by
      by_contra h; push Not at h
      have := S.monotone_heightFunction_flow y h.le; simp only [S.cutoffFlow_zero] at this
      rw [ht] at this; linarith [hs₁I.2]
    have hcont : ContinuousOn (fun s => S.heightFunction (S.cutoffFlow s y)) (Icc 0 t) := (S.continuous_heightFunction_flow y).continuousOn
    have hmem : s₁ ∈ Icc ((fun s => S.heightFunction (S.cutoffFlow s y)) 0) ((fun s => S.heightFunction (S.cutoffFlow s y)) t) := by
      simp only [S.cutoffFlow_zero, ht]; exact ⟨hy, hs₁I.2.le⟩
    obtain ⟨s, -, hs⟩ := intermediate_value_Icc ht0 hcont hmem
    exact ⟨s, hs⟩
  have hps : S.levelProjection s₁ y = S.levelProjection s₁ w := by
    rw [hyw, hregs₁.levelProjection_flow hw₁]
  set τ₁ := S.crossingTime s₁ y with hτ₁
  have hτ₁ : 0 ≤ τ₁ := by
    by_contra h
    push Not at h
    have hmono := S.monotone_heightFunction_flow y h.le
    simp only [S.cutoffFlow_zero] at hmono
    have h2 : S.heightFunction (S.cutoffFlow τ₁ y) = s₁ := heightFunction_flow_crossingTime hyS₁
    rw [h2] at hmono
    have := lt_of_le_of_ne (hy.trans (le_refl _)) ?_
    · exact absurd hmono (not_le.2 this)
    · intro heq
      have := hregs₁.crossingTime_eq_of_heightFunction_flow_eq (x := y) (t := 0) (by rw [S.cutoffFlow_zero]; exact heq)
      rw [← hτ₁] at this
      linarith
  have hyback : y = S.cutoffFlow (-τ₁) (S.levelProjection s₁ y) := by rw [GradientSlabData.levelProjection, S.flow_neg_flow]
  have hF₁ : S.heightFunction (S.levelProjection s₁ y) < A.slabLower + A.cutoffMargin := by rw [heightFunction_levelProjection hyS₁, hs₁]; linarith
  have hy' : y = A.alteredData.cutoffFlow (-τ₁) (S.levelProjection s₁ w) := by
    rw [← hps, A.flow_alteredData_eq_of_lt hF₁ (by linarith)]; exact hyback
  have hy₁Sat : S.levelProjection s₁ w ∈ A.alteredData.orbitsMeetingLevel b := A.mem_orbitsMeetingLevel_alteredData_of_mem_Ioo (by rw [heightFunction_levelProjection hw₁]; exact hs₁pq) A.slabUpper_mem_Ioo
  calc A.alteredData.levelProjection b y = A.alteredData.levelProjection b (A.alteredData.cutoffFlow (-τ₁) (S.levelProjection s₁ w)) := by rw [← hy']
    _ = A.alteredData.levelProjection b (S.levelProjection s₁ w) := A.alteredData_regularInteriorLevel.levelProjection_flow hy₁Sat _
    _ = A.alteredData.levelProjection b (S.levelProjection s₀ zbar) := hproj.symm
    _ = zbar := hpz

theorem levelProjection_alteredData_eq_of_ge {x : M} (hbx : b ≤ S.heightFunction x) (hxS : x ∈ S.orbitsMeetingLevel b) :
    A.alteredData.levelProjection b x = S.levelProjection b x := by
  set τ := S.crossingTime b x with hτ
  have hτle : τ ≤ 0 := by
    by_contra h
    push Not at h
    have hmono := S.monotone_heightFunction_flow x h.le
    simp only [S.cutoffFlow_zero] at hmono
    rw [heightFunction_flow_crossingTime hxS] at hmono
    rcases hbx.eq_or_lt with heq | hlt
    · have := A.regularInteriorLevel_slabUpper.crossingTime_eq_of_heightFunction_flow_eq (x := x) (t := 0) (by rw [S.cutoffFlow_zero]; exact heq.symm)
      rw [← hτ] at this; linarith
    · exact absurd hmono (not_le.2 hlt)
  obtain ⟨η, hη, hball⟩ : ∃ η > 0, ∀ s, |s - τ| < η → b - A.cutoffMargin < S.heightFunction (S.cutoffFlow s x) := by
    have hc : ContinuousAt (fun s => S.heightFunction (S.cutoffFlow s x)) τ := (S.continuous_heightFunction_flow x).continuousAt
    have := hc.eventually (Ioi_mem_nhds (show b - A.cutoffMargin < S.heightFunction (S.cutoffFlow τ x) by rw [heightFunction_flow_crossingTime hxS]; linarith [A.cutoffMargin_pos]))
    obtain ⟨η, hη, h⟩ := Metric.eventually_nhds_iff.1 this
    exact ⟨η, hη, fun s hs => h (by simpa [Real.dist_eq] using hs)⟩
  have key : A.alteredData.cutoffFlow τ x = S.cutoffFlow τ x := by
    refine flow_eq_of_cutoffField_eq S A.alteredData (O := S.heightFunction ⁻¹' Ioi (b - A.cutoffMargin)) (fun y hy => A.cutoffField_alteredData_eq_of_gt hy)
      (t₁ := τ - η) (t₂ := 1) ⟨by linarith, by linarith⟩ (fun s hs => ?_) ⟨by linarith, by linarith⟩
    show b - A.cutoffMargin < S.heightFunction (S.cutoffFlow s x)
    by_cases hsτ : s < τ
    · exact hball s (by rw [abs_of_neg (by linarith)]; linarith [hs.1])
    · push Not at hsτ
      have hmono : S.heightFunction (S.cutoffFlow τ x) ≤ S.heightFunction (S.cutoffFlow s x) := S.monotone_heightFunction_flow x hsτ
      have hb' : S.heightFunction (S.cutoffFlow τ x) = b := heightFunction_flow_crossingTime hxS
      linarith [A.cutoffMargin_pos]
  have hτ' : A.alteredData.crossingTime b x = τ := A.alteredData_regularInteriorLevel.crossingTime_eq_of_heightFunction_flow_eq (by rw [key]; exact heightFunction_flow_crossingTime hxS)
  show A.alteredData.cutoffFlow (A.alteredData.crossingTime b x) x = S.cutoffFlow (S.crossingTime b x) x
  rw [hτ', key]

end SlabIsotopyData

end GradientSlabData

end ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement
