import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.UnitSpeedField
import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.ScaledSphereEmbeddings
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.VectorField.Pullback

open scoped Manifold Topology ContDiff Bundle
open Set Function Filter VectorField

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement

open ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow

def smoothLevelCutoff (a b ε s : ℝ) : ℝ := Real.smoothTransition ((s - (a + ε)) / (b - ε - (a + ε)))

lemma smoothLevelCutoff_eq_zero_of_le {a b ε s : ℝ} (hab : a + ε < b - ε) (hs : s ≤ a + ε) : smoothLevelCutoff a b ε s = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

lemma smoothLevelCutoff_eq_one_of_ge {a b ε s : ℝ} (hab : a + ε < b - ε) (hs : b - ε ≤ s) : smoothLevelCutoff a b ε s = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))

lemma contDiff_smoothLevelCutoff (a b ε : ℝ) : ContDiff ℝ ∞ (smoothLevelCutoff a b ε) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

namespace GradientSlabData

variable (S : GradientSlabData I M) (b : ℝ)

structure LevelSetDeformation where
  map : ℝ → M → M
  invMap : ℝ → M → M
  map_mem_level : ∀ t z, S.heightFunction z = b → S.heightFunction (map t z) = b
  invMap_mem_level : ∀ t z, S.heightFunction z = b → S.heightFunction (invMap t z) = b
  left_inv : ∀ t z, S.heightFunction z = b → invMap t (map t z) = z
  right_inv : ∀ t z, S.heightFunction z = b → map t (invMap t z) = z
  map_zero : ∀ z, S.heightFunction z = b → map 0 z = z
  contMDiffAt_map_levelProjection : ∀ t, ∀ x ∈ S.orbitsMeetingLevel b, ContMDiffAt (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => map p.1 (S.levelProjection b p.2)) (t, x)
  contMDiffAt_invMap_levelProjection : ∀ t, ∀ x ∈ S.orbitsMeetingLevel b,
    ContMDiffAt (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => invMap p.1 (S.levelProjection b p.2)) (t, x)

variable {S b}

namespace LevelSetDeformation

variable (L : S.LevelSetDeformation b)

lemma invMap_zero_apply {z : M} (hz : S.heightFunction z = b) : L.invMap 0 z = z := by
  have := L.left_inv 0 z hz
  rwa [L.map_zero z hz] at this

end LevelSetDeformation

structure GradientAlterationData (p q : M) (b : ℝ) extends S.IsolatedCriticalPair p q b where
  cutLevel : ℝ
  margin : ℝ
  lower_lt_cutLevel : S.heightFunction p < cutLevel
  margin_pos : 0 < margin
  add_margin_lt_sub_margin : cutLevel + margin < b - margin
  levelIsotopy : S.LevelSetDeformation b

namespace GradientAlterationData

variable {p q : M} (A : S.GradientAlterationData p q b)
include A

def levelCutoff (s : ℝ) : ℝ := smoothLevelCutoff A.cutLevel b A.margin s

lemma levelCutoff_eq_zero_of_le {s : ℝ} (hs : s ≤ A.cutLevel + A.margin) : A.levelCutoff s = 0 := smoothLevelCutoff_eq_zero_of_le A.add_margin_lt_sub_margin hs
lemma levelCutoff_eq_one_of_ge {s : ℝ} (hs : b - A.margin ≤ s) : A.levelCutoff s = 1 := smoothLevelCutoff_eq_one_of_ge A.add_margin_lt_sub_margin hs
lemma contDiff_levelCutoff : ContDiff ℝ ∞ A.levelCutoff := contDiff_smoothLevelCutoff _ _ _

lemma regularInteriorLevel_of_lt_of_lt {c : ℝ} (h₁ : S.heightFunction p < c) (h₂ : c < S.heightFunction q) : S.RegularInteriorLevel c :=
  (A.toIsolatedCriticalPair.of_level h₁ h₂).regularInteriorLevel_level

lemma forall_mem_Ioo_regularInteriorLevel : ∀ c ∈ Ioo (S.heightFunction p) (S.heightFunction q), S.RegularInteriorLevel c := fun _ hc => A.regularInteriorLevel_of_lt_of_lt hc.1 hc.2

lemma mem_orbitsMeetingLevel_of_heightFunction_eq {z : M} (hz : S.heightFunction z = b) {c : ℝ} (h₁ : S.heightFunction p < c) (h₂ : c < S.heightFunction q) : z ∈ S.orbitsMeetingLevel c := by
  rcases lt_trichotomy c b with h | rfl | h
  · exact (A.toIsolatedCriticalPair.of_level h₁ h₂).mem_orbitsMeetingLevel_of_level_lt_of_lt_upper (hz ▸ h) (hz ▸ A.level_lt_upper)
  · exact ⟨0, by rw [S.cutoffFlow_zero]; exact hz⟩
  · exact (A.toIsolatedCriticalPair.of_level h₁ h₂).mem_orbitsMeetingLevel_of_lower_lt_of_lt_level (hz ▸ A.lower_lt_level) (hz ▸ h)

def openSlab : Set M := S.heightFunction ⁻¹' Ioo A.cutLevel b

lemma isOpen_openSlab : IsOpen A.openSlab := isOpen_Ioo.preimage S.contMDiff_heightFunction.continuous

lemma mem_openSlab_iff {x : M} : x ∈ A.openSlab ↔ S.heightFunction x ∈ Ioo A.cutLevel b := Iff.rfl

lemma heightFunction_mem_Ioo_of_mem_openSlab {x : M} (hx : x ∈ A.openSlab) : S.heightFunction x ∈ Ioo (S.heightFunction p) (S.heightFunction q) :=
  ⟨A.lower_lt_cutLevel.trans hx.1, hx.2.trans A.level_lt_upper⟩

lemma mem_orbitsMeetingLevel_of_mem_openSlab {x : M} (hx : x ∈ A.openSlab) : x ∈ S.orbitsMeetingLevel b := A.mem_orbitsMeetingLevel_of_lower_lt_of_lt_level (A.lower_lt_cutLevel.trans hx.1) hx.2

lemma derivAlongCutoffField_pos_of_mem_openSlab {x : M} (hx : x ∈ A.openSlab) : 0 < S.derivAlongCutoffField x :=
  (A.regularInteriorLevel_of_lt_of_lt (A.heightFunction_mem_Ioo_of_mem_openSlab hx).1 (A.heightFunction_mem_Ioo_of_mem_openSlab hx).2).derivAlongCutoffField_pos rfl

def levelwiseIsotopy (x : M) : M := S.levelProjection (S.heightFunction x) (A.levelIsotopy.map (A.levelCutoff (S.heightFunction x)) (S.levelProjection b x))

def levelwiseIsotopyInv (x : M) : M := S.levelProjection (S.heightFunction x) (A.levelIsotopy.invMap (A.levelCutoff (S.heightFunction x)) (S.levelProjection b x))

lemma heightFunction_levelwiseIsotopy {x : M} (hx : x ∈ A.openSlab) : S.heightFunction (A.levelwiseIsotopy x) = S.heightFunction x := by
  have hz : S.heightFunction (A.levelIsotopy.map (A.levelCutoff (S.heightFunction x)) (S.levelProjection b x)) = b := A.levelIsotopy.map_mem_level _ _ (heightFunction_levelProjection (A.mem_orbitsMeetingLevel_of_mem_openSlab hx))
  exact heightFunction_levelProjection (A.mem_orbitsMeetingLevel_of_heightFunction_eq hz (A.heightFunction_mem_Ioo_of_mem_openSlab hx).1 (A.heightFunction_mem_Ioo_of_mem_openSlab hx).2)

lemma heightFunction_levelwiseIsotopyInv {x : M} (hx : x ∈ A.openSlab) : S.heightFunction (A.levelwiseIsotopyInv x) = S.heightFunction x := by
  have hz : S.heightFunction (A.levelIsotopy.invMap (A.levelCutoff (S.heightFunction x)) (S.levelProjection b x)) = b := A.levelIsotopy.invMap_mem_level _ _ (heightFunction_levelProjection (A.mem_orbitsMeetingLevel_of_mem_openSlab hx))
  exact heightFunction_levelProjection (A.mem_orbitsMeetingLevel_of_heightFunction_eq hz (A.heightFunction_mem_Ioo_of_mem_openSlab hx).1 (A.heightFunction_mem_Ioo_of_mem_openSlab hx).2)

lemma levelwiseIsotopy_mem_openSlab {x : M} (hx : x ∈ A.openSlab) : A.levelwiseIsotopy x ∈ A.openSlab := by
  rw [mem_openSlab_iff, A.heightFunction_levelwiseIsotopy hx]; exact hx

lemma levelwiseIsotopyInv_mem_openSlab {x : M} (hx : x ∈ A.openSlab) : A.levelwiseIsotopyInv x ∈ A.openSlab := by
  rw [mem_openSlab_iff, A.heightFunction_levelwiseIsotopyInv hx]; exact hx

lemma levelProjection_levelwiseIsotopy {x : M} (hx : x ∈ A.openSlab) : S.levelProjection b (A.levelwiseIsotopy x) = A.levelIsotopy.map (A.levelCutoff (S.heightFunction x)) (S.levelProjection b x) := by
  have hz : S.heightFunction (A.levelIsotopy.map (A.levelCutoff (S.heightFunction x)) (S.levelProjection b x)) = b := A.levelIsotopy.map_mem_level _ _ (heightFunction_levelProjection (A.mem_orbitsMeetingLevel_of_mem_openSlab hx))
  rw [levelwiseIsotopy, A.toIsolatedCriticalPair.regularInteriorLevel_level.levelProjection_levelProjection ⟨0, by rw [S.cutoffFlow_zero]; exact hz⟩]
  exact A.toIsolatedCriticalPair.regularInteriorLevel_level.levelProjection_eq_self hz

lemma levelProjection_levelwiseIsotopyInv {x : M} (hx : x ∈ A.openSlab) : S.levelProjection b (A.levelwiseIsotopyInv x) = A.levelIsotopy.invMap (A.levelCutoff (S.heightFunction x)) (S.levelProjection b x) := by
  have hz : S.heightFunction (A.levelIsotopy.invMap (A.levelCutoff (S.heightFunction x)) (S.levelProjection b x)) = b := A.levelIsotopy.invMap_mem_level _ _ (heightFunction_levelProjection (A.mem_orbitsMeetingLevel_of_mem_openSlab hx))
  rw [levelwiseIsotopyInv, A.toIsolatedCriticalPair.regularInteriorLevel_level.levelProjection_levelProjection ⟨0, by rw [S.cutoffFlow_zero]; exact hz⟩]
  exact A.toIsolatedCriticalPair.regularInteriorLevel_level.levelProjection_eq_self hz

lemma levelwiseIsotopy_levelwiseIsotopyInv {x : M} (hx : x ∈ A.openSlab) : A.levelwiseIsotopy (A.levelwiseIsotopyInv x) = x := by
  have hxS := A.mem_orbitsMeetingLevel_of_mem_openSlab hx
  rw [levelwiseIsotopy, A.heightFunction_levelwiseIsotopyInv hx, A.levelProjection_levelwiseIsotopyInv hx, A.levelIsotopy.right_inv _ _ (heightFunction_levelProjection hxS)]
  exact (A.regularInteriorLevel_of_lt_of_lt (A.heightFunction_mem_Ioo_of_mem_openSlab hx).1 (A.heightFunction_mem_Ioo_of_mem_openSlab hx).2).levelProjection_levelProjection_eq_self rfl b

lemma levelwiseIsotopyInv_levelwiseIsotopy {x : M} (hx : x ∈ A.openSlab) : A.levelwiseIsotopyInv (A.levelwiseIsotopy x) = x := by
  have hxS := A.mem_orbitsMeetingLevel_of_mem_openSlab hx
  rw [levelwiseIsotopyInv, A.heightFunction_levelwiseIsotopy hx, A.levelProjection_levelwiseIsotopy hx, A.levelIsotopy.left_inv _ _ (heightFunction_levelProjection hxS)]
  exact (A.regularInteriorLevel_of_lt_of_lt (A.heightFunction_mem_Ioo_of_mem_openSlab hx).1 (A.heightFunction_mem_Ioo_of_mem_openSlab hx).2).levelProjection_levelProjection_eq_self rfl b

lemma contMDiffAt_levelProjection_comp_levelFamily {K : ℝ → M → M} (hK : ∀ t z, S.heightFunction z = b → S.heightFunction (K t z) = b)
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
    A.mem_orbitsMeetingLevel_of_heightFunction_eq (hK _ _ (heightFunction_levelProjection hxS)) (A.heightFunction_mem_Ioo_of_mem_openSlab hx).1 (A.heightFunction_mem_Ioo_of_mem_openSlab hx).2
  have h5 := contMDiffAt_flow_crossingTime A.forall_mem_Ioo_regularInteriorLevel (A.heightFunction_mem_Ioo_of_mem_openSlab hx) hw
  exact h5.comp x h4

theorem contMDiffAt_levelwiseIsotopy {x : M} (hx : x ∈ A.openSlab) : ContMDiffAt I I ∞ A.levelwiseIsotopy x :=
  A.contMDiffAt_levelProjection_comp_levelFamily A.levelIsotopy.map_mem_level A.levelIsotopy.contMDiffAt_map_levelProjection hx

theorem contMDiffAt_levelwiseIsotopyInv {x : M} (hx : x ∈ A.openSlab) : ContMDiffAt I I ∞ A.levelwiseIsotopyInv x :=
  A.contMDiffAt_levelProjection_comp_levelFamily A.levelIsotopy.invMap_mem_level A.levelIsotopy.contMDiffAt_invMap_levelProjection hx

lemma levelwiseIsotopy_comp_levelwiseIsotopyInv_eventuallyEq {x : M} (hx : x ∈ A.openSlab) : A.levelwiseIsotopy ∘ A.levelwiseIsotopyInv =ᶠ[𝓝 x] id := by
  filter_upwards [A.isOpen_openSlab.mem_nhds hx] with y hy using A.levelwiseIsotopy_levelwiseIsotopyInv hy

lemma levelwiseIsotopyInv_comp_levelwiseIsotopy_eventuallyEq {x : M} (hx : x ∈ A.openSlab) : A.levelwiseIsotopyInv ∘ A.levelwiseIsotopy =ᶠ[𝓝 x] id := by
  filter_upwards [A.isOpen_openSlab.mem_nhds hx] with y hy using A.levelwiseIsotopyInv_levelwiseIsotopy hy

lemma mfderiv_levelwiseIsotopy_comp_mfderiv_levelwiseIsotopyInv {x : M} (hx : x ∈ A.openSlab) :
    (mfderiv I I A.levelwiseIsotopy (A.levelwiseIsotopyInv x)).comp (mfderiv I I A.levelwiseIsotopyInv x) = ContinuousLinearMap.id ℝ _ := by
  have h1 : MDifferentiableAt I I A.levelwiseIsotopyInv x := (A.contMDiffAt_levelwiseIsotopyInv hx).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt I I A.levelwiseIsotopy (A.levelwiseIsotopyInv x) :=
    (A.contMDiffAt_levelwiseIsotopy (A.levelwiseIsotopyInv_mem_openSlab hx)).mdifferentiableAt (by simp)
  rw [← mfderiv_comp x h2 h1, (A.levelwiseIsotopy_comp_levelwiseIsotopyInv_eventuallyEq hx).mfderiv_eq, mfderiv_id]

lemma mfderiv_levelwiseIsotopyInv_comp_mfderiv_levelwiseIsotopy {x : M} (hx : x ∈ A.openSlab) :
    (mfderiv I I A.levelwiseIsotopyInv (A.levelwiseIsotopy x)).comp (mfderiv I I A.levelwiseIsotopy x) = ContinuousLinearMap.id ℝ _ := by
  have h1 : MDifferentiableAt I I A.levelwiseIsotopy x := (A.contMDiffAt_levelwiseIsotopy hx).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt I I A.levelwiseIsotopyInv (A.levelwiseIsotopy x) :=
    (A.contMDiffAt_levelwiseIsotopyInv (A.levelwiseIsotopy_mem_openSlab hx)).mdifferentiableAt (by simp)
  rw [← mfderiv_comp x h2 h1, (A.levelwiseIsotopyInv_comp_levelwiseIsotopy_eventuallyEq hx).mfderiv_eq, mfderiv_id]

theorem isInvertible_mfderiv_levelwiseIsotopyInv {x : M} (hx : x ∈ A.openSlab) : (mfderiv I I A.levelwiseIsotopyInv x).IsInvertible := by
  refine ContinuousLinearMap.IsInvertible.of_inverse (g := mfderiv I I A.levelwiseIsotopy (A.levelwiseIsotopyInv x)) ?_ ?_
  · have := A.mfderiv_levelwiseIsotopyInv_comp_mfderiv_levelwiseIsotopy (A.levelwiseIsotopyInv_mem_openSlab hx)
    rw [A.levelwiseIsotopy_levelwiseIsotopyInv hx] at this
    exact this
  · exact A.mfderiv_levelwiseIsotopy_comp_mfderiv_levelwiseIsotopyInv hx

lemma inverse_mfderiv_levelwiseIsotopyInv {x : M} (hx : x ∈ A.openSlab) :
    (mfderiv I I A.levelwiseIsotopyInv x).inverse = mfderiv I I A.levelwiseIsotopy (A.levelwiseIsotopyInv x) := by
  have h1 := A.mfderiv_levelwiseIsotopy_comp_mfderiv_levelwiseIsotopyInv hx
  have h2 := A.mfderiv_levelwiseIsotopyInv_comp_mfderiv_levelwiseIsotopy (A.levelwiseIsotopyInv_mem_openSlab hx)
  rw [A.levelwiseIsotopy_levelwiseIsotopyInv hx] at h2
  exact ContinuousLinearMap.inverse_eq h2 h1

def pushforwardUnitSpeedField : (x : M) → TangentSpace I x := mpullback I I A.levelwiseIsotopyInv S.unitSpeedField

lemma pushforwardUnitSpeedField_apply {x : M} (hx : x ∈ A.openSlab) :
    A.pushforwardUnitSpeedField x = mfderiv I I A.levelwiseIsotopy (A.levelwiseIsotopyInv x) (S.unitSpeedField (A.levelwiseIsotopyInv x)) := by
  rw [pushforwardUnitSpeedField, mpullback_apply, A.inverse_mfderiv_levelwiseIsotopyInv hx]; rfl

theorem contMDiffAt_pushforwardUnitSpeedField {x : M} (hx : x ∈ A.openSlab) :
    ContMDiffAt I I.tangent ∞ (fun y => (⟨y, A.pushforwardUnitSpeedField y⟩ : TangentBundle I M)) x := by
  have hν : ContMDiffAt I I.tangent ∞ (fun y => (⟨y, S.unitSpeedField y⟩ : TangentBundle I M)) (A.levelwiseIsotopyInv x) :=
    S.contMDiffAt_unitSpeedField (A.derivAlongCutoffField_pos_of_mem_openSlab (A.levelwiseIsotopyInv_mem_openSlab hx)).ne'
  exact hν.mpullback_vectorField_preimage (A.contMDiffAt_levelwiseIsotopyInv hx) (A.isInvertible_mfderiv_levelwiseIsotopyInv hx) (by simp)

theorem directionalDeriv_pushforwardUnitSpeedField {x : M} (hx : x ∈ A.openSlab) : tangentDeriv I S.heightFunction x (A.pushforwardUnitSpeedField x) = 1 := by
  have hy := A.levelwiseIsotopyInv_mem_openSlab hx
  rw [A.pushforwardUnitSpeedField_apply hx]
  have h1 : MDifferentiableAt I I A.levelwiseIsotopy (A.levelwiseIsotopyInv x) := (A.contMDiffAt_levelwiseIsotopy hy).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt I 𝓘(ℝ, ℝ) S.heightFunction (A.levelwiseIsotopy (A.levelwiseIsotopyInv x)) := S.mdifferentiable_heightFunction _
  have hcomp := mfderiv_comp (A.levelwiseIsotopyInv x) h2 h1
  have hFH : S.heightFunction ∘ A.levelwiseIsotopy =ᶠ[𝓝 (A.levelwiseIsotopyInv x)] S.heightFunction := by
    filter_upwards [A.isOpen_openSlab.mem_nhds hy] with y hy' using A.heightFunction_levelwiseIsotopy hy'
  rw [hFH.mfderiv_eq, A.levelwiseIsotopy_levelwiseIsotopyInv hx] at hcomp
  have key : tangentDeriv I S.heightFunction x (mfderiv I I A.levelwiseIsotopy (A.levelwiseIsotopyInv x) (S.unitSpeedField (A.levelwiseIsotopyInv x))) =
      tangentDeriv I S.heightFunction (A.levelwiseIsotopyInv x) (S.unitSpeedField (A.levelwiseIsotopyInv x)) := by
    simp only [tangentDeriv]; rw [hcomp]; rfl
  rw [key]
  exact S.directionalDeriv_unitSpeedField_eq_one (A.derivAlongCutoffField_pos_of_mem_openSlab hy).ne'

def alteredField (x : M) : TangentSpace I x := by
  classical
  exact if x ∈ A.openSlab then S.derivAlongCutoffField x • A.pushforwardUnitSpeedField x else S.vectorField x

lemma alteredField_of_mem_openSlab {x : M} (hx : x ∈ A.openSlab) : A.alteredField x = S.derivAlongCutoffField x • A.pushforwardUnitSpeedField x := by
  classical
  unfold alteredField; exact if_pos hx

lemma alteredField_of_not_mem_openSlab {x : M} (hx : x ∉ A.openSlab) : A.alteredField x = S.vectorField x := by
  classical
  unfold alteredField; exact if_neg hx

theorem directionalDeriv_alteredField_of_mem_openSlab {x : M} (hx : x ∈ A.openSlab) : tangentDeriv I S.heightFunction x (A.alteredField x) = S.derivAlongCutoffField x := by
  rw [A.alteredField_of_mem_openSlab hx, directionalDeriv_smul, A.directionalDeriv_pushforwardUnitSpeedField hx, mul_one]

lemma heightFunction_mem_Icc_of_mem_Ioo {x : M} (hx : S.heightFunction x ∈ Ioo (S.heightFunction p) (S.heightFunction q)) :
    S.heightFunction x ∈ Icc (S.lower + 2 * S.margin) (S.upper - 2 * S.margin) :=
  ⟨A.lower_mem_innerWindow.1.le.trans hx.1.le, hx.2.le.trans A.upper_mem_innerWindow.2.le⟩

lemma cutoffField_eq_vectorField_of_mem_Ioo {x : M} (hx : S.heightFunction x ∈ Ioo (S.heightFunction p) (S.heightFunction q)) : S.cutoffField x = S.vectorField x := by
  rw [S.cutoffField_apply, S.cutoff_eq_one (A.heightFunction_mem_Icc_of_mem_Ioo hx), one_smul]

lemma levelwiseIsotopyInv_eq_self_of_le {x : M} (hx : x ∈ A.openSlab) (hxa : S.heightFunction x ≤ A.cutLevel + A.margin) : A.levelwiseIsotopyInv x = x := by
  rw [levelwiseIsotopyInv, A.levelCutoff_eq_zero_of_le hxa, A.levelIsotopy.invMap_zero_apply (heightFunction_levelProjection (A.mem_orbitsMeetingLevel_of_mem_openSlab hx))]
  exact (A.regularInteriorLevel_of_lt_of_lt (A.heightFunction_mem_Ioo_of_mem_openSlab hx).1 (A.heightFunction_mem_Ioo_of_mem_openSlab hx).2).levelProjection_levelProjection_eq_self rfl b

theorem alteredField_eq_of_lt {x : M} (hxa : S.heightFunction x < A.cutLevel + A.margin) : A.alteredField x = S.vectorField x := by
  by_cases hx : x ∈ A.openSlab
  · have hev : A.levelwiseIsotopyInv =ᶠ[𝓝 x] id := by
      filter_upwards [A.isOpen_openSlab.mem_nhds hx,
        (isOpen_Iio.preimage S.contMDiff_heightFunction.continuous).mem_nhds (show x ∈ S.heightFunction ⁻¹' Iio (A.cutLevel + A.margin) from hxa)]
        with y hy hya using A.levelwiseIsotopyInv_eq_self_of_le hy (le_of_lt hya)
    have hν : A.pushforwardUnitSpeedField x = S.unitSpeedField x := by
      rw [pushforwardUnitSpeedField, mpullback_apply, hev.mfderiv_eq, mfderiv_id, A.levelwiseIsotopyInv_eq_self_of_le hx hxa.le]
      exact congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x => L (S.unitSpeedField x))
        ContinuousLinearMap.inverse_id
    rw [A.alteredField_of_mem_openSlab hx, hν, unitSpeedField_apply, smul_smul, mul_inv_cancel₀ (A.derivAlongCutoffField_pos_of_mem_openSlab hx).ne', one_smul,
      A.cutoffField_eq_vectorField_of_mem_Ioo (A.heightFunction_mem_Ioo_of_mem_openSlab hx)]
  · exact A.alteredField_of_not_mem_openSlab hx

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] A in
lemma mfderiv_apply_velocity_eq {γ₁ γ₂ : ℝ → M} {g : M → M} {r : ℝ} {v : TangentSpace I (γ₁ r)}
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

lemma levelwiseIsotopyInv_eq_of_ge {y : M} (hyb : b - A.margin ≤ S.heightFunction y) :
    A.levelwiseIsotopyInv y = S.levelProjection (S.heightFunction y) (A.levelIsotopy.invMap 1 (S.levelProjection b y)) := by
  rw [levelwiseIsotopyInv, A.levelCutoff_eq_one_of_ge hyb]

lemma mfderiv_levelwiseIsotopyInv_unitSpeedField {x : M} (hx : x ∈ A.openSlab) (hxb : b - A.margin < S.heightFunction x) :
    (mfderiv I I A.levelwiseIsotopyInv x (S.unitSpeedField x) : E) = (S.unitSpeedField (A.levelwiseIsotopyInv x) : E) := by
  have hxS := A.mem_orbitsMeetingLevel_of_mem_openSlab hx
  have hFx := A.heightFunction_mem_Ioo_of_mem_openSlab hx
  have hreg := A.forall_mem_Ioo_regularInteriorLevel
  have hregx : S.RegularInteriorLevel (S.heightFunction x) := A.regularInteriorLevel_of_lt_of_lt hFx.1 hFx.2
  set w := A.levelIsotopy.invMap 1 (S.levelProjection b x) with hw
  have hwb : S.heightFunction w = b := A.levelIsotopy.invMap_mem_level _ _ (heightFunction_levelProjection hxS)
  have hwS : w ∈ S.orbitsMeetingLevel (S.heightFunction x) := A.mem_orbitsMeetingLevel_of_heightFunction_eq hwb hFx.1 hFx.2
  have hxS' : x ∈ S.orbitsMeetingLevel (S.heightFunction x) := ⟨0, by rw [S.cutoffFlow_zero]⟩
  have hγx : S.levelProjection (S.heightFunction x) x = x := hregx.levelProjection_eq_self rfl
  have h₁ := hasMFDerivAt_levelProjection_level hreg hFx hxS'
  have h₂ := hasMFDerivAt_levelProjection_level hreg hFx hwS
  have hcomm : (A.levelwiseIsotopyInv ∘ fun s => S.levelProjection s x) =ᶠ[𝓝 (S.heightFunction x)] fun s => S.levelProjection s w := by
    filter_upwards [Ioo_mem_nhds hxb hx.2, hregx.eventually_mem_orbitsMeetingLevel hxS'] with s hs hsS
    have hF : S.heightFunction (S.levelProjection s x) = s := heightFunction_levelProjection hsS
    rw [comp_apply, A.levelwiseIsotopyInv_eq_of_ge (by rw [hF]; exact hs.1.le), hF, A.toIsolatedCriticalPair.regularInteriorLevel_level.levelProjection_levelProjection hxS]
  have hg : MDifferentiableAt I I A.levelwiseIsotopyInv (S.levelProjection (S.heightFunction x) x) := by
    rw [hγx]; exact (A.contMDiffAt_levelwiseIsotopyInv hx).mdifferentiableAt (by simp)
  have key := mfderiv_apply_velocity_eq h₁ h₂ hg hcomm
  have he : S.levelProjection (S.heightFunction x) w = A.levelwiseIsotopyInv x := by rw [A.levelwiseIsotopyInv_eq_of_ge hxb.le]
  rw [hγx, he] at key
  exact key

theorem pushforwardUnitSpeedField_eq_of_gt {x : M} (hx : x ∈ A.openSlab) (hxb : b - A.margin < S.heightFunction x) : A.pushforwardUnitSpeedField x = S.unitSpeedField x := by
  rw [pushforwardUnitSpeedField, mpullback_apply]
  have h := A.mfderiv_levelwiseIsotopyInv_unitSpeedField hx hxb
  have hinv := A.mfderiv_levelwiseIsotopy_comp_mfderiv_levelwiseIsotopyInv hx
  rw [A.inverse_mfderiv_levelwiseIsotopyInv hx]
  have : (mfderiv I I A.levelwiseIsotopy (A.levelwiseIsotopyInv x)) (mfderiv I I A.levelwiseIsotopyInv x (S.unitSpeedField x)) = S.unitSpeedField x := by
    have := DFunLike.congr_fun hinv (S.unitSpeedField x)
    rw [ContinuousLinearMap.coe_comp', comp_apply] at this
    exact this
  rw [← this]
  exact congrArg (mfderiv I I A.levelwiseIsotopy (A.levelwiseIsotopyInv x)) h.symm

theorem alteredField_eq_of_gt {x : M} (hxb : b - A.margin < S.heightFunction x) : A.alteredField x = S.vectorField x := by
  by_cases hx : x ∈ A.openSlab
  · rw [A.alteredField_of_mem_openSlab hx, A.pushforwardUnitSpeedField_eq_of_gt hx hxb, unitSpeedField_apply, smul_smul,
      mul_inv_cancel₀ (A.derivAlongCutoffField_pos_of_mem_openSlab hx).ne', one_smul, A.cutoffField_eq_vectorField_of_mem_Ioo (A.heightFunction_mem_Ioo_of_mem_openSlab hx)]
  · exact A.alteredField_of_not_mem_openSlab hx

lemma lt_or_mem_openSlab_or_gt (x : M) : S.heightFunction x < A.cutLevel + A.margin ∨ x ∈ A.openSlab ∨ b - A.margin < S.heightFunction x := by
  by_cases h1 : S.heightFunction x < A.cutLevel + A.margin
  · exact Or.inl h1
  by_cases h2 : b - A.margin < S.heightFunction x
  · exact Or.inr (Or.inr h2)
  · push Not at h1 h2
    exact Or.inr (Or.inl ⟨by linarith [A.margin_pos], by linarith [A.margin_pos]⟩)

theorem contMDiff_alteredField : ContMDiff I I.tangent ∞ (fun x => (⟨x, A.alteredField x⟩ : TangentBundle I M)) := by
  intro x
  rcases A.lt_or_mem_openSlab_or_gt x with h | h | h
  · refine (S.contMDiff_vectorField x).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_Iio.preimage S.contMDiff_heightFunction.continuous).mem_nhds (show x ∈ S.heightFunction ⁻¹' Iio _ from h)]
      with y hy
    simp only [A.alteredField_eq_of_lt hy]
  · have h1 : ContMDiffAt I I.tangent ∞ (fun y => (⟨y, S.derivAlongCutoffField y • A.pushforwardUnitSpeedField y⟩ : TangentBundle I M)) x :=
      (S.contMDiff_derivAlongCutoffField x).smul_section (A.contMDiffAt_pushforwardUnitSpeedField h)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [A.isOpen_openSlab.mem_nhds h] with y hy
    simp only [A.alteredField_of_mem_openSlab hy]
  · refine (S.contMDiff_vectorField x).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_Ioi.preimage S.contMDiff_heightFunction.continuous).mem_nhds (show x ∈ S.heightFunction ⁻¹' Ioi _ from h)]
      with y hy
    simp only [A.alteredField_eq_of_gt hy]

lemma alteredField_eventuallyEq_of_isCriticalPoint {r : M} (hr : IsCriticalPoint I S.heightFunction r) : A.alteredField =ᶠ[𝓝 r] S.vectorField := by
  have hval : S.heightFunction r < A.cutLevel + A.margin ∨ b - A.margin < S.heightFunction r := by
    by_cases hw : S.heightFunction r ∈ Ioo (S.lower + S.margin) (S.upper - S.margin)
    · rcases A.eq_or_eq_of_isCriticalPoint r hr hw with rfl | rfl
      · exact Or.inl (by linarith [A.lower_lt_cutLevel, A.margin_pos])
      · exact Or.inr (by linarith [A.level_lt_upper, A.margin_pos])
    · rw [mem_Ioo, not_and_or, not_lt, not_lt] at hw
      rcases hw with hw | hw
      · exact Or.inl (by linarith [A.lower_mem_innerWindow.1, A.lower_lt_cutLevel, A.margin_pos, S.margin_pos])
      · exact Or.inr (by linarith [A.upper_mem_innerWindow.2, A.level_lt_upper, A.margin_pos, S.margin_pos])
  rcases hval with h | h
  · filter_upwards [(isOpen_Iio.preimage S.contMDiff_heightFunction.continuous).mem_nhds (show r ∈ S.heightFunction ⁻¹' Iio _ from h)]
      with y hy using A.alteredField_eq_of_lt hy
  · filter_upwards [(isOpen_Ioi.preimage S.contMDiff_heightFunction.continuous).mem_nhds (show r ∈ S.heightFunction ⁻¹' Ioi _ from h)]
      with y hy using A.alteredField_eq_of_gt hy

theorem isGradientLike_alteredField : IsGradientAdaptedField I S.heightFunction A.alteredField where
  directionalDeriv_pos x hx := by
    by_cases h : x ∈ A.openSlab
    · rw [A.directionalDeriv_alteredField_of_mem_openSlab h]; exact A.derivAlongCutoffField_pos_of_mem_openSlab h
    · rw [A.alteredField_of_not_mem_openSlab h]; exact S.isGradientLike.directionalDeriv_pos x hx
  exists_normalFormChart r hr := by
    obtain ⟨Ψ, hΨ⟩ := S.isGradientLike.exists_normalFormChart r hr
    obtain ⟨O, hO, hOo, hrO⟩ := mem_nhds_iff.1 (A.alteredField_eventuallyEq_of_isCriticalPoint hr)
    refine ⟨Ψ.restrOpen O hOo hrO, fun x hx => ?_⟩
    rw [QuadraticFormChart.restrOpen_chart_source] at hx
    rw [QuadraticFormChart.restrOpen_chart_coe, show A.alteredField x = S.vectorField x from hO hx.2]
    exact hΨ x hx.1

def alteredGradientSlabData : GradientSlabData I M :=
  { S with vectorField := A.alteredField, contMDiff_vectorField := A.contMDiff_alteredField, isGradientLike := A.isGradientLike_alteredField }

@[simp] lemma alteredGradientSlabData_heightFunction : A.alteredGradientSlabData.heightFunction = S.heightFunction := rfl
@[simp] lemma alteredGradientSlabData_vectorField : A.alteredGradientSlabData.vectorField = A.alteredField := rfl
@[simp] lemma alteredGradientSlabData_lower : A.alteredGradientSlabData.lower = S.lower := rfl
@[simp] lemma alteredGradientSlabData_upper : A.alteredGradientSlabData.upper = S.upper := rfl
@[simp] lemma alteredGradientSlabData_margin : A.alteredGradientSlabData.margin = S.margin := rfl

theorem alteredField_eq_of_not_mem {x : M} (hx : S.heightFunction x ∉ Icc (A.cutLevel + A.margin) (b - A.margin)) : A.alteredField x = S.vectorField x := by
  rw [mem_Icc, not_and_or, not_le, not_le] at hx
  rcases hx with h | h
  · exact A.alteredField_eq_of_lt h
  · exact A.alteredField_eq_of_gt h

theorem isolatedCriticalPair_alteredGradientSlabData : A.alteredGradientSlabData.IsolatedCriticalPair p q b :=
  { isCriticalPoint_lower := A.isCriticalPoint_lower, isCriticalPoint_upper := A.isCriticalPoint_upper, lower_mem_innerWindow := A.lower_mem_innerWindow, upper_mem_innerWindow := A.upper_mem_innerWindow,
    lower_lt_level := A.lower_lt_level, level_lt_upper := A.level_lt_upper, eq_or_eq_of_isCriticalPoint := A.eq_or_eq_of_isCriticalPoint }

end GradientAlterationData

end GradientSlabData

end ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement
