import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.NegatedHeightFunction
import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.GradientLikeFieldExistence
import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.GradientLikeVectorField
import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.IndexOrderedCriticalValues
import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.GradientLikeFlowProduct
import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.EmbeddedCompactDomain
set_option backward.isDefEq.respectTransparency false

open scoped Manifold Topology ContDiff Bundle
open Set Function Filter
open ClassicalDifferentialTopology.ClassicalTopology.ManifoldBoundaryCollar ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad

universe u

variable {n : ℕ} {C : ManifoldTriad.{u} n}

namespace NondegenerateHeightFunction

variable (T : C.NondegenerateHeightFunction)

lemma mdifferentiableAt_toFun (x : C.total) : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) T.toFun x :=
  (T.contMDiff x).mdifferentiableAt (by simp)

lemma isCriticalPoint_one_sub_iff (x : C.total) :
    IsCriticalPoint (𝓡∂ (n + 1)) (fun w => 1 - T.toFun w) x ↔ IsCriticalPoint (𝓡∂ (n + 1)) T.toFun x :=
  isCriticalPoint_const_sub_iff (T.mdifferentiableAt_toFun x) 1

lemma directionalDeriv_one_sub (z : C.total) (v : TangentSpace (𝓡∂ (n + 1)) z) :
    directionalDeriv (fun w => 1 - T.toFun w) z v = -directionalDeriv T.toFun z v :=
  directionalDeriv_const_sub (T.mdifferentiableAt_toFun z) 1 v

lemma eventually_mfderiv_one_sub_ne_zero :
    ∀ᶠ z in 𝓝ˢ ((𝓡∂ (n + 1)).boundary C.total), mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) (fun w => 1 - T.toFun w) z ≠ 0 := by
  filter_upwards [T.eventually_mfderiv_ne_zero_nhdsSet_boundary] with z hz
  rw [mfderiv_const_sub (T.mdifferentiableAt_toFun z)]
  exact neg_ne_zero.2 hz

lemma isCriticalPoint_one_sub_comp_val_iff (x : ManifoldInterior n C.total) :
    IsCriticalPoint (𝓡 (n + 1)) (fun y : ManifoldInterior n C.total => 1 - (T.toFun ∘ Subtype.val) y) x ↔
      IsCriticalPoint (𝓡 (n + 1)) (T.toFun ∘ Subtype.val) x :=
  isCriticalPoint_const_sub_iff ((T.contMDiff_comp_val x).mdifferentiableAt (by simp)) 1

lemma hasNondegenerateCriticalPoints_one_sub : HasNondegenerateCriticalPoints (𝓡 (n + 1)) (fun y : ManifoldInterior n C.total => 1 - (T.toFun ∘ Subtype.val) y) :=
  fun x hx => (isNondegenerate_secondDeriv_const_sub_iff 1).2 (T.hasNondegenerateCriticalPoints x ((T.isCriticalPoint_one_sub_comp_val_iff x).1 hx))

def symm : C.symm.NondegenerateHeightFunction where
  toFun x := 1 - T.toFun x
  contMDiff := contMDiff_const.sub T.contMDiff
  mem_Icc x := ⟨by linarith [(T.mem_Icc x).2], by linarith [(T.mem_Icc x).1]⟩
  preimage_zero := by
    ext x
    have h1 : x ∈ T.toFun ⁻¹' {1} ↔ x ∈ range C.outgoingInclusion := by rw [T.preimage_one]
    have h2 : T.toFun x = 1 ↔ x ∈ range C.outgoingInclusion := h1
    show 1 - T.toFun x = 0 ↔ x ∈ range C.outgoingInclusion
    rw [sub_eq_zero, eq_comm, h2]
  preimage_one := by
    ext x
    have h1 : x ∈ T.toFun ⁻¹' {0} ↔ x ∈ range C.incomingInclusion := by rw [T.preimage_zero]
    have h2 : T.toFun x = 0 ↔ x ∈ range C.incomingInclusion := h1
    show 1 - T.toFun x = 1 ↔ x ∈ range C.incomingInclusion
    rw [sub_eq_self, h2]
  directionalDeriv_pos_of_normalCoord_pos z hz v hv := by
    have h : ∀ (z' : C.total) (hz' : z' ∈ range C.outgoingInclusion) (v' : TangentSpace (𝓡∂ (n + 1)) z'), 0 < normalCoord v' →
        0 < directionalDeriv (fun w => 1 - T.toFun w) z' v' := fun z' hz' v' hv' => by
      rw [T.directionalDeriv_one_sub]; exact neg_pos.2 (T.directionalDeriv_neg_of_normalCoord_pos z' hz' v' hv')
    exact h z hz v hv
  directionalDeriv_neg_of_normalCoord_pos z hz v hv := by
    have h : ∀ (z' : C.total) (hz' : z' ∈ range C.incomingInclusion) (v' : TangentSpace (𝓡∂ (n + 1)) z'), 0 < normalCoord v' →
        directionalDeriv (fun w => 1 - T.toFun w) z' v' < 0 := fun z' hz' v' hv' => by
      rw [T.directionalDeriv_one_sub]; exact neg_lt_zero.2 (T.directionalDeriv_pos_of_normalCoord_pos z' hz' v' hv')
    exact h z hz v hv
  eventually_mfderiv_ne_zero_nhdsSet_boundary := T.eventually_mfderiv_one_sub_ne_zero
  mem_interior_of_isCriticalPoint x hx := by
    have hx' : IsCriticalPoint (𝓡∂ (n + 1)) (fun w => 1 - T.toFun w) x := hx
    exact T.mem_interior_of_isCriticalPoint x ((T.isCriticalPoint_one_sub_iff x).1 hx')
  hasNondegenerateCriticalPoints := T.hasNondegenerateCriticalPoints_one_sub
  injOn_criticalPoints x hx y hy hxy := by
    have hx' : IsCriticalPoint (𝓡∂ (n + 1)) (fun w => 1 - T.toFun w) x := hx
    have hy' : IsCriticalPoint (𝓡∂ (n + 1)) (fun w => 1 - T.toFun w) y := hy
    have hxy' : 1 - T.toFun x = 1 - T.toFun y := hxy
    exact T.injOn_criticalPoints ((T.isCriticalPoint_one_sub_iff x).1 hx') ((T.isCriticalPoint_one_sub_iff y).1 hy')
      (sub_right_injective hxy')

@[simp] lemma symm_toFun (x : C.total) : T.symm.toFun x = 1 - T.toFun x := rfl

@[simp] lemma symm_criticalSet : T.symm.criticalSet = T.criticalSet := by
  ext x
  have h := T.isCriticalPoint_one_sub_iff x
  exact h

lemma mem_criticalSet_of_mem_symm {z : C.total} (hz : z ∈ T.symm.criticalSet) : z ∈ T.criticalSet := T.symm_criticalSet ▸ hz
lemma mem_symm_criticalSet {z : C.total} (hz : z ∈ T.criticalSet) : z ∈ T.symm.criticalSet := T.symm_criticalSet.symm ▸ hz

lemma index_le (z : C.total) (hz : z ∈ T.criticalSet) : T.index z hz ≤ n + 1 := by
  unfold index
  rw [negativeIndex_secondDeriv]
  exact (negativeIndex_le_finrank _).trans (by rw [finrank_euclideanSpace_fin])

theorem symm_index (z : C.total) (hz : z ∈ T.symm.criticalSet) :
    T.symm.index z hz = (n + 1) - T.index z (T.mem_criticalSet_of_mem_symm hz) := by
  set x : ManifoldInterior n C.total := ⟨z, T.criticalSet_subset_interior (T.mem_criticalSet_of_mem_symm hz)⟩ with hx
  have hz' : IsCriticalPoint (𝓡 (n + 1)) (T.toFun ∘ Subtype.val) x := (T.isCriticalPoint_comp_val_iff_mem_criticalSet _).2 (T.mem_criticalSet_of_mem_symm hz)
  have h := negativeIndex_secondDeriv_const_sub (I := 𝓡 (n + 1)) ((T.contMDiff_comp_val x).of_le (by norm_cast))
    (T.hasNondegenerateCriticalPoints x hz') 1
  rw [finrank_euclideanSpace_fin] at h
  exact h

end NondegenerateHeightFunction

namespace GradientLikeInteriorVectorField

variable {T : C.NondegenerateHeightFunction} (ξ : C.GradientLikeInteriorVectorField T.toFun)

def symm : C.symm.GradientLikeInteriorVectorField T.symm.toFun where
  vectorField x := -ξ.vectorField x
  contMDiff_vectorField := by
    have h := (contMDiff_const (c := (-1 : ℝ))).smul_section ξ.contMDiff_vectorField
    have h' : ContMDiff (𝓡 (n + 1)) (𝓡 (n + 1)).tangent ∞
        (fun x : ManifoldInterior n C.total => (⟨x, -ξ.vectorField x⟩ : TangentBundle (𝓡 (n + 1)) (ManifoldInterior n C.total))) :=
      h.congr fun x => by
        show (⟨x, -ξ.vectorField x⟩ : TangentBundle (𝓡 (n + 1)) (ManifoldInterior n C.total)) = ⟨x, (-1 : ℝ) • ξ.vectorField x⟩
        rw [neg_one_smul]
    exact h'
  isGradientLike := by
    have h : IsGradientAdaptedField (𝓡 (n + 1)) (fun y : ManifoldInterior n C.total => 1 - (T.toFun ∘ Subtype.val) y) (fun x => -ξ.vectorField x) :=
      ξ.isGradientLike.const_sub (T.contMDiff_comp_val.of_le (by norm_cast)) T.hasNondegenerateCriticalPoints 1
    exact h

@[simp] lemma symm_vectorField (x : ManifoldInterior n C.total) : ξ.symm.vectorField x = -ξ.vectorField x := rfl

end GradientLikeInteriorVectorField

end ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad
