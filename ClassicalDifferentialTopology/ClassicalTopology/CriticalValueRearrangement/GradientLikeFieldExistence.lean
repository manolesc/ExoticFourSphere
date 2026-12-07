import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.NormalFormGradientField
import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.NondegenerateHeightFunction

open scoped Manifold Topology ContDiff Bundle
open Set Function Filter
open ClassicalDifferentialTopology.ClassicalTopology.ManifoldBoundaryCollar ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad

universe u

variable {n : ℕ} {C : ManifoldTriad.{u} n}

structure GradientLikeInteriorVectorField (C : ManifoldTriad.{u} n) (f : C.total → ℝ) where
  vectorField : (x : ManifoldInterior n C.total) → TangentSpace (𝓡 (n + 1)) x
  contMDiff_vectorField : ContMDiff (𝓡 (n + 1)) (𝓡 (n + 1)).tangent ∞
    (fun x => (⟨x, vectorField x⟩ : TangentBundle (𝓡 (n + 1)) (ManifoldInterior n C.total)))
  isGradientLike : IsGradientAdaptedField (𝓡 (n + 1)) (f ∘ Subtype.val) vectorField

namespace NondegenerateHeightFunction

variable (T : C.NondegenerateHeightFunction)

lemma contMDiff_comp_val :
    ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ (T.toFun ∘ (Subtype.val : ManifoldInterior n C.total → C.total)) :=
  contMDiff_comp_interior_val T.contMDiff

lemma setOf_isCriticalPoint_comp_val :
    {x : ManifoldInterior n C.total | IsCriticalPoint (𝓡 (n + 1)) (T.toFun ∘ Subtype.val) x} = Subtype.val ⁻¹' T.criticalSet := by
  ext x; exact T.isCriticalPoint_comp_val_iff_mem_criticalSet x

lemma isCompact_setOf_isCriticalPoint_comp_val :
    IsCompact {x : ManifoldInterior n C.total | IsCriticalPoint (𝓡 (n + 1)) (T.toFun ∘ Subtype.val) x} := by
  obtain ⟨V, hVo, hBdV, hVreg⟩ := mem_nhdsSet_iff_exists.1 T.eventually_mfderiv_ne_zero_nhdsSet_boundary
  have hK : IsCompact (Vᶜ : Set C.total) := hVo.isClosed_compl.isCompact
  have hKi : Vᶜ ⊆ (𝓡∂ (n + 1)).interior C.total := by
    intro x hx
    rw [← ModelWithCorners.compl_boundary]
    exact fun hb => hx (hBdV hb)
  have hK' : IsCompact ((Subtype.val : ManifoldInterior n C.total → C.total) ⁻¹' Vᶜ) := by
    rw [isOpenEmbedding_interior_val.isInducing.isCompact_iff, image_preimage_eq_inter_range,
      Subtype.range_coe, inter_eq_left.2 hKi]
    exact hK
  refine hK'.of_isClosed_subset (isClosed_setOf_isCriticalPoint (T.contMDiff_comp_val.of_le (by simp)))
    fun x hx => ?_
  rw [mem_setOf_eq, T.isCriticalPoint_comp_val_iff_mem_criticalSet] at hx
  exact fun hxV => hVreg hxV hx

theorem finite_setOf_isCriticalPoint_comp_val :
    {x : ManifoldInterior n C.total | IsCriticalPoint (𝓡 (n + 1)) (T.toFun ∘ Subtype.val) x}.Finite := by
  have h2 : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) 2 (T.toFun ∘ (Subtype.val : ManifoldInterior n C.total → C.total)) :=
    T.contMDiff_comp_val.of_le (by norm_cast)
  obtain ⟨t, -, ht⟩ := T.isCompact_setOf_isCriticalPoint_comp_val.elim_nhds_subcover
    (fun x => {y | IsCriticalPoint (𝓡 (n + 1)) (T.toFun ∘ Subtype.val) y → y = x})
    fun x hx => eventually_eq_of_isCriticalPoint_of_isNondegenerate h2 hx (T.hasNondegenerateCriticalPoints x hx)
  refine t.finite_toSet.subset fun y hy => ?_
  obtain ⟨x, hxt, hyx⟩ := mem_iUnion₂.1 (ht hy)
  rw [Finset.mem_coe, hyx hy]; exact hxt

theorem finite_criticalSet : T.criticalSet.Finite := by
  have : T.criticalSet = Subtype.val '' {x : ManifoldInterior n C.total | IsCriticalPoint (𝓡 (n + 1)) (T.toFun ∘ Subtype.val) x} := by
    rw [T.setOf_isCriticalPoint_comp_val, image_preimage_eq_inter_range, Subtype.range_coe,
      inter_eq_left.2 T.criticalSet_subset_interior]
  rw [this]
  exact T.finite_setOf_isCriticalPoint_comp_val.image _

theorem nonempty_gradientLikeField : Nonempty (C.GradientLikeInteriorVectorField T.toFun) := by
  obtain ⟨ξ, hξ, hgl⟩ := exists_isGradientLike (I := 𝓡 (n + 1)) T.contMDiff_comp_val T.hasNondegenerateCriticalPoints
    T.finite_setOf_isCriticalPoint_comp_val
  exact ⟨⟨ξ, hξ, hgl⟩⟩

end NondegenerateHeightFunction

end ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad
