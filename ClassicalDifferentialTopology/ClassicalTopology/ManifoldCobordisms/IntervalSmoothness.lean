import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.IccSmoothness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] {HX : Type*} [TopologicalSpace HX]
  {J : ModelWithCorners ℝ EX HX} {X : Type*} [TopologicalSpace X] [ChartedSpace HX X]
  {m : WithTop ℕ∞} {x y : ℝ} [h : Fact (x < y)]

section

omit h in
lemma iccLeftChart_extend_apply (z : Icc x y) [Fact (x < y)] :
    (IccLeftChart x y).extend (𝓡∂ 1) z = WithLp.toLp 2 (fun _ : Fin 1 => (z : ℝ) - x) := rfl

omit h in
lemma iccRightChart_extend_apply (z : Icc x y) [Fact (x < y)] :
    (IccRightChart x y).extend (𝓡∂ 1) z = WithLp.toLp 2 (fun _ : Fin 1 => y - (z : ℝ)) := rfl

lemma contDiff_toLp_sub_left :
    ContDiff ℝ m (fun r : ℝ => (WithLp.toLp 2 (fun _ : Fin 1 => r - x) : EuclideanSpace ℝ (Fin 1))) :=
  contDiff_euclidean.2 fun _ => contDiff_id.sub contDiff_const

lemma contDiff_toLp_sub_right :
    ContDiff ℝ m (fun r : ℝ => (WithLp.toLp 2 (fun _ : Fin 1 => y - r) : EuclideanSpace ℝ (Fin 1))) :=
  contDiff_euclidean.2 fun _ => contDiff_const.sub contDiff_id

theorem contMDiffWithinAt_Icc_iff {k : X → Icc x y} {s : Set X} {p : X} :
    ContMDiffWithinAt J (𝓡∂ 1) m k s p ↔ ContMDiffWithinAt J 𝓘(ℝ, ℝ) m (fun q => (k q : ℝ)) s p := by
  refine ⟨fun hk => (contMDiff_subtype_coe_Icc.contMDiffAt).comp_contMDiffWithinAt p hk, fun hk => ?_⟩
  have hcont : ContinuousWithinAt k s p :=
    Topology.IsInducing.subtypeVal.continuousWithinAt_iff.2 hk.continuousWithinAt
  rw [contMDiffWithinAt_iff_target]
  refine ⟨hcont, ?_⟩
  by_cases hp : (k p : ℝ) < y
  · rw [extChartAt, Icc_chartedSpaceChartAt_of_le_top hp]
    have heq : ((IccLeftChart x y).extend (𝓡∂ 1) ∘ k) =ᶠ[𝓝[s] p]
        fun q => (WithLp.toLp 2 (fun _ : Fin 1 => (k q : ℝ) - x) : EuclideanSpace ℝ (Fin 1)) :=
      Filter.Eventually.of_forall fun q => iccLeftChart_extend_apply (k q)
    exact ((contDiff_toLp_sub_left.contMDiff.contMDiffAt).comp_contMDiffWithinAt p hk
      ).congr_of_eventuallyEq heq (iccLeftChart_extend_apply (k p))
  · rw [extChartAt, Icc_chartedSpaceChartAt_of_top_le (not_lt.1 hp)]
    have heq : ((IccRightChart x y).extend (𝓡∂ 1) ∘ k) =ᶠ[𝓝[s] p]
        fun q => (WithLp.toLp 2 (fun _ : Fin 1 => y - (k q : ℝ)) : EuclideanSpace ℝ (Fin 1)) :=
      Filter.Eventually.of_forall fun q => iccRightChart_extend_apply (k q)
    exact ((contDiff_toLp_sub_right.contMDiff.contMDiffAt).comp_contMDiffWithinAt p hk
      ).congr_of_eventuallyEq heq (iccRightChart_extend_apply (k p))

theorem contMDiffWithinAt_prod_Icc_iff {f : X → M × Icc x y} {s : Set X} {p : X} :
    ContMDiffWithinAt J (I.prod (𝓡∂ 1)) m f s p ↔
      ContMDiffWithinAt J I m (fun q => (f q).1) s p ∧
        ContMDiffWithinAt J 𝓘(ℝ, ℝ) m (fun q => ((f q).2 : ℝ)) s p := by
  rw [contMDiffWithinAt_prod_iff, contMDiffWithinAt_Icc_iff]
  rfl

theorem contMDiff_prod_Icc_iff {f : X → M × Icc x y} :
    ContMDiff J (I.prod (𝓡∂ 1)) m f ↔
      ContMDiff J I m (fun q => (f q).1) ∧ ContMDiff J 𝓘(ℝ, ℝ) m (fun q => ((f q).2 : ℝ)) :=
  ⟨fun hf => ⟨fun p => (contMDiffWithinAt_prod_Icc_iff.1 (hf p)).1,
      fun p => (contMDiffWithinAt_prod_Icc_iff.1 (hf p)).2⟩,
    fun hf p => contMDiffWithinAt_prod_Icc_iff.2 ⟨hf.1 p, hf.2 p⟩⟩

end

section

theorem contMDiff_prod_coe_Icc :
    ContMDiff (I.prod (𝓡∂ 1)) (I.prod 𝓘(ℝ, ℝ)) m (fun p : M × Icc x y => (p.1, (p.2 : ℝ))) :=
  contMDiff_fst.prodMk (contMDiff_subtype_coe_Icc.comp contMDiff_snd)

theorem _root_.ContMDiffWithinAt.restrict_Icc {g : M × ℝ → N} {s : Set M} {a : M} {t : Icc x y}
    (hg : ContMDiffWithinAt (I.prod 𝓘(ℝ, ℝ)) I' m g (s ×ˢ Icc x y) (a, (t : ℝ))) :
    ContMDiffWithinAt (I.prod (𝓡∂ 1)) I' m (fun p : M × Icc x y => g (p.1, (p.2 : ℝ)))
      (s ×ˢ univ) (a, t) :=
  hg.comp (a, t) contMDiff_prod_coe_Icc.contMDiffAt.contMDiffWithinAt
    fun p hp => mk_mem_prod hp.1 p.2.prop

theorem _root_.ContMDiffOn.restrict_Icc {g : M × ℝ → N} {s : Set M}
    (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) I' m g (s ×ˢ Icc x y)) :
    ContMDiffOn (I.prod (𝓡∂ 1)) I' m (fun p : M × Icc x y => g (p.1, (p.2 : ℝ))) (s ×ˢ univ) :=
  fun p hp => (hg (p.1, (p.2 : ℝ)) (mk_mem_prod hp.1 p.2.prop)).restrict_Icc

theorem _root_.ContMDiffOn.contMDiff_restrict_Icc {g : M × ℝ → N}
    (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) I' m g (univ ×ˢ Icc x y)) :
    ContMDiff (I.prod (𝓡∂ 1)) I' m (fun p : M × Icc x y => g (p.1, (p.2 : ℝ))) := by
  rw [← contMDiffOn_univ, ← univ_prod_univ]
  exact hg.restrict_Icc

end

end ClassicalDifferentialTopology.ClassicalTopology.IccSmoothness

end
