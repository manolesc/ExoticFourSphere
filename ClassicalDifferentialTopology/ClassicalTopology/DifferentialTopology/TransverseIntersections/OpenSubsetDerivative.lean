import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Basic

open scoped Manifold Topology
open Set Filter Function TopologicalSpace

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

theorem writtenInExtChartAt_opens_subtype_val_eventuallyEq (U : Opens M) (x : U) :
    writtenInExtChartAt I I x (Subtype.val : U → M) =ᶠ[𝓝[range I] (extChartAt I x x)] id := by
  have hev := U.chartAt_subtype_val_symm_eventuallyEq (H := H) (x := x)
  have hpt : extChartAt I x x = I (chartAt H x.1 x.1) := rfl
  have htgt : (chartAt H x.1).target ∈ 𝓝 (chartAt H x.1 x.1) :=
    (chartAt H x.1).open_target.mem_nhds (mem_chart_target H x.1)
  have hcont : ContinuousWithinAt I.symm (range I) (extChartAt I x x) := I.continuousWithinAt_symm
  have hI : I.symm (extChartAt I x x) = chartAt H x.1 x.1 := by rw [hpt, I.left_inv]
  rw [← hI] at hev htgt
  filter_upwards [hcont.preimage_mem_nhdsWithin (hev.and (htgt)) , self_mem_nhdsWithin] with y hy hyr
  obtain ⟨hy1, hy2⟩ := hy
  simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend, PartialEquiv.coe_trans,
    ModelWithCorners.toPartialEquiv_coe, OpenPartialHomeomorph.toFun_eq_coe, PartialEquiv.coe_trans_symm,
    OpenPartialHomeomorph.coe_toPartialEquiv_symm, ModelWithCorners.toPartialEquiv_coe_symm, Function.comp_apply, id_eq]
  have : Subtype.val ((chartAt H x).symm (I.symm y)) = (chartAt H x.1).symm (I.symm y) := hy1.symm
  rw [this, (chartAt H x.1).right_inv hy2, I.right_inv hyr]

theorem hasMFDerivAt_opens_subtype_val (U : Opens M) (x : U) :
    HasMFDerivAt I I (Subtype.val : U → M) x (ContinuousLinearMap.id 𝕜 E) := by
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  have h := writtenInExtChartAt_opens_subtype_val_eventuallyEq (I := I) U x
  exact (hasFDerivWithinAt_id _ _).congr_of_eventuallyEq h
      (by simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_to_inv, id_eq]; rfl)

theorem hasMFDerivAt_comp_opens_subtype_val (U : Opens M) {f : M → N} {x : U}
    {f' : TangentSpace I (x : M) →L[𝕜] TangentSpace I' (f x)} (hf : HasMFDerivAt I I' f x f') :
    HasMFDerivAt I I' (f ∘ Subtype.val : U → N) x f' := by
  have := hf.comp x (hasMFDerivAt_opens_subtype_val U x)
  exact this.congr_mfderiv (ContinuousLinearMap.comp_id f')

theorem mfderiv_comp_opens_subtype_val (U : Opens M) {f : M → N} {x : U} (hf : MDifferentiableAt I I' f x) :
    mfderiv I I' (f ∘ Subtype.val : U → N) x = mfderiv I I' f x :=
  (hasMFDerivAt_comp_opens_subtype_val U hf.hasMFDerivAt).mfderiv

end ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology
