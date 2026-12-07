import MonopoleEquations.NeckMetricEstimates.UniformBoundsInverseSqrt
open scoped ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations

namespace IsSmoothNearCalculus
variable {E A B D : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup A]
  [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup D] [NormedSpace ℝ D]

theorem natCast_le_infty (n : ℕ) : (n : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top

theorem contDiffAt_of_isSmoothNear {f : E → A} {x : E} (h : IsSmoothNear f x) : ContDiffAt ℝ ∞ f x := h.self_of_nhds

theorem contDiffAt_nat_of_isSmoothNear {f : E → A} {x : E} (h : IsSmoothNear f x) (n : ℕ) : ContDiffAt ℝ n f x :=
  (contDiffAt_of_isSmoothNear h).of_le (natCast_le_infty n)

theorem exists_isOpen_contDiffOn_of_isSmoothNear {f : E → A} {x : E} (h : IsSmoothNear f x) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ ∞ f U := by
  obtain ⟨U, hU, hUo, hxU⟩ := _root_.eventually_nhds_iff.1 h
  exact ⟨U, hUo, hxU, fun y hy => (hU y hy).contDiffWithinAt⟩

theorem isSmoothNear_congr_eventuallyEq {f g : E → A} {x : E} (h : IsSmoothNear f x) (hgf : g =ᶠ[𝓝 x] f) : IsSmoothNear g x := by
  filter_upwards [h, hgf.eventuallyEq_nhds] with y hy hy' using hy.congr_of_eventuallyEq hy'

theorem isSmoothNear_of_contDiff {f : E → A} (hf : ContDiff ℝ ∞ f) (x : E) : IsSmoothNear f x :=
  Filter.Eventually.of_forall fun _ => hf.contDiffAt

theorem isSmoothNear_const (c : A) (x : E) : IsSmoothNear (fun _ : E => c) x :=
  Filter.Eventually.of_forall fun _ => contDiffAt_const

theorem isSmoothNear_add {f g : E → A} {x : E} (hf : IsSmoothNear f x) (hg : IsSmoothNear g x) :
    IsSmoothNear (fun y => f y + g y) x := by
  filter_upwards [hf, hg] with y h1 h2 using h1.add h2

theorem isSmoothNear_sub {f g : E → A} {x : E} (hf : IsSmoothNear f x) (hg : IsSmoothNear g x) :
    IsSmoothNear (fun y => f y - g y) x := by
  filter_upwards [hf, hg] with y h1 h2 using h1.sub h2

theorem isSmoothNear_continuousLinearMap_comp {f : E → A} {x : E} (hf : IsSmoothNear f x) (L : A →L[ℝ] B) :
    IsSmoothNear (fun y => L (f y)) x := by
  filter_upwards [hf] with y h1 using L.contDiff.comp_contDiffAt y h1

theorem isSmoothNear_const_smul {f : E → A} {x : E} (hf : IsSmoothNear f x) (c : ℝ) :
    IsSmoothNear (fun y => c • f y) x := by
  filter_upwards [hf] with y h1 using h1.const_smul c

theorem isSmoothNear_bilinear {f : E → A} {g : E → B} {x : E} (hf : IsSmoothNear f x) (hg : IsSmoothNear g x)
    (L : A →L[ℝ] B →L[ℝ] D) : IsSmoothNear (fun y => L (f y) (g y)) x := by
  filter_upwards [hf, hg] with y h1 h2 using (L.contDiff.comp_contDiffAt y h1).clm_apply h2

theorem isSmoothNear_fderiv {f : E → A} {x : E} (hf : IsSmoothNear f x) : IsSmoothNear (fderiv ℝ f) x := by
  obtain ⟨U, hUo, hxU, hU⟩ := exists_isOpen_contDiffOn_of_isSmoothNear hf
  have h2 : ContDiffOn ℝ ∞ (fderiv ℝ f) U := hU.fderiv_of_isOpen hUo (by simp)
  filter_upwards [hUo.mem_nhds hxU] with y hy using h2.contDiffAt (hUo.mem_nhds hy)

end IsSmoothNearCalculus

open IsSmoothNearCalculus

variable {ι E A B D : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup A]
  [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup D] [NormedSpace ℝ D]

theorem HasUniformDerivBounds.const (k : ℕ) (S : ι → Set E) (w : ι → ℝ) (c : ι → A)
    (hc : ∃ C, ∀ i, ‖c i‖ ≤ C * w i) (hw : ∀ i, 0 ≤ w i) : HasUniformDerivBounds k S w fun i _ => c i := by
  obtain ⟨C, hC⟩ := hc
  refine ⟨fun i x _ => isSmoothNear_const _ _, max C 0, le_max_right _ _, ?_⟩
  intro i x _ j _
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [norm_iteratedFDeriv_zero]
    exact (hC i).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hw i))
  · rw [iteratedFDeriv_const_of_ne hj.ne']
    simpa using mul_nonneg (le_max_right C 0) (hw i)

theorem HasUniformDerivBounds.affine (k : ℕ) (S : ι → Set E) (w : ι → ℝ) (c : ι → A) (L : ι → (E →L[ℝ] A))
    (hc : ∃ C, ∀ i, ‖L i‖ ≤ C * w i ∧ ∀ x ∈ S i, ‖c i + L i x‖ ≤ C * w i) (hw : ∀ i, 0 ≤ w i) :
    HasUniformDerivBounds k S w fun i x => c i + L i x := by
  obtain ⟨C, hC⟩ := hc
  refine ⟨fun i x _ => isSmoothNear_of_contDiff (contDiff_const.add (L i).contDiff) x, max C 0, le_max_right _ _, ?_⟩
  intro i x hx j _
  have hCw : C * w i ≤ max C 0 * w i := mul_le_mul_of_nonneg_right (le_max_left _ _) (hw i)
  rcases j with _ | m
  · rw [norm_iteratedFDeriv_zero]; exact ((hC i).2 x hx).trans hCw
  · rw [← norm_iteratedFDeriv_fderiv]
    have hd : fderiv ℝ (fun x => c i + L i x) = fun _ => L i := by
      funext y; rw [fderiv_const_add]; exact (L i).fderiv
    rw [hd]
    rcases m with _ | m
    · rw [norm_iteratedFDeriv_zero]; exact (hC i).1.trans hCw
    · rw [iteratedFDeriv_succ_const]
      simpa using mul_nonneg (le_max_right C 0) (hw i)

end MonopoleEquations
