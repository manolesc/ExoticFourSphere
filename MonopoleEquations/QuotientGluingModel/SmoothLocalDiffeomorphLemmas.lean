import MonopoleEquations.QuotientGluingModel.CoverCoordinatesAndCollar
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.HorizontalTubeLocalCharts
open MonopoleEquations.BubbleGluing

theorem isSmoothLocalDiffeomorphAt_of_contDiffOn_inverse {f g : ComplexTwoSpace → ComplexTwoSpace} {S T : Set ComplexTwoSpace} (hS : IsOpen S) (hT : IsOpen T) (hf : MapsTo f S T)
    (hg : MapsTo g T S) (hgf : ∀ x ∈ S, g (f x) = x) (hfg : ∀ y ∈ T, f (g y) = y)
    (sf : ContDiffOn ℝ ∞ f S) (sg : ContDiffOn ℝ ∞ g T) {x : ComplexTwoSpace} (hx : x ∈ S) : IsSmoothLocalDiffeomorphAt f x :=
  ⟨{ toFun := f, invFun := g, source := S, target := T, map_source' := hf, map_target' := hg,
     left_inv' := hgf, right_inv' := hfg, open_source := hS, open_target := hT,
     contMDiffOn_toFun := sf.contMDiffOn, contMDiffOn_invFun := sg.contMDiffOn }, hx, fun _ _ => rfl⟩

theorem isSmoothLocalDiffeomorphAt_comp {f g : ComplexTwoSpace → ComplexTwoSpace} {x y : ComplexTwoSpace} (hg : IsSmoothLocalDiffeomorphAt g y) (hf : IsSmoothLocalDiffeomorphAt f x) (h : f x = y) :
    IsSmoothLocalDiffeomorphAt (g ∘ f) x := by
  subst h; exact hf.comp _ _ hg

theorem continuousAt_of_isSmoothLocalDiffeomorphAt {f : ComplexTwoSpace → ComplexTwoSpace} {x : ComplexTwoSpace} (h : IsSmoothLocalDiffeomorphAt f x) : ContinuousAt f x :=
  h.contMDiffAt.continuousAt

theorem isSmoothLocalDiffeomorphAt_map_snd_of_contDiffOn_inverse {f g : ℂ → ℂ} {S T : Set ℂ} (hS : IsOpen S) (hT : IsOpen T) (hf : MapsTo f S T)
    (hg : MapsTo g T S) (hgf : ∀ x ∈ S, g (f x) = x) (hfg : ∀ y ∈ T, f (g y) = y)
    (sf : ContDiffOn ℝ ∞ f S) (sg : ContDiffOn ℝ ∞ g T) {x : ComplexTwoSpace} (hx : x.2 ∈ S) :
    IsSmoothLocalDiffeomorphAt (fun q : ComplexTwoSpace => (q.1, f q.2)) x := by
  refine isSmoothLocalDiffeomorphAt_of_contDiffOn_inverse (g := fun q : ComplexTwoSpace => (q.1, g q.2)) (S := univ ×ˢ S) (T := univ ×ˢ T)
    (isOpen_univ.prod hS) (isOpen_univ.prod hT) ?_ ?_ ?_ ?_ ?_ ?_ ⟨trivial, hx⟩
  · intro q hq; exact ⟨trivial, hf hq.2⟩
  · intro q hq; exact ⟨trivial, hg hq.2⟩
  · intro q hq; show (q.1, g (f q.2)) = q; rw [hgf _ hq.2]
  · intro q hq; show (q.1, f (g q.2)) = q; rw [hfg _ hq.2]
  · exact contDiff_fst.contDiffOn.prodMk (sf.comp contDiff_snd.contDiffOn (fun q hq => hq.2))
  · exact contDiff_fst.contDiffOn.prodMk (sg.comp contDiff_snd.contDiffOn (fun q hq => hq.2))

theorem isSmoothLocalDiffeomorphAt_mul_fst {E : ℂ → ℂ} {S : Set ℂ} (hS : IsOpen S) (sE : ContDiffOn ℝ ∞ E S)
    (hE : ∀ z ∈ S, E z ≠ 0) {x : ComplexTwoSpace} (hx : x.2 ∈ S) : IsSmoothLocalDiffeomorphAt (fun q : ComplexTwoSpace => (q.1 * E q.2, q.2)) x := by
  have sE' : ContDiffOn ℝ ∞ (fun q : ComplexTwoSpace => E q.2) (univ ×ˢ S) :=
    sE.comp contDiff_snd.contDiffOn (fun q hq => hq.2)
  refine isSmoothLocalDiffeomorphAt_of_contDiffOn_inverse (g := fun q : ComplexTwoSpace => (q.1 / E q.2, q.2)) (S := univ ×ˢ S) (T := univ ×ˢ S)
    (isOpen_univ.prod hS) (isOpen_univ.prod hS) ?_ ?_ ?_ ?_ ?_ ?_ ⟨trivial, hx⟩
  · intro q hq; exact ⟨trivial, hq.2⟩
  · intro q hq; exact ⟨trivial, hq.2⟩
  · intro q hq; show (q.1 * E q.2 / E q.2, q.2) = q; rw [mul_div_cancel_right₀ _ (hE _ hq.2)]
  · intro q hq; show (q.1 / E q.2 * E q.2, q.2) = q; rw [div_mul_cancel₀ _ (hE _ hq.2)]
  · exact (contDiff_fst.contDiffOn.mul sE').prodMk contDiff_snd.contDiffOn
  · have hi : ContDiffOn ℝ ∞ (fun q : ComplexTwoSpace => (E q.2)⁻¹) (univ ×ˢ S) := sE'.inv (fun q hq => hE _ hq.2)
    simp_rw [div_eq_mul_inv]
    exact (contDiff_fst.contDiffOn.mul hi).prodMk contDiff_snd.contDiffOn

theorem contDiff_conj : ContDiff ℝ ∞ (fun z : ℂ => conj z) := by
  have h := (Complex.conjCLE.contDiff (n := ∞))
  convert h using 1
  ext z; simp

theorem isSmoothLocalDiffeomorphAt_conj_fst (x : ComplexTwoSpace) : IsSmoothLocalDiffeomorphAt (fun q : ComplexTwoSpace => (conj q.1, q.2)) x := by
  have sm : ContDiff ℝ ∞ (fun q : ComplexTwoSpace => (conj q.1, q.2)) :=
    (contDiff_conj.comp contDiff_fst).prodMk contDiff_snd
  refine isSmoothLocalDiffeomorphAt_of_contDiffOn_inverse (g := fun q : ComplexTwoSpace => (conj q.1, q.2)) (S := univ) (T := univ) isOpen_univ isOpen_univ
    (mapsTo_univ _ _) (mapsTo_univ _ _) ?_ ?_ sm.contDiffOn sm.contDiffOn trivial
  · intro q _; simp
  · intro q _; simp

theorem contDiffOn_div {f h : ℂ → ℂ} {s : Set ℂ} (hf : ContDiffOn ℝ ∞ f s) (hh : ContDiffOn ℝ ∞ h s)
    (h0 : ∀ x ∈ s, h x ≠ 0) : ContDiffOn ℝ ∞ (fun x => f x / h x) s := by
  simp_rw [div_eq_mul_inv]; exact hf.mul (hh.inv h0)

theorem exp_mem_slitPlane_of_abs_im_lt_pi {z : ℂ} (h : |z.im| < Real.pi) : exp z ∈ slitPlane := by
  rw [abs_lt] at h
  have e : log (exp z) = z := log_exp h.1 h.2.le
  rw [mem_slitPlane_iff_arg]
  refine ⟨?_, exp_ne_zero z⟩
  have : (exp z).arg = z.im := by rw [← log_im, e]
  rw [this]; exact h.2.ne

theorem abs_log_im_lt_pi {z : ℂ} (h : z ∈ slitPlane) : |(log z).im| < Real.pi := by
  rw [mem_slitPlane_iff_arg] at h
  rw [log_im, abs_lt]
  exact ⟨neg_pi_lt_arg _, lt_of_le_of_ne (arg_le_pi _) h.1⟩

theorem isSmoothLocalDiffeomorphAt_exp_sub_snd (c z0 : ℂ) {x : ComplexTwoSpace} (hx : |(x.2 - z0).im| < Real.pi) :
    IsSmoothLocalDiffeomorphAt (fun q : ComplexTwoSpace => (q.1, exp (q.2 - c))) x := by
  set E := exp (z0 - c) with hEdef
  have hE : E ≠ 0 := exp_ne_zero _
  refine isSmoothLocalDiffeomorphAt_map_snd_of_contDiffOn_inverse (f := fun z => exp (z - c)) (g := fun e => z0 + log (e / E)) (S := {z | |(z - z0).im| < Real.pi})
    (T := {e | e / E ∈ slitPlane}) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hx
  · exact isOpen_lt (by fun_prop) continuous_const
  · exact isOpen_slitPlane.preimage (continuous_id.div_const _)
  · intro z hz
    show exp (z - c) / E ∈ slitPlane
    rw [hEdef, ← exp_sub, show z - c - (z0 - c) = z - z0 by ring]
    exact exp_mem_slitPlane_of_abs_im_lt_pi hz
  · intro e he
    show |(z0 + log (e / E) - z0).im| < Real.pi
    rw [add_sub_cancel_left]; exact abs_log_im_lt_pi he
  · intro z hz
    have h := hz; simp only [mem_setOf_eq, abs_lt] at h
    show z0 + log (exp (z - c) / E) = z
    rw [hEdef, ← exp_sub, show z - c - (z0 - c) = z - z0 by ring, log_exp h.1 h.2.le]; ring
  · intro e he
    show exp (z0 + log (e / E) - c) = e
    rw [show z0 + log (e / E) - c = (z0 - c) + log (e / E) by ring, exp_add, ← hEdef,
      exp_log (slitPlane_ne_zero he)]
    field_simp
  · exact (Complex.contDiff_exp.comp (contDiff_id.sub contDiff_const)).contDiffOn
  · intro e he
    exact (contDiffAt_const.add (((contDiffAt_log he).restrict_scalars ℝ).comp e
      ((contDiff_id.div_const E).contDiffAt))).contDiffWithinAt

theorem isSmoothLocalDiffeomorphAt_localCoordAtOne_snd {x : ComplexTwoSpace} (hx : x.2 + 1 ≠ 0) : IsSmoothLocalDiffeomorphAt (fun q : ComplexTwoSpace => (q.1, localCoordAtOne q.2)) x := by
  refine isSmoothLocalDiffeomorphAt_map_snd_of_contDiffOn_inverse (f := localCoordAtOne) (g := fun X => (2 + X) / (2 - X)) (S := {e | e + 1 ≠ 0}) (T := {X | 2 - X ≠ 0})
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hx
  · exact isOpen_ne_fun (by fun_prop) continuous_const
  · exact isOpen_ne_fun (by fun_prop) continuous_const
  · intro e he
    have he' : e + 1 ≠ 0 := he
    show 2 - localCoordAtOne e ≠ 0
    have : 2 - localCoordAtOne e = 4 / (e + 1) := by unfold localCoordAtOne; field_simp; ring
    rw [this]; exact div_ne_zero (by norm_num) he'
  · intro X hX
    have hX' : 2 - X ≠ 0 := hX
    show (2 + X) / (2 - X) + 1 ≠ 0
    have : (2 + X) / (2 - X) + 1 = 4 / (2 - X) := by field_simp; ring
    rw [this]; exact div_ne_zero (by norm_num) hX'
  · intro e he
    have he' : e + 1 ≠ 0 := he
    show (2 + localCoordAtOne e) / (2 - localCoordAtOne e) = e
    have h1 : 2 - localCoordAtOne e = 4 / (e + 1) := by unfold localCoordAtOne; field_simp; ring
    have h2 : 2 + localCoordAtOne e = 4 * e / (e + 1) := by unfold localCoordAtOne; field_simp; ring
    rw [h1, h2]; field_simp
  · intro X hX
    have hX' : 2 - X ≠ 0 := hX
    show localCoordAtOne ((2 + X) / (2 - X)) = X
    unfold localCoordAtOne
    have h1 : (2 + X) / (2 - X) + 1 = 4 / (2 - X) := by field_simp; ring
    have h2 : (2 + X) / (2 - X) - 1 = 2 * X / (2 - X) := by field_simp; ring
    rw [h1, h2]; field_simp; ring
  · exact contDiffOn_div (contDiffOn_const.mul (contDiffOn_id.sub contDiffOn_const))
      (contDiffOn_id.add contDiffOn_const) (fun e he => he)
  · exact contDiffOn_div (contDiffOn_const.add contDiffOn_id) (contDiffOn_const.sub contDiffOn_id)
      (fun e he => he)

end MonopoleEquations.HorizontalTubeLocalCharts
