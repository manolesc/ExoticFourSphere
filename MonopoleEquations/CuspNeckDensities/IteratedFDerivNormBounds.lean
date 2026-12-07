import MonopoleEquations.CuspNeckDensities.ParametrizedBaseCharts
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.ThickCothRegionCharts

variable {A B C : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup C] [NormedSpace ℝ C]

theorem contDiffAt_of_isSmoothNear {f : A → B} {x : A} (h : IsSmoothNear f x) : ContDiffAt ℝ ∞ f x := h.self_of_nhds

theorem isSmoothNear_of_contDiffOn {f : A → B} {s : Set A} (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) {x : A} (hx : x ∈ s) :
    IsSmoothNear f x := by
  filter_upwards [hs.mem_nhds hx] with y hy
  exact hf.contDiffAt (hs.mem_nhds hy)

theorem isSmoothNear_of_contDiff {f : A → B} (hf : ContDiff ℝ ∞ f) (x : A) : IsSmoothNear f x :=
  Eventually.of_forall fun _ => hf.contDiffAt

theorem isSmoothNear_congr {f g : A → B} {x : A} (h : IsSmoothNear f x) (e : g =ᶠ[𝓝 x] f) : IsSmoothNear g x := by
  filter_upwards [h, eventually_eventually_nhds.2 e] with y hy ey
  exact hy.congr_of_eventuallyEq ey

theorem isSmoothNear_comp {g : B → C} {f : A → B} {x : A} (hg : IsSmoothNear g (f x)) (hf : IsSmoothNear f x) :
    IsSmoothNear (fun y => g (f y)) x := by
  filter_upwards [hf, (contDiffAt_of_isSmoothNear hf).continuousAt.eventually hg] with y hy gy
  exact gy.comp y hy

theorem exists_isOpen_contDiffOn_of_isSmoothNear {f : A → B} {x : A} (h : IsSmoothNear f x) : ∃ s : Set A, IsOpen s ∧ x ∈ s ∧ ContDiffOn ℝ ∞ f s := by
  obtain ⟨s, hs, so, xs⟩ := _root_.eventually_nhds_iff.1 h
  exact ⟨s, so, xs, fun y hy => (hs y hy).contDiffWithinAt⟩

theorem isSmoothNear_prodMk {f : A → B} {g : A → C} {x : A} (hf : IsSmoothNear f x) (hg : IsSmoothNear g x) :
    IsSmoothNear (fun y => (f y, g y)) x := by
  filter_upwards [hf, hg] with y a b
  exact a.prodMk b

theorem norm_iteratedFDeriv_comp_affine_le (L : A →L[ℝ] B) (c : B) (hL : ‖L‖ ≤ 1) {g : B → C} {x : A} (hg : IsSmoothNear g (L x + c)) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun y => g (L y + c)) x‖ ≤ ‖iteratedFDeriv ℝ j g (L x + c)‖ := by
  set g' : B → C := fun z => g (z + c) with hg'
  have h1 : IsSmoothNear g' (L x) := isSmoothNear_comp (f := fun z => z + c) hg (isSmoothNear_of_contDiff (by fun_prop) _)
  obtain ⟨s, so, xs, hs⟩ := exists_isOpen_contDiffOn_of_isSmoothNear h1
  have h2 := L.iteratedFDerivWithin_comp_right hs so.uniqueDiffOn (so.preimage L.continuous).uniqueDiffOn xs
    (i := j) (by exact_mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen j (so.preimage L.continuous) (show x ∈ L ⁻¹' s from xs),
    iteratedFDerivWithin_of_isOpen j so xs] at h2
  have h3 : iteratedFDeriv ℝ j g' (L x) = iteratedFDeriv ℝ j g (L x + c) :=
    iteratedFDeriv_comp_add_right j c (L x)
  have h4 : (fun y => g (L y + c)) = g' ∘ L := rfl
  rw [h4, h2, h3]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have : ∏ _i : Fin j, ‖L‖ ≤ 1 := by
    rw [Finset.prod_const]; exact pow_le_one₀ (norm_nonneg _) hL
  calc _ ≤ ‖iteratedFDeriv ℝ j g (L x + c)‖ * 1 := by gcongr
    _ = _ := mul_one _

theorem norm_iteratedFDeriv_clm_comp_le (L : B →L[ℝ] C) (hL : ‖L‖ ≤ 1) {f : A → B} {x : A} (hf : IsSmoothNear f x) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun y => L (f y)) x‖ ≤ ‖iteratedFDeriv ℝ j f x‖ := by
  have := L.norm_iteratedFDeriv_comp_left (n := j) (contDiffAt_of_isSmoothNear hf) (by exact_mod_cast le_top)
  refine this.trans ?_
  calc _ ≤ 1 * ‖iteratedFDeriv ℝ j f x‖ := by gcongr
    _ = _ := one_mul _

theorem isSmoothNear_and_norm_iteratedFDeriv_le_of_eventuallyEq_const {f : A → B} {x : A} {c : B} (h : f =ᶠ[𝓝 x] fun _ => c) :
    IsSmoothNear f x ∧ ∀ j, ‖iteratedFDeriv ℝ j f x‖ ≤ ‖c‖ := by
  refine ⟨isSmoothNear_congr (isSmoothNear_of_contDiff contDiff_const x) h, fun j => ?_⟩
  rw [(h.iteratedFDeriv ℝ j).eq_of_nhds]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · rw [iteratedFDeriv_const_of_ne hj.ne']; simp

theorem norm_iteratedFDeriv_add_const_le {f : A → B} {x : A} (hf : IsSmoothNear f x) (c : B) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun y => f y + c) x‖ ≤ ‖iteratedFDeriv ℝ j f x‖ + ‖c‖ := by
  have h := iteratedFDeriv_add_apply (𝕜 := ℝ) (i := j) (f := f) (g := fun _ => c) (x := x)
    ((contDiffAt_of_isSmoothNear hf).of_le (by exact_mod_cast le_top)) contDiffAt_const
  have e : (fun y => f y + c) = f + fun _ => c := rfl
  rw [e, h]
  refine (norm_add_le _ _).trans ?_
  gcongr
  exact (isSmoothNear_and_norm_iteratedFDeriv_le_of_eventuallyEq_const (f := fun _ : A => c) (x := x) EventuallyEq.rfl).2 j

theorem norm_iteratedFDeriv_clm_le (L : A →L[ℝ] B) (hL : ‖L‖ ≤ 1) (x : A) (j : ℕ) : ‖iteratedFDeriv ℝ j L x‖ ≤ max ‖x‖ 1 := by
  rcases j with _ | j
  · simp only [norm_iteratedFDeriv_zero]
    exact ((L.le_opNorm x).trans (by nlinarith [norm_nonneg x])).trans (le_max_left _ _)
  · rw [← norm_iteratedFDeriv_fderiv]
    have e : fderiv ℝ L = fun _ => L := by ext1 y; exact L.fderiv
    rw [e]
    exact (((isSmoothNear_and_norm_iteratedFDeriv_le_of_eventuallyEq_const (f := fun _ : A => L) (x := x) EventuallyEq.rfl).2 j).trans hL).trans (le_max_right _ _)

end MonopoleEquations.ThickCothRegionCharts
