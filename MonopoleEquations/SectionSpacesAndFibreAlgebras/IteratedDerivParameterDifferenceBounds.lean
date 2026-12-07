import Mathlib
open scoped ContDiff Topology
open Set Filter
noncomputable section
namespace MonopoleEquations.SmoothConvergenceNorms

variable {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem iteratedFDeriv_sub_of_contDiffOn {f g : E → W} {U : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hg : ContDiffOn ℝ ∞ g U) {y : E} (hy : y ∈ U) (j : ℕ) :
    iteratedFDeriv ℝ j (f - g) y = iteratedFDeriv ℝ j f y - iteratedFDeriv ℝ j g y := by
  rw [← iteratedFDerivWithin_of_isOpen j hU hy, ← iteratedFDerivWithin_of_isOpen j hU hy,
    ← iteratedFDerivWithin_of_isOpen j hU hy]
  exact iteratedFDerivWithin_sub_apply ((hf y hy).of_le (by exact_mod_cast le_top))
    ((hg y hy).of_le (by exact_mod_cast le_top)) hU.uniqueDiffOn hy

theorem contDiffOn_comp_prodMk {F : ℝ × E → W} {U : Set E} (hF : ContDiffOn ℝ ∞ F (univ ×ˢ U)) (t : ℝ) :
    ContDiffOn ℝ ∞ (fun y => F (t, y)) U :=
  hF.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hy => ⟨mem_univ _, hy⟩)

theorem iteratedFDeriv_comp_prodMk {F : ℝ × E → W} {U : Set E} (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F (univ ×ˢ U))
    (t : ℝ) {x : E} (hx : x ∈ U) (j : ℕ) :
    iteratedFDeriv ℝ j (fun y => F (t, y)) x =
      (iteratedFDeriv ℝ j F (t, x)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inr ℝ ℝ E) := by
  have hO : IsOpen (univ ×ˢ U : Set (ℝ × E)) := isOpen_univ.prod hU
  set f' : ℝ × E → W := fun p => F (p + (t, (0 : E))) with hf'
  have hf'c : ContDiffOn ℝ ∞ f' (univ ×ˢ U) := by
    refine hF.comp (contDiff_id.add contDiff_const).contDiffOn ?_
    intro p hp
    simp only [mem_prod, mem_univ, true_and] at hp ⊢
    simpa using hp
  have hpre : (ContinuousLinearMap.inr ℝ ℝ E) ⁻¹' (univ ×ˢ U) = U := by ext y; simp
  have key := ContinuousLinearMap.iteratedFDerivWithin_comp_right (ContinuousLinearMap.inr ℝ ℝ E)
    hf'c hO.uniqueDiffOn (by rw [hpre]; exact hU.uniqueDiffOn) (x := x) (by simpa using hx) (i := j)
    (by exact_mod_cast le_top)
  rw [hpre] at key
  have e1 : (fun y => F (t, y)) = f' ∘ (ContinuousLinearMap.inr ℝ ℝ E) := by
    funext y; simp [hf']
  rw [e1, ← iteratedFDerivWithin_of_isOpen j hU hx, key,
    iteratedFDerivWithin_of_isOpen j hO (by simpa using hx)]
  congr 1
  rw [hf', iteratedFDeriv_comp_add_right]
  simp

theorem exists_norm_iteratedFDeriv_sub_le_mul_abs {F : ℝ × E → W} {U : Set E} (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F (univ ×ˢ U))
    {L : Set E} (hL : IsCompact L) (hLU : L ⊆ U) (T : ℝ) (j : ℕ) :
    ∃ M, 0 ≤ M ∧ ∀ t ∈ Icc (-T) T, ∀ t' ∈ Icc (-T) T, ∀ x ∈ L,
      ‖iteratedFDeriv ℝ j F (t, x) - iteratedFDeriv ℝ j F (t', x)‖ ≤ M * |t - t'| := by
  have hO : IsOpen (univ ×ˢ U : Set (ℝ × E)) := isOpen_univ.prod hU
  have hK : IsCompact (Icc (-T) T ×ˢ L) := isCompact_Icc.prod hL
  have hKO : Icc (-T) T ×ˢ L ⊆ univ ×ˢ U := prod_mono (subset_univ _) hLU
  have hc : ContinuousOn (iteratedFDeriv ℝ (j + 1) F) (univ ×ˢ U) :=
    (hF.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) hO.uniqueDiffOn).congr
      (fun p hp => (iteratedFDerivWithin_of_isOpen (j + 1) hO hp).symm)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hc.mono hKO)
  have hd : ∀ p ∈ univ ×ˢ U, DifferentiableAt ℝ (iteratedFDeriv ℝ j F) p := by
    intro p hp
    have h1 := (hF.differentiableOn_iteratedFDerivWithin (m := j)
      (by exact_mod_cast ENat.natCast_lt_top j) hO.uniqueDiffOn) p hp
    have h2 := h1.differentiableAt (hO.mem_nhds hp)
    exact h2.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hO.mem_nhds hp)
      (fun q hq => (iteratedFDerivWithin_of_isOpen j hO hq).symm))
  refine ⟨max M 0, le_max_right _ _, fun t ht t' ht' x hx => ?_⟩
  have hs : Convex ℝ (Icc (-T) T ×ˢ ({x} : Set E)) := (convex_Icc _ _).prod (convex_singleton x)
  have hsK : Icc (-T) T ×ˢ ({x} : Set E) ⊆ Icc (-T) T ×ˢ L :=
    prod_mono le_rfl (singleton_subset_iff.2 hx)
  have := hs.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := iteratedFDeriv ℝ j F)
    (f' := fderiv ℝ (iteratedFDeriv ℝ j F)) (C := max M 0)
    (fun p hp => (hd p (hKO (hsK hp))).hasFDerivAt.hasFDerivWithinAt)
    (fun p hp => by rw [norm_fderiv_iteratedFDeriv]; exact (hM p (hsK hp)).trans (le_max_left _ _))
    (x := (t', x)) (y := (t, x)) ⟨ht', rfl⟩ ⟨ht, rfl⟩
  refine this.trans (le_of_eq ?_)
  congr 1
  simp [Prod.norm_def]

theorem exists_norm_iteratedFDeriv_slice_sub_le_mul_abs {F : ℝ × E → W} {U : Set E} (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F (univ ×ˢ U))
    {L : Set E} (hL : IsCompact L) (hLU : L ⊆ U) (T : ℝ) (k : ℕ) :
    ∃ M, 0 ≤ M ∧ ∀ t ∈ Icc (-T) T, ∀ t' ∈ Icc (-T) T, ∀ x ∈ L, ∀ j ≤ k,
      ‖iteratedFDeriv ℝ j (fun y => F (t, y)) x - iteratedFDeriv ℝ j (fun y => F (t', y)) x‖
        ≤ M * |t - t'| := by
  choose M hM0 hM using fun j => exists_norm_iteratedFDeriv_sub_le_mul_abs hU hF hL hLU T j
  refine ⟨∑ j ∈ Finset.range (k + 1), M j, Finset.sum_nonneg (fun j _ => hM0 j),
    fun t ht t' ht' x hx j hj => ?_⟩
  rw [iteratedFDeriv_comp_prodMk hU hF t (hLU hx), iteratedFDeriv_comp_prodMk hU hF t' (hLU hx)]
  have hle : M j ≤ ∑ j ∈ Finset.range (k + 1), M j :=
    Finset.single_le_sum (fun i _ => hM0 i) (Finset.mem_range.2 (by omega))
  calc _ = ‖(iteratedFDeriv ℝ j F (t, x) - iteratedFDeriv ℝ j F (t', x)).compContinuousLinearMap
          (fun _ => ContinuousLinearMap.inr ℝ ℝ E)‖ := by
          congr 1
    _ ≤ ‖iteratedFDeriv ℝ j F (t, x) - iteratedFDeriv ℝ j F (t', x)‖ *
          ∏ _i : Fin j, ‖ContinuousLinearMap.inr ℝ ℝ E‖ :=
          ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ ‖iteratedFDeriv ℝ j F (t, x) - iteratedFDeriv ℝ j F (t', x)‖ * 1 := by
          gcongr
          exact Finset.prod_le_one (fun _ _ => norm_nonneg _)
            (fun _ _ => ContinuousLinearMap.norm_inr_le_one ℝ ℝ E)
    _ ≤ M j * |t - t'| * 1 := by gcongr; exact hM j t ht t' ht' x hx
    _ ≤ _ := by rw [mul_one]; gcongr

end MonopoleEquations.SmoothConvergenceNorms
