import Mathlib
open scoped ContDiff Topology
open Set Filter MeasureTheory
noncomputable section
namespace MonopoleEquations.LinearizationErrorBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem mem_Icc_of_mem_uIoc {t : ℝ} (ht : t ∈ uIoc (0:ℝ) 1) : t ∈ Icc (0:ℝ) 1 := by
  rw [uIoc_of_le zero_le_one] at ht; exact Ioc_subset_Icc_self ht

theorem hasFDerivAt_intervalIntegral_of_contDiffOn {U : Set E} (hU : IsOpen U) {Q : E × ℝ → F}
    (hQ : ContDiffOn ℝ 1 Q (U ×ˢ univ)) {x : E} (hx : x ∈ U) :
    HasFDerivAt (fun y => ∫ t in (0:ℝ)..1, Q (y, t))
      (∫ t in (0:ℝ)..1, (fderiv ℝ Q (x, t)).comp (ContinuousLinearMap.inl ℝ E ℝ)) x := by
  have hO : IsOpen (U ×ˢ (univ : Set ℝ)) := hU.prod isOpen_univ
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
  have hK : Metric.closedBall x (ε / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  have hcQ : ContinuousOn Q (U ×ˢ univ) := hQ.continuousOn
  have hcD : ContinuousOn (fun p => (fderiv ℝ Q p).comp (ContinuousLinearMap.inl ℝ E ℝ)) (U ×ˢ univ) :=
    ((ContinuousLinearMap.compL ℝ E (E × ℝ) F).flip
      (ContinuousLinearMap.inl ℝ E ℝ)).continuous.comp_continuousOn
      (hQ.continuousOn_fderiv_of_isOpen hO le_rfl)
  have hc : IsCompact (Metric.closedBall x (ε / 2) ×ˢ Icc (0:ℝ) 1) :=
    (isCompact_closedBall x _).prod isCompact_Icc
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuousOn
    (f := fun p : E × ℝ => (fderiv ℝ Q p).comp (ContinuousLinearMap.inl ℝ E ℝ)) (hcD.mono (prod_mono hK (subset_univ _)))
  have hslice : ∀ y ∈ U, Continuous (fun t : ℝ => Q (y, t)) := fun y hy =>
    hcQ.comp_continuous (continuous_const.prodMk continuous_id) (fun t => ⟨hy, mem_univ _⟩)
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := volume)
    (s := Metric.closedBall x (ε / 2)) (bound := fun _ => B) (F := fun y t => Q (y, t))
    (F' := fun y t => (fderiv ℝ Q (y, t)).comp (ContinuousLinearMap.inl ℝ E ℝ))
    (Metric.closedBall_mem_nhds x (by linarith)) ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards [hU.mem_nhds hx] with y hy
    exact (hslice y hy).aestronglyMeasurable
  · exact (hslice x hx).intervalIntegrable _ _
  · exact (hcD.comp_continuous (continuous_const.prodMk continuous_id)
      (fun t => ⟨hx, mem_univ _⟩)).aestronglyMeasurable
  · exact Eventually.of_forall fun t ht y hy => hB (y, t) ⟨hy, mem_Icc_of_mem_uIoc ht⟩
  · exact intervalIntegrable_const
  · refine Eventually.of_forall fun t _ y hy => ?_
    have hm : (y, t) ∈ U ×ˢ (univ : Set ℝ) := ⟨hK hy, mem_univ _⟩
    have hd : HasFDerivAt Q (fderiv ℝ Q (y, t)) (y, t) :=
      ((hQ.differentiableOn one_ne_zero _ hm).differentiableAt (hO.mem_nhds hm)).hasFDerivAt
    exact hd.comp y (hasFDerivAt_prodMk_left y t)

theorem contDiffOn_iteratedFDeriv_of_isOpen {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {s : Set X} (hs : IsOpen s) {f : X → Y}
    (hf : ContDiffOn ℝ ∞ f s) (n : ℕ) : ContDiffOn ℝ ∞ (iteratedFDeriv ℝ n f) s := fun p hp =>
  ((hf.contDiffAt (hs.mem_nhds hp)).iteratedFDeriv_right (i := n) (m := ∞) (by exact_mod_cast le_top)).contDiffWithinAt

def partialIteratedFDerivFst (Q : E × ℝ → F) (n : ℕ) (p : E × ℝ) : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) F :=
  ContinuousMultilinearMap.compContinuousLinearMapL (fun _ => ContinuousLinearMap.inl ℝ E ℝ)
    (iteratedFDeriv ℝ n Q p)

theorem contDiffOn_partialIteratedFDerivFst {U : Set E} (hU : IsOpen U) {Q : E × ℝ → F} (hQ : ContDiffOn ℝ ∞ Q (U ×ˢ univ))
    (n : ℕ) : ContDiffOn ℝ ∞ (partialIteratedFDerivFst Q n) (U ×ˢ univ) := by
  show ContDiffOn ℝ ∞ (⇑(ContinuousMultilinearMap.compContinuousLinearMapL
    (fun _ : Fin n => ContinuousLinearMap.inl ℝ E ℝ)) ∘ iteratedFDeriv ℝ n Q) _
  exact (ContinuousMultilinearMap.compContinuousLinearMapL
    (fun _ : Fin n => ContinuousLinearMap.inl ℝ E ℝ)).contDiff.comp_contDiffOn
    (contDiffOn_iteratedFDeriv_of_isOpen (hU.prod isOpen_univ) hQ n)

theorem partialIteratedFDerivFst_zero (Q : E × ℝ → F) (p : E × ℝ) :
    partialIteratedFDerivFst Q 0 p = (continuousMultilinearCurryFin0 ℝ E F).symm (Q p) := by
  ext v; simp [partialIteratedFDerivFst]

theorem partialIteratedFDerivFst_succ {Q : E × ℝ → F} {n : ℕ} {p : E × ℝ}
    (hd : DifferentiableAt ℝ (iteratedFDeriv ℝ n Q) p) :
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) F).symm
      ((fderiv ℝ (partialIteratedFDerivFst Q n) p).comp (ContinuousLinearMap.inl ℝ E ℝ)) = partialIteratedFDerivFst Q (n + 1) p := by
  have h1 : fderiv ℝ (partialIteratedFDerivFst Q n) p = (ContinuousMultilinearMap.compContinuousLinearMapL
      (fun _ : Fin n => ContinuousLinearMap.inl ℝ E ℝ)).comp (fderiv ℝ (iteratedFDeriv ℝ n Q) p) := by
    show fderiv ℝ (⇑(ContinuousMultilinearMap.compContinuousLinearMapL
      (fun _ : Fin n => ContinuousLinearMap.inl ℝ E ℝ)) ∘ iteratedFDeriv ℝ n Q) p = _
    exact ((ContinuousMultilinearMap.compContinuousLinearMapL
      (fun _ : Fin n => ContinuousLinearMap.inl ℝ E ℝ)).hasFDerivAt.comp p hd.hasFDerivAt).fderiv
  ext v
  rw [h1]
  simp [partialIteratedFDerivFst, iteratedFDeriv_succ_apply_left]
  rfl

theorem iteratedFDeriv_slice_eq_partialIteratedFDerivFst {U : Set E} (hU : IsOpen U) {Q : E × ℝ → F} (hQ : ContDiffOn ℝ ∞ Q (U ×ˢ univ))
    (t : ℝ) (n : ℕ) : ∀ x ∈ U, iteratedFDeriv ℝ n (fun y => Q (y, t)) x = partialIteratedFDerivFst Q n (x, t) := by
  have hO := hU.prod (isOpen_univ : IsOpen (univ : Set ℝ))
  induction n with
  | zero => intro x hx; ext v; simp [partialIteratedFDerivFst]
  | succ n ih =>
    intro x hx
    have hm : (x, t) ∈ U ×ˢ (univ : Set ℝ) := ⟨hx, mem_univ _⟩
    have hev : iteratedFDeriv ℝ n (fun y => Q (y, t)) =ᶠ[𝓝 x] fun y => partialIteratedFDerivFst Q n (y, t) :=
      Filter.eventually_of_mem (hU.mem_nhds hx) ih
    have hdp : HasFDerivAt (partialIteratedFDerivFst Q n) (fderiv ℝ (partialIteratedFDerivFst Q n) (x, t)) (x, t) :=
      (((contDiffOn_partialIteratedFDerivFst hU hQ n).differentiableOn (by simp) _ hm).differentiableAt
        (hO.mem_nhds hm)).hasFDerivAt
    have hdi : DifferentiableAt ℝ (iteratedFDeriv ℝ n Q) (x, t) :=
      (((contDiffOn_iteratedFDeriv_of_isOpen hO hQ n).differentiableOn (by simp) _ hm).differentiableAt (hO.mem_nhds hm))
    have h3 : HasFDerivAt (fun y => partialIteratedFDerivFst Q n (y, t))
        ((fderiv ℝ (partialIteratedFDerivFst Q n) (x, t)).comp (ContinuousLinearMap.inl ℝ E ℝ)) x :=
      HasFDerivAt.comp (g := partialIteratedFDerivFst Q n) (f := fun e : E => (e, t)) x hdp
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) x t)
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, hev.fderiv_eq, h3.fderiv, partialIteratedFDerivFst_succ hdi]

theorem iteratedFDeriv_intervalIntegral_eq_integral_partial {U : Set E} (hU : IsOpen U) {Q : E × ℝ → F} (hQ : ContDiffOn ℝ ∞ Q (U ×ˢ univ))
    (n : ℕ) : ∀ x ∈ U, iteratedFDeriv ℝ n (fun y => ∫ t in (0:ℝ)..1, Q (y, t)) x =
      ∫ t in (0:ℝ)..1, partialIteratedFDerivFst Q n (x, t) := by
  have hO := hU.prod (isOpen_univ : IsOpen (univ : Set ℝ))
  induction n with
  | zero =>
    intro x hx
    simp only [partialIteratedFDerivFst_zero]
    rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    have key : ∀ g : ℝ → F, (continuousMultilinearCurryFin0 ℝ E F).symm (∫ t in (0:ℝ)..1, g t) =
        ∫ t in (0:ℝ)..1, (continuousMultilinearCurryFin0 ℝ E F).symm (g t) := fun g =>
      ((continuousMultilinearCurryFin0 ℝ E F).symm.toLinearIsometry.intervalIntegral_comp_comm g).symm
    exact key _
  | succ n ih =>
    intro x hx
    have hev : iteratedFDeriv ℝ n (fun y => ∫ t in (0:ℝ)..1, Q (y, t)) =ᶠ[𝓝 x]
        fun y => ∫ t in (0:ℝ)..1, partialIteratedFDerivFst Q n (y, t) :=
      Filter.eventually_of_mem (hU.mem_nhds hx) ih
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, hev.fderiv_eq,
      (hasFDerivAt_intervalIntegral_of_contDiffOn hU ((contDiffOn_partialIteratedFDerivFst hU hQ n).of_le (by simp)) hx).fderiv]
    have key : ∀ g : ℝ → (E →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin n => E) F),
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) F).symm
          (∫ t in (0:ℝ)..1, g t) =
        ∫ t in (0:ℝ)..1, (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) F).symm (g t) :=
      fun g => ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) F).symm.toLinearIsometry.intervalIntegral_comp_comm g).symm
    rw [key]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have hm : (x, t) ∈ U ×ˢ (univ : Set ℝ) := ⟨hx, mem_univ _⟩
    exact partialIteratedFDerivFst_succ (((contDiffOn_iteratedFDeriv_of_isOpen hO hQ n).differentiableOn (by simp) _ hm).differentiableAt
      (hO.mem_nhds hm))

theorem contDiffOn_intervalIntegral_param {U : Set E} (hU : IsOpen U) {Q : E × ℝ → F} (hQ : ContDiffOn ℝ ∞ Q (U ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun y => ∫ t in (0:ℝ)..1, Q (y, t)) U := by
  have hd : ∀ n : ℕ, ∀ x ∈ U, DifferentiableAt ℝ (fun y => ∫ t in (0:ℝ)..1, partialIteratedFDerivFst Q n (y, t)) x :=
    fun n x hx => (hasFDerivAt_intervalIntegral_of_contDiffOn hU ((contDiffOn_partialIteratedFDerivFst hU hQ n).of_le (by simp)) hx).differentiableAt
  have heq : ∀ n : ℕ, EqOn (iteratedFDerivWithin ℝ n (fun y => ∫ t in (0:ℝ)..1, Q (y, t)) U)
      (fun y => ∫ t in (0:ℝ)..1, partialIteratedFDerivFst Q n (y, t)) U := fun n x hx => by
    rw [iteratedFDerivWithin_of_isOpen n hU hx, iteratedFDeriv_intervalIntegral_eq_integral_partial hU hQ n x hx]
  refine contDiffOn_of_continuousOn_differentiableOn (fun m _ => ?_) (fun m _ => ?_)
  · exact ContinuousOn.congr (fun x hx => (hd m x hx).continuousAt.continuousWithinAt) (heq m)
  · exact DifferentiableOn.congr (fun x hx => (hd m x hx).differentiableWithinAt) (heq m)

theorem norm_iteratedFDeriv_intervalIntegral_le {U : Set E} (hU : IsOpen U) {Q : E × ℝ → F} (hQ : ContDiffOn ℝ ∞ Q (U ×ˢ univ))
    (n : ℕ) {x : E} (hx : x ∈ U) {B : ℝ}
    (hB : ∀ t ∈ Icc (0:ℝ) 1, ‖iteratedFDeriv ℝ n (fun y => Q (y, t)) x‖ ≤ B) :
    ‖iteratedFDeriv ℝ n (fun y => ∫ t in (0:ℝ)..1, Q (y, t)) x‖ ≤ B := by
  rw [iteratedFDeriv_intervalIntegral_eq_integral_partial hU hQ n x hx]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := B)
    (f := fun t => partialIteratedFDerivFst Q n (x, t)) (fun t ht => by
      rw [← iteratedFDeriv_slice_eq_partialIteratedFDerivFst hU hQ t n x hx]; exact hB t (mem_Icc_of_mem_uIoc ht))
  simpa using this

end MonopoleEquations.LinearizationErrorBounds
