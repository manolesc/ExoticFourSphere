import MonopoleEquations.ThinTubeGluing.ModelSolutionData
import MonopoleEquations.ThinTubeGluing.IteratedDerivIntervalIntegral
import MonopoleEquations.ThinTubeGluing.IteratedDerivCompositionBound
open scoped ContDiff Topology
open Set Filter
noncomputable section
namespace MonopoleEquations
namespace LinearizationErrorBounds
open DeckPeriodicTubeSolutions

variable {W W' : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup W'] [NormedSpace ℝ W']

def restrictBilinToSnd : (RealFourSpace × W →L[ℝ] RealFourSpace × W →L[ℝ] W') →L[ℝ] (W →L[ℝ] W →L[ℝ] W') :=
  (ContinuousLinearMap.compL ℝ W (RealFourSpace × W →L[ℝ] W') (W →L[ℝ] W')
    ((ContinuousLinearMap.compL ℝ W (RealFourSpace × W) W').flip (ContinuousLinearMap.inr ℝ RealFourSpace W))).comp
  ((ContinuousLinearMap.compL ℝ W (RealFourSpace × W) (RealFourSpace × W →L[ℝ] W')).flip (ContinuousLinearMap.inr ℝ RealFourSpace W))

theorem restrictBilinToSnd_apply (T : RealFourSpace × W →L[ℝ] RealFourSpace × W →L[ℝ] W') (u v : W) :
    restrictBilinToSnd T u v = T (0, u) (0, v) := by
  simp [restrictBilinToSnd]

theorem norm_iteratedFDeriv_id_le_one {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (s : ℕ) (hs : 1 ≤ s)
    (x : X) : ‖iteratedFDeriv ℝ s (fun y : X => y) x‖ ≤ 1 := by
  obtain ⟨r, rfl⟩ : ∃ r, s = r + 1 := ⟨s - 1, by omega⟩
  rw [← norm_iteratedFDeriv_fderiv,
    show (fderiv ℝ fun y : X => y) = fun _ => ContinuousLinearMap.id ℝ X from funext fun z => fderiv_id]
  rcases Nat.eq_zero_or_pos r with h | h
  · subst h; rw [norm_iteratedFDeriv_zero]; exact ContinuousLinearMap.norm_id_le
  · rw [iteratedFDeriv_const_of_ne (by omega)]; simp

theorem norm_iteratedFDeriv_continuousLinearMap_le {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : X →L[ℝ] Y) (s : ℕ) (hs : 1 ≤ s) (x : X) :
    ‖iteratedFDeriv ℝ s L x‖ ≤ ‖L‖ := by
  have h := L.norm_iteratedFDeriv_comp_left (f := fun y : X => y) (x := x) (N := ∞) (n := s)
    contDiffAt_id (by exact_mod_cast le_top)
  have h2 := norm_iteratedFDeriv_id_le_one s hs x
  calc ‖iteratedFDeriv ℝ s L x‖ = ‖iteratedFDeriv ℝ s (⇑L ∘ fun y : X => y) x‖ := rfl
    _ ≤ ‖L‖ * ‖iteratedFDeriv ℝ s (fun y : X => y) x‖ := h
    _ ≤ ‖L‖ * 1 := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ = ‖L‖ := mul_one _

theorem norm_iteratedFDeriv_prodMk_add_smul_le {U : Set RealFourSpace} (hU : IsOpen U) {Φ φ : RealFourSpace → W} (hΦ : ContDiffOn ℝ ∞ Φ U)
    (hφ : ContDiffOn ℝ ∞ φ U) {x : RealFourSpace} (hx : x ∈ U) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (s : ℕ)
    (hs : 1 ≤ s) :
    ‖iteratedFDeriv ℝ s (fun y => (y, Φ y + t • φ y)) x‖ ≤
      ‖ContinuousLinearMap.inl ℝ RealFourSpace W‖ + ‖ContinuousLinearMap.inr ℝ RealFourSpace W‖ *
        (‖iteratedFDeriv ℝ s Φ x‖ + ‖iteratedFDeriv ℝ s φ x‖) := by
  have hΦa : ContDiffAt ℝ s Φ x := (hΦ.contDiffAt (hU.mem_nhds hx)).of_le (by exact_mod_cast le_top)
  have hφa : ContDiffAt ℝ s φ x := (hφ.contDiffAt (hU.mem_nhds hx)).of_le (by exact_mod_cast le_top)
  have hψa : ContDiffAt ℝ s (Φ + t • φ) x := hΦa.add (hφa.const_smul t)
  have heq : (fun y => (y, Φ y + t • φ y)) =
      ⇑(ContinuousLinearMap.inl ℝ RealFourSpace W) + ⇑(ContinuousLinearMap.inr ℝ RealFourSpace W) ∘ (Φ + t • φ) := by
    funext y; simp
  rw [heq, iteratedFDeriv_add_apply (ContinuousLinearMap.inl ℝ RealFourSpace W).contDiff.contDiffAt
    ((ContinuousLinearMap.inr ℝ RealFourSpace W).contDiff.contDiffAt.comp x hψa)]
  refine (norm_add_le _ _).trans (add_le_add (norm_iteratedFDeriv_continuousLinearMap_le _ s hs x) ?_)
  refine ((ContinuousLinearMap.inr ℝ RealFourSpace W).norm_iteratedFDeriv_comp_left hψa le_rfl).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [iteratedFDeriv_add_apply (g := t • φ) hΦa (hφa.const_smul t), iteratedFDeriv_const_smul_apply hφa]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
  exact mul_le_of_le_one_left (norm_nonneg _) ht.2

theorem linearizationError_eq_integral_fderiv_fderiv [CompleteSpace W'] {U : Set RealFourSpace} (hU : IsOpen U) {N : RealFourSpace → W → W'} {Φ φ : RealFourSpace → W}
    (hN : ContDiffOn ℝ ∞ (fun p : RealFourSpace × W => N p.1 p.2) (U ×ˢ univ)) {x : RealFourSpace} (hx : x ∈ U) :
    linearizationError N Φ φ x = ∫ t in (0:ℝ)..1, (1 - t) • fderiv ℝ (fderiv ℝ (fun p : RealFourSpace × W => N p.1 p.2))
        (x, Φ x + t • φ x) ((0:RealFourSpace), φ x) ((0:RealFourSpace), φ x) := by
  have hO : IsOpen (U ×ˢ (univ : Set W)) := hU.prod isOpen_univ
  have hat : ∀ w : W, ContDiffAt ℝ ∞ (fun p : RealFourSpace × W => N p.1 p.2) (x, w) := fun w =>
    hN.contDiffAt (hO.mem_nhds ⟨hx, mem_univ _⟩)
  have e2 : ∀ t : ℝ, (x, Φ x) + t • ((0:RealFourSpace), φ x) = (x, Φ x + t • φ x) := fun t => by simp
  have hT := map_add_eq_sum_add_integral_iteratedFDeriv (n := 1)
    (f := fun p : RealFourSpace × W => N p.1 p.2) (x := (x, Φ x)) (y := ((0:RealFourSpace), φ x))
    (fun t _ => by rw [e2]; exact (hat _).of_le (WithTop.coe_le_coe.2 le_top))
  have hd : fderiv ℝ (N x) (Φ x) (φ x) =
      fderiv ℝ (fun p : RealFourSpace × W => N p.1 p.2) (x, Φ x) ((0:RealFourSpace), φ x) := by
    have h1 : HasFDerivAt (N x) ((fderiv ℝ (fun p : RealFourSpace × W => N p.1 p.2) (x, Φ x)).comp
        (ContinuousLinearMap.inr ℝ RealFourSpace W)) (Φ x) :=
      HasFDerivAt.comp (g := fun p : RealFourSpace × W => N p.1 p.2) (f := fun w : W => (x, w)) (Φ x)
        ((hat (Φ x)).differentiableAt (by simp)).hasFDerivAt (hasFDerivAt_prodMk_right x (Φ x))
    rw [h1.fderiv]; rfl
  simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, Nat.factorial_zero,
    Nat.factorial_one, Nat.cast_one, inv_one, one_smul, iteratedFDeriv_zero_apply,
    iteratedFDeriv_one_apply, pow_one, Nat.reduceAdd, iteratedFDeriv_two_apply, e2] at hT
  have e1 : (x, Φ x) + ((0:RealFourSpace), φ x) = (x, Φ x + φ x) := by simp
  rw [e1] at hT
  unfold linearizationError
  rw [hd]
  have hT' : N x (Φ x + φ x) = N x (Φ x) +
      fderiv ℝ (fun p : RealFourSpace × W => N p.1 p.2) (x, Φ x) ((0:RealFourSpace), φ x) +
      ∫ t in (0:ℝ)..1, (1 - t) • fderiv ℝ (fderiv ℝ (fun p : RealFourSpace × W => N p.1 p.2))
        (x, Φ x + t • φ x) ((0:RealFourSpace), φ x) ((0:RealFourSpace), φ x) := hT
  rw [hT']; abel

end LinearizationErrorBounds
end MonopoleEquations
