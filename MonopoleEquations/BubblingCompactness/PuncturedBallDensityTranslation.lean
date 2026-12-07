import MonopoleEquations.BubblingCompactness.JetDensityInequalities
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace PuncturedBallDensityBounds

theorem frameBoundedOn_mono {e : Frame} {S S' : Set RealFourSpace} {k k' : ℕ} {K : ℝ} (h : FrameBoundedOn e S k K)
    (hS : S' ⊆ S) (hk : k' ≤ k) : FrameBoundedOn e S' k' K :=
  fun y hy => ⟨(h y (hS hy)).1, fun j hj => (h y (hS hy)).2 j (hj.trans hk)⟩

theorem isSmoothOn_mono {e : Frame} {U U' : Set RealFourSpace} (h : e.IsSmoothOn U) (hU' : IsOpen U')
    (hs : U' ⊆ U) : e.IsSmoothOn U' :=
  ⟨hU', h.contDiffOn.mono hs, fun x hx => h.isInvertible x (hs hx)⟩

theorem max_pow_le_pow_add_pow (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    (max a b) ^ n ≤ a ^ n + b ^ n := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]; have := pow_nonneg ha n; linarith
  · rw [max_eq_left h]; have := pow_nonneg hb n; linarith

def nthRoot (n : ℕ) (f : ℝ) : ℝ := f ^ ((n : ℝ)⁻¹)

theorem nthRoot_nonneg (n : ℕ) {f : ℝ} (hf : 0 ≤ f) : 0 ≤ nthRoot n f := Real.rpow_nonneg hf _

theorem nthRoot_pow (n : ℕ) (hn : n ≠ 0) {f : ℝ} (hf : 0 ≤ f) : nthRoot n f ^ n = f :=
  Real.rpow_inv_natCast_pow hf hn

theorem exists_frameBoundedOn_closedBall (e : Frame) (R ρ : ℝ) (he : e.IsSmoothOn (ball 0 R)) (hρ : ρ < R) (k : ℕ) :
    ∃ K, FrameBoundedOn e (closedBall 0 ρ) k K := by
  have hK : IsCompact (closedBall (0 : RealFourSpace) ρ) := isCompact_closedBall 0 ρ
  have hsub : closedBall (0 : RealFourSpace) ρ ⊆ ball 0 R := closedBall_subset_ball hρ
  have hco : ContinuousOn e.coframe (ball 0 R) := by
    intro x hx
    obtain ⟨M, hM⟩ := he.isInvertible x hx
    have h1 : ContinuousAt ContinuousLinearMap.inverse (e x) :=
      hM ▸ (contDiffAt_map_inverse (n := 0) M).continuousAt
    have h2 : ContinuousAt e x := he.contDiffOn.continuousOn.continuousAt (isOpen_ball.mem_nhds hx)
    exact (h1.comp h2).continuousWithinAt
  obtain ⟨C0, hC0⟩ := hK.exists_bound_of_continuousOn (hco.mono hsub)
  have hd : ∀ j : ℕ, ∃ C, ∀ x ∈ closedBall (0 : RealFourSpace) ρ, ‖iteratedFDeriv ℝ j e x‖ ≤ C := by
    intro j
    have hc : ContinuousOn (iteratedFDeriv ℝ j e) (ball 0 R) :=
      (he.contDiffOn.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top)
        isOpen_ball.uniqueDiffOn).congr fun x hx =>
          (iteratedFDerivWithin_of_isOpen j isOpen_ball hx).symm
    exact hK.exists_bound_of_continuousOn (hc.mono hsub)
  have hall : ∀ k : ℕ, ∃ C, ∀ j ≤ k, ∀ x ∈ closedBall (0 : RealFourSpace) ρ,
      ‖iteratedFDeriv ℝ j e x‖ ≤ C := by
    intro k
    induction k with
    | zero =>
      obtain ⟨C, hC⟩ := hd 0
      exact ⟨C, fun j hj x hx => by rw [Nat.le_zero.1 hj]; exact hC x hx⟩
    | succ k ih =>
      obtain ⟨C, hC⟩ := ih
      obtain ⟨C', hC'⟩ := hd (k + 1)
      refine ⟨max C C', fun j hj x hx => ?_⟩
      rcases Nat.le_succ_iff.1 hj with h | h
      · exact (hC j h x hx).trans (le_max_left _ _)
      · subst h; exact (hC' x hx).trans (le_max_right _ _)
  obtain ⟨C, hC⟩ := hall k
  exact ⟨max C0 C, fun x hx => ⟨(hC0 x hx).trans (le_max_left _ _),
    fun j hj => (hC j hj x hx).trans (le_max_right _ _)⟩⟩

def translateFrame (z : RealFourSpace) (e : Frame) : Frame := fun y => e (y + z)

theorem directionalDeriv_translateFrame_apply (z : RealFourSpace) (e : Frame) (i : Fin 4) (f : RealFourSpace → ℝ) (y : RealFourSpace) :
    (translateFrame z e).directionalDeriv i (fun y => f (y + z)) y = e.directionalDeriv i f (y + z) := by
  simp only [Frame.directionalDeriv, Frame.basisVector, translateFrame]
  rw [fderiv_comp_add_right]

theorem directionalDeriv_translateFrame (z : RealFourSpace) (e : Frame) (i : Fin 4) (f : RealFourSpace → ℝ) :
    (translateFrame z e).directionalDeriv i (fun y => f (y + z)) = fun y => e.directionalDeriv i f (y + z) :=
  funext fun y => directionalDeriv_translateFrame_apply z e i f y

theorem frameSumSecondDeriv_translateFrame (z : RealFourSpace) (e : Frame) (f : RealFourSpace → ℝ) (y : RealFourSpace) :
    frameSumSecondDeriv (translateFrame z e) (fun y => f (y + z)) y = frameSumSecondDeriv e f (y + z) := by
  unfold frameSumSecondDeriv
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [directionalDeriv_translateFrame, directionalDeriv_translateFrame_apply]

theorem frameGradientSq_translateFrame (z : RealFourSpace) (e : Frame) (f : RealFourSpace → ℝ) (y : RealFourSpace) :
    frameGradientSq (translateFrame z e) (fun y => f (y + z)) y = frameGradientSq e f (y + z) := by
  unfold frameGradientSq
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [directionalDeriv_translateFrame_apply]

theorem isSmoothOn_translateFrame (z : RealFourSpace) (e : Frame) (S : Set RealFourSpace) (he : e.IsSmoothOn S) :
    (translateFrame z e).IsSmoothOn ((fun y => y + z) ⁻¹' S) :=
  ⟨he.isOpen.preimage (continuous_add_const z),
    he.contDiffOn.comp (contDiff_id.add contDiff_const).contDiffOn (fun _ hy => hy),
    fun _ hx => he.isInvertible _ hx⟩

theorem jetDensityInequalities_translateFrame (C : ℕ → ℝ → ℝ) (N : ℕ) (z : RealFourSpace) (e : Frame) (S : Set RealFourSpace) (κ : ℝ)
    (j : ℕ → RealFourSpace → ℝ) (h : JetDensityInequalities C N e S κ j) :
    JetDensityInequalities C N (translateFrame z e) ((fun y => y + z) ⁻¹' S) κ (fun k y => j k (y + z)) where
  frame_isSmoothOn := isSmoothOn_translateFrame z e S h.frame_isSmoothOn
  scale_nonneg := h.scale_nonneg
  contDiffOn := fun k => (h.contDiffOn k).comp (contDiff_id.add contDiff_const).contDiffOn (fun _ hy => hy)
  nonneg := fun k x hx => h.nonneg k _ hx
  frameGradientSq_le := fun k hk x hx => by rw [frameGradientSq_translateFrame]; exact h.frameGradientSq_le k hk _ hx
  le_frameSumSecondDeriv := fun k hk ε hε x hx t ht hi => by rw [frameSumSecondDeriv_translateFrame]; exact h.le_frameSumSecondDeriv k hk ε hε _ hx t ht hi

theorem preimage_add_ball_diff_singleton (z : RealFourSpace) (R : ℝ) :
    (fun y => y + z) ⁻¹' (ball z R \ {z}) = ball (0 : RealFourSpace) R \ {0} := by
  ext y
  simp [dist_eq_norm]

end PuncturedBallDensityBounds
end MonopoleEquations
