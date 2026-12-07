import MonopoleEquations.NeckSplicingLimits.LocalControlHypotheses
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace LinearJetEstimates

section
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem covariantDerivAlong_zero (e : Frame) (i : Fin 4) (u : RealFourSpace → W) : covariantDerivAlong e (0 : Connection W) i u = e.directionalDeriv i u := by
  funext x; simp [covariantDerivAlong]

theorem iteratedCovariantDerivAlong_zero_const_zero (e : Frame) (I : List (Fin 4)) :
    iteratedCovariantDerivAlong e (0 : Connection W) I (fun _ => (0 : W)) = fun _ => 0 := by
  induction I with
  | nil => rfl
  | cons i I ih =>
    simp only [iteratedCovariantDerivAlong, ih, covariantDerivAlong_zero]
    funext x; simp [Frame.directionalDeriv]

theorem curvature_zero (e : Frame) (x : RealFourSpace) (i j : Fin 4) : curvature e (0 : Connection W) x i j = 0 := by
  simp [curvature, Frame.directionalDeriv]

theorem uniformContDiffBound_zero {ι : Type} (l : Filter ι) (S : ι → Set RealFourSpace) (hS : ∀ᶠ n in l, IsOpen (S n)) (k : ℕ) :
    UniformContDiffBound l S k (fun _ => (0 : Connection W)) := by
  refine ⟨0, hS.mono fun n hn => ⟨hn, contDiffOn_const, fun j _ y _ => ?_⟩⟩
  have : iteratedFDeriv ℝ j (0 : Connection W) = 0 := iteratedFDeriv_fun_zero
  rw [this]
  simp
end

theorem isOpen_of_uniformlyBoundedFrames {ι : Type} {l : Filter ι} {S : ι → Set RealFourSpace} {e : ι → Frame}
    (hF : UniformlyBoundedFrames l S e) : ∀ᶠ n in l, IsOpen (S n) := by
  obtain ⟨K, hK⟩ := hF 0
  exact hK.mono fun n hn => hn.1.isOpen

theorem uniformContDiffBound_of_iteratedFDeriv_le {ι X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (S : ι → Set RealFourSpace)
    (f : ι → RealFourSpace → X) (K : ℕ → ℝ) (hS : ∀ n, IsOpen (S n)) (hf : ∀ n, ContDiffOn ℝ ∞ (f n) (S n))
    (hb : ∀ n k, ∀ x ∈ S n, ‖iteratedFDeriv ℝ k (f n) x‖ ≤ K k) (k : ℕ) : UniformContDiffBound ⊤ S k f := by
  refine ⟨∑ j ∈ Finset.range (k + 1), |K j|, ?_⟩
  rw [Filter.eventually_top]
  intro n
  refine ⟨hS n, hf n, fun j hj y hy => ?_⟩
  calc _ ≤ K j := hb n j y hy
    _ ≤ |K j| := le_abs_self _
    _ ≤ _ := Finset.single_le_sum (f := fun j => |K j|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 (by omega))

theorem exists_norm_iteratedCovariantDerivAlong_zero_le (hc : CovariantCoordinateBounds) {ι X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {S : ι → Set RealFourSpace} {e : ι → Frame} (hF : UniformlyBoundedFrames ⊤ S e) (s : ι → RealFourSpace → X)
    (hs : ∀ k, UniformContDiffBound ⊤ S k s) (I : List (Fin 4)) :
    ∃ C : ℝ, ∀ n, ∀ x ∈ S n, ‖iteratedCovariantDerivAlong (e n) (0 : Connection X) I (s n) x‖ ≤ C := by
  have h := hc ι X ⊤ S e hF
  obtain ⟨C, hC⟩ := h.2.2 0 I (fun _ => (0 : Connection X)) s (uniformContDiffBound_zero _ _ (isOpen_of_uniformlyBoundedFrames hF) _) (hs _)
  rw [Filter.eventually_top] at hC
  exact ⟨C, fun n x hx => by simpa using (hC n).2.2 0 le_rfl x hx⟩

theorem exists_le_of_forall_exists_le {ι A : Type} [Finite A] (S : ι → Set RealFourSpace) (g : List (Fin 4) → A → ι → RealFourSpace → ℝ)
    (hg : ∀ I a, ∃ C, ∀ n, ∀ x ∈ S n, g I a n x ≤ C) (d : ℕ) :
    ∃ C, ∀ n, ∀ I : List (Fin 4), I.length ≤ d → ∀ a, ∀ x ∈ S n, g I a n x ≤ C := by
  choose C hC using fun p : List (Fin 4) × A => hg p.1 p.2
  have hT : {p : List (Fin 4) × A | p.1.length ≤ d}.Finite :=
    ((List.finite_length_le (Fin 4) d).prod (Set.finite_univ (α := A))).subset
      fun p hp => ⟨hp, trivial⟩
  obtain ⟨M, hM⟩ := (hT.image C).bddAbove
  exact ⟨M, fun n I hI a x hx => (hC (I, a) n x hx).trans (hM ⟨(I, a), hI, rfl⟩)⟩

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
  [InnerProductSpace ℝ W'] [CompleteSpace W] [CompleteSpace W']

theorem isAnticommutingSymbol_adjoint_add (γ : Fin 4 → W →L[ℝ] W') (hγ : IsAnticommutingSymbol γ) (i j : Fin 4) (v : W) :
    ContinuousLinearMap.adjoint (γ i) (γ j v) + ContinuousLinearMap.adjoint (γ j) (γ i v) =
      if i = j then (2 : ℝ) • v else 0 := by
  refine ext_inner_right ℝ fun w => ?_
  rw [inner_add_left, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_left]
  have := hγ.inner_add_inner_swap_eq j i v w
  by_cases h : i = j
  · subst h; simp only [if_true] at this ⊢; rw [this, real_inner_smul_left]
  · have h' : ¬ j = i := fun h'' => h h''.symm
    simp only [h, h', if_false] at this ⊢; rw [this, inner_zero_left]
end

theorem sum_diag_eq_sum_comp_add_half_sum {W W' : Type} [AddCommGroup W] [Module ℝ W] [AddCommGroup W'] [Module ℝ W']
    (γ : Fin 4 → W →ₗ[ℝ] W') (γs : Fin 4 → W' →ₗ[ℝ] W)
    (hγ : ∀ i j v, γs i (γ j v) + γs j (γ i v) = if i = j then (2 : ℝ) • v else 0)
    (T cm : Fin 4 → Fin 4 → W) (hT : ∀ j i, T j i = T i j + cm j i) :
    ∑ j, T j j = ∑ j, ∑ i, γs j (γ i (T j i)) + (1 / 2 : ℝ) • ∑ j, ∑ i, γs i (γ j (cm j i)) := by
  set S := ∑ j, ∑ i, γs j (γ i (T j i))
  set Y := ∑ j, ∑ i, γs i (γ j (cm j i))
  set X := ∑ j, ∑ i, γs i (γ j (T j i))
  have h1 : S = ∑ j, ∑ i, γs i (γ j (T i j)) := Finset.sum_comm
  have h2 : ∑ j, ∑ i, γs i (γ j (T i j)) = X - Y := by
    simp only [X, Y, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [← map_sub, ← map_sub, hT j i]; congr 2; abel
  have h3 : S + X = (2 : ℝ) • ∑ j, T j j := by
    simp only [S, X, ← Finset.sum_add_distrib, hγ, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp
  calc ∑ j, T j j = (1 / 2 : ℝ) • ((2 : ℝ) • ∑ j, T j j) := by rw [smul_smul]; norm_num
    _ = (1 / 2 : ℝ) • (S + (S + Y)) := by
      have hX : X = S + Y := by rw [h1, h2]; abel
      rw [← h3, hX]
    _ = S + (1 / 2 : ℝ) • Y := by module

end LinearJetEstimates
end MonopoleEquations
