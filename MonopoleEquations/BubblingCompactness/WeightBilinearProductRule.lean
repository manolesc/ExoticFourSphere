import MonopoleEquations.BubblingCompactness.ScaleWeightedJetBounds
open scoped ContDiff Topology
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace IteratedCovariantDerivProductBound

section
variable {W W₁ W₂ : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁] [NormedAddCommGroup W₂] [InnerProductSpace ℝ W₂]

theorem contDiffOn_covariantDerivAlong {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) {Γ : Connection W}
    (hΓ : ContDiffOn ℝ ∞ Γ U) (i : Fin 4) {u : RealFourSpace → W} (hu : ContDiffOn ℝ ∞ u U) :
    ContDiffOn ℝ ∞ (covariantDerivAlong e Γ i u) U := by
  have hv : ContDiffOn ℝ ∞ (e.basisVector i) U := he.contDiffOn.clm_apply contDiffOn_const
  have hd : ContDiffOn ℝ ∞ (e.directionalDeriv i u) U :=
    (hu.fderiv_of_isOpen he.isOpen (by simp)).clm_apply hv
  exact hd.add ((contDiffOn_pi.1 hΓ i).clm_apply hu)

theorem contDiffOn_iteratedCovariantDerivAlong {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) {Γ : Connection W}
    (hΓ : ContDiffOn ℝ ∞ Γ U) (I : List (Fin 4)) {u : RealFourSpace → W} (hu : ContDiffOn ℝ ∞ u U) :
    ContDiffOn ℝ ∞ (iteratedCovariantDerivAlong e Γ I u) U := by
  induction I with
  | nil => exact hu
  | cons i I ih => exact contDiffOn_covariantDerivAlong he hΓ i ih

theorem iteratedCovariantDerivAlong_append_singleton (e : Frame) (Γ : Connection W) (I : List (Fin 4)) (i : Fin 4) (u : RealFourSpace → W) :
    iteratedCovariantDerivAlong e Γ (I ++ [i]) u = iteratedCovariantDerivAlong e Γ I (covariantDerivAlong e Γ i u) := by
  induction I with
  | nil => rfl
  | cons j I ih => simp only [List.cons_append, iteratedCovariantDerivAlong, ih]

theorem covariantDerivAlong_congr_of_eqOn {e : Frame} {U : Set RealFourSpace} (hU : IsOpen U) (Γ : Connection W) (i : Fin 4)
    {f g : RealFourSpace → W} (h : EqOn f g U) : EqOn (covariantDerivAlong e Γ i f) (covariantDerivAlong e Γ i g) U := by
  intro x hx
  have hfg : f =ᶠ[𝓝 x] g := Filter.eventuallyEq_of_mem (hU.mem_nhds hx) h
  simp only [covariantDerivAlong, Frame.directionalDeriv, hfg.fderiv_eq, h hx]

theorem iteratedCovariantDerivAlong_congr {e : Frame} {U : Set RealFourSpace} (hU : IsOpen U) (Γ : Connection W) (I : List (Fin 4))
    {f g : RealFourSpace → W} (h : EqOn f g U) : EqOn (iteratedCovariantDerivAlong e Γ I f) (iteratedCovariantDerivAlong e Γ I g) U := by
  induction I with
  | nil => exact h
  | cons i I ih => exact covariantDerivAlong_congr_of_eqOn hU Γ i ih

theorem covariantDerivAlong_add (e : Frame) (Γ : Connection W) (i : Fin 4) {f g : RealFourSpace → W} {x : RealFourSpace}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    covariantDerivAlong e Γ i (fun y => f y + g y) x = covariantDerivAlong e Γ i f x + covariantDerivAlong e Γ i g x := by
  simp only [covariantDerivAlong, Frame.directionalDeriv]
  rw [show (fun y => f y + g y) = f + g from rfl, fderiv_add hf hg]
  simp only [ContinuousLinearMap.add_apply, map_add]
  abel

theorem iteratedCovariantDerivAlong_add {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) {Γ : Connection W}
    (hΓ : ContDiffOn ℝ ∞ Γ U) (I : List (Fin 4)) {f g : RealFourSpace → W} (hf : ContDiffOn ℝ ∞ f U)
    (hg : ContDiffOn ℝ ∞ g U) :
    EqOn (iteratedCovariantDerivAlong e Γ I (fun y => f y + g y)) (fun y => iteratedCovariantDerivAlong e Γ I f y + iteratedCovariantDerivAlong e Γ I g y) U := by
  induction I with
  | nil => intro x _; rfl
  | cons i I ih =>
    intro x hx
    simp only [iteratedCovariantDerivAlong]
    rw [covariantDerivAlong_congr_of_eqOn he.isOpen Γ i ih hx]
    have hd : ∀ {h : RealFourSpace → W}, ContDiffOn ℝ ∞ h U → DifferentiableAt ℝ (iteratedCovariantDerivAlong e Γ I h) x :=
      fun hh => ((contDiffOn_iteratedCovariantDerivAlong he hΓ I hh).differentiableOn (by simp)).differentiableAt
        (he.isOpen.mem_nhds hx)
    exact covariantDerivAlong_add e Γ i (hd hf) (hd hg)

theorem covariantDerivAlong_bilinear_apply (e : Frame) {Γ₁ : Connection W₁} {Γ₂ : Connection W₂} {Γ : Connection W} (B : W₁ →L[ℝ] W₂ →L[ℝ] W)
    (hB : ∀ x i u v, Γ x i (B u v) = B (Γ₁ x i u) v + B u (Γ₂ x i v)) (i : Fin 4)
    {u : RealFourSpace → W₁} {v : RealFourSpace → W₂} {x : RealFourSpace} (hu : DifferentiableAt ℝ u x)
    (hv : DifferentiableAt ℝ v x) :
    covariantDerivAlong e Γ i (fun y => B (u y) (v y)) x = B (covariantDerivAlong e Γ₁ i u x) (v x) + B (u x) (covariantDerivAlong e Γ₂ i v x) := by
  have hc : DifferentiableAt ℝ (fun y => B (u y)) x := B.differentiableAt.comp x hu
  simp only [covariantDerivAlong, Frame.directionalDeriv]
  rw [fderiv_clm_apply hc hv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_comp', Function.comp_apply,
    ContinuousLinearMap.flip_apply, fderiv_comp' x B.differentiableAt hu, ContinuousLinearMap.fderiv, map_add, hB]
  abel

theorem contDiffOn_bilinear_apply {U : Set RealFourSpace} (B : W₁ →L[ℝ] W₂ →L[ℝ] W) {f : RealFourSpace → W₁} {g : RealFourSpace → W₂}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) :
    ContDiffOn ℝ ∞ (fun y => B (f y) (g y)) U :=
  (B.contDiff.comp_contDiffOn hf).clm_apply hg

theorem norm_iteratedCovariantDerivAlong_bilinear_le {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) {Γ₁ : Connection W₁} {Γ₂ : Connection W₂}
    {Γ : Connection W} (h1 : ContDiffOn ℝ ∞ Γ₁ U) (h2 : ContDiffOn ℝ ∞ Γ₂ U) (hΓ : ContDiffOn ℝ ∞ Γ U)
    (B : W₁ →L[ℝ] W₂ →L[ℝ] W)
    (hB : ∀ x i u v, Γ x i (B u v) = B (Γ₁ x i u) v + B u (Γ₂ x i v)) {x : RealFourSpace} (hx : x ∈ U)
    (C t : ℝ) : ∀ (k : ℕ) (u : RealFourSpace → W₁) (v : RealFourSpace → W₂) (a b : ℕ),
    ContDiffOn ℝ ∞ u U → ContDiffOn ℝ ∞ v U →
    (∀ J : List (Fin 4), J.length ≤ k → ‖iteratedCovariantDerivAlong e Γ₁ J u x‖ ≤ C * t ^ (a + J.length)) →
    (∀ J : List (Fin 4), J.length ≤ k → ‖iteratedCovariantDerivAlong e Γ₂ J v x‖ ≤ C * t ^ (b + J.length)) →
    ∀ I : List (Fin 4), I.length = k →
    ‖iteratedCovariantDerivAlong e Γ I (fun y => B (u y) (v y)) x‖ ≤ 2 ^ k * ‖B‖ * C ^ 2 * t ^ (a + b + k) := by
  intro k
  induction k with
  | zero =>
    intro u v a b _ _ hu hv I hI
    obtain rfl : I = [] := List.length_eq_zero_iff.1 hI
    have hu0 : ‖u x‖ ≤ C * t ^ a := by simpa [iteratedCovariantDerivAlong] using hu [] (by simp)
    have hv0 : ‖v x‖ ≤ C * t ^ b := by simpa [iteratedCovariantDerivAlong] using hv [] (by simp)
    calc ‖iteratedCovariantDerivAlong e Γ [] (fun y => B (u y) (v y)) x‖ = ‖B (u x) (v x)‖ := rfl
      _ ≤ ‖B‖ * ‖u x‖ * ‖v x‖ := B.le_opNorm₂ _ _
      _ ≤ ‖B‖ * (C * t ^ a) * (C * t ^ b) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hu0 (norm_nonneg _)) hv0 (norm_nonneg _)
          (mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans hu0))
      _ = 2 ^ 0 * ‖B‖ * C ^ 2 * t ^ (a + b + 0) := by ring
  | succ k ih =>
    intro u v a b smu smv hu hv I hI
    have hne : I ≠ [] := by rintro rfl; simp at hI
    obtain ⟨I', i, rfl⟩ : ∃ I' i, I = I' ++ [i] :=
      ⟨I.dropLast, I.getLast hne, (List.dropLast_append_getLast hne).symm⟩
    have hI' : I'.length = k := by simp at hI; omega
    have hdiff : ∀ {W' : Type} [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] {f : RealFourSpace → W'},
        ContDiffOn ℝ ∞ f U → ∀ y ∈ U, DifferentiableAt ℝ f y :=
      fun hf y hy => (hf.differentiableOn (by simp)).differentiableAt (he.isOpen.mem_nhds hy)
    have smu' := contDiffOn_covariantDerivAlong he h1 i smu
    have smv' := contDiffOn_covariantDerivAlong he h2 i smv
    have hL : EqOn (covariantDerivAlong e Γ i (fun y => B (u y) (v y)))
        (fun y => B (covariantDerivAlong e Γ₁ i u y) (v y) + B (u y) (covariantDerivAlong e Γ₂ i v y)) U :=
      fun y hy => covariantDerivAlong_bilinear_apply e B hB i (hdiff smu y hy) (hdiff smv y hy)
    have hsplit : iteratedCovariantDerivAlong e Γ (I' ++ [i]) (fun y => B (u y) (v y)) x =
        iteratedCovariantDerivAlong e Γ I' (fun y => B (covariantDerivAlong e Γ₁ i u y) (v y)) x +
          iteratedCovariantDerivAlong e Γ I' (fun y => B (u y) (covariantDerivAlong e Γ₂ i v y)) x := by
      rw [iteratedCovariantDerivAlong_append_singleton, iteratedCovariantDerivAlong_congr he.isOpen Γ I' hL hx]
      exact iteratedCovariantDerivAlong_add he hΓ I' (contDiffOn_bilinear_apply B smu' smv) (contDiffOn_bilinear_apply B smu smv') hx
    have hu' : ∀ J : List (Fin 4), J.length ≤ k →
        ‖iteratedCovariantDerivAlong e Γ₁ J (covariantDerivAlong e Γ₁ i u) x‖ ≤ C * t ^ (a + 1 + J.length) := by
      intro J hJ
      have h := hu (J ++ [i]) (by simp; omega)
      rw [iteratedCovariantDerivAlong_append_singleton] at h
      have hE : a + (J ++ [i]).length = a + 1 + J.length := by simp; omega
      rwa [hE] at h
    have hv' : ∀ J : List (Fin 4), J.length ≤ k →
        ‖iteratedCovariantDerivAlong e Γ₂ J (covariantDerivAlong e Γ₂ i v) x‖ ≤ C * t ^ (b + 1 + J.length) := by
      intro J hJ
      have h := hv (J ++ [i]) (by simp; omega)
      rw [iteratedCovariantDerivAlong_append_singleton] at h
      have hE : b + (J ++ [i]).length = b + 1 + J.length := by simp; omega
      rwa [hE] at h
    have A1 := ih (covariantDerivAlong e Γ₁ i u) v (a + 1) b smu' smv hu' (fun J hJ => hv J (by omega)) I' hI'
    have A2 := ih u (covariantDerivAlong e Γ₂ i v) a (b + 1) smu smv' (fun J hJ => hu J (by omega)) hv' I' hI'
    rw [hsplit]
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ 2 ^ k * ‖B‖ * C ^ 2 * t ^ (a + 1 + b + k) + 2 ^ k * ‖B‖ * C ^ 2 * t ^ (a + (b + 1) + k) :=
        add_le_add A1 A2
      _ = 2 ^ (k + 1) * ‖B‖ * C ^ 2 * t ^ (a + b + (k + 1)) := by
        rw [show a + 1 + b + k = a + b + (k + 1) by omega,
          show a + (b + 1) + k = a + b + (k + 1) by omega]
        ring

end

theorem jetBound_of_le {ι : Type} (F : FramedScaleFamily ι) (n : ι) (x : RealFourSpace) (t : ℝ) :
    ∀ m j, j ≤ m → F.jetBound n m x t → F.jetBound n j x t
  | 0, j, hj, h => by
    obtain rfl : j = 0 := by omega
    exact h
  | m + 1, j, hj, h => by
    rcases Nat.lt_or_ge j (m + 1) with hlt | hge
    · exact jetBound_of_le F n x t m j (by omega) (F.jetBound_of_succ n m x t h)
    · obtain rfl : j = m + 1 := by omega
      exact h

end IteratedCovariantDerivProductBound

open IteratedCovariantDerivProductBound in
theorem hasWeightBilinearRule_holds : HasWeightBilinearRule := by
  intro ι W₁ W₂ W _ _ _ _ _ _ F Γ₁ Γ₂ Γ B hΓ hB s₁ s₂ w₁ w₂ d h1 h2
  refine ⟨hΓ, fun n => contDiffOn_bilinear_apply B (h1.contDiffOn_section n) (h2.contDiffOn_section n), fun k => ?_⟩
  choose C1 hC1 using h1.norm_iteratedCovariantDeriv_le
  choose C2 hC2 using h2.norm_iteratedCovariantDeriv_le
  set C := ∑ j ∈ Finset.range (k + 1), (|C1 j| + |C2 j|) with hCdef
  refine ⟨2 ^ k * ‖B‖ * C ^ 2, fun n x hx t hJt I hI => ?_⟩
  have ht : 0 ≤ t := F.nonneg_of_jetBound n _ x t hJt
  have hCj : ∀ j ≤ k, |C1 j| + |C2 j| ≤ C := fun j hj =>
    Finset.single_le_sum (f := fun j => |C1 j| + |C2 j|) (fun j _ => by positivity)
      (Finset.mem_range.2 (by omega))
  refine norm_iteratedCovariantDerivAlong_bilinear_le (F.frame_isSmoothOn n) (h1.contDiffOn_connection n) (h2.contDiffOn_connection n) (hΓ n) B (hB n) hx C t k (s₁ n) (s₂ n) w₁ w₂
    (h1.contDiffOn_section n) (h2.contDiffOn_section n) ?_ ?_ I hI
  · intro J hJ
    calc _ ≤ C1 J.length * t ^ (w₁ + J.length) :=
          hC1 J.length n x hx t (jetBound_of_le F n x t (d + k) _ (by omega) hJt) J rfl
      _ ≤ C * t ^ (w₁ + J.length) := mul_le_mul_of_nonneg_right
          ((le_abs_self _).trans (by have := hCj _ hJ; have := abs_nonneg (C2 J.length); linarith))
          (pow_nonneg ht _)
  · intro J hJ
    calc _ ≤ C2 J.length * t ^ (w₂ + J.length) :=
          hC2 J.length n x hx t (jetBound_of_le F n x t (d + k) _ (by omega) hJt) J rfl
      _ ≤ C * t ^ (w₂ + J.length) := mul_le_mul_of_nonneg_right
          ((le_abs_self _).trans (by have := hCj _ hJ; have := abs_nonneg (C1 J.length); linarith))
          (pow_nonneg ht _)

instance instFactHasWeightBilinearRule : Fact HasWeightBilinearRule := ⟨hasWeightBilinearRule_holds⟩

end MonopoleEquations
