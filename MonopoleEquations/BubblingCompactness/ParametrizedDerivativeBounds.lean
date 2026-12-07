import MonopoleEquations.ConnectionsAndCurvature.FramesAndConnections
open scoped ContDiff Topology
open Metric Set
noncomputable section
namespace MonopoleEquations
namespace ParametrizedEnergyBounds

section
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem contDiffAt_iteratedFDeriv_snd {f : ℝ × RealFourSpace → W} {U : Set RealFourSpace} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f (univ ×ˢ U)) (j : ℕ) : ∀ z ∈ (univ : Set ℝ) ×ˢ U,
    ContDiffAt ℝ ∞ (fun z : ℝ × RealFourSpace => iteratedFDeriv ℝ j (fun y => f (z.1, y)) z.2) z := by
  have hO : IsOpen ((univ : Set ℝ) ×ˢ U) := isOpen_univ.prod hU
  induction j with
  | zero =>
    intro z hz
    have e : (fun z : ℝ × RealFourSpace => iteratedFDeriv ℝ 0 (fun y => f (z.1, y)) z.2) =
        fun z => (continuousMultilinearCurryFin0 ℝ RealFourSpace W).symm (f z) := by
      funext z; rfl
    rw [e]
    exact (continuousMultilinearCurryFin0 ℝ RealFourSpace W).symm.contDiff.contDiffAt.comp z
      ((hf z hz).contDiffAt (hO.mem_nhds hz))
  | succ j ih =>
    intro z hz
    have e : (fun z : ℝ × RealFourSpace => iteratedFDeriv ℝ (j + 1) (fun y => f (z.1, y)) z.2) =
        fun z => (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => RealFourSpace) W).symm
          (fderiv ℝ (fun y => iteratedFDeriv ℝ j (fun y => f (z.1, y)) y) z.2) := by
      funext z; rfl
    rw [e]
    refine (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => RealFourSpace) W).symm.contDiff.contDiffAt.comp
      z ?_
    have h2 : Function.uncurry (fun z : ℝ × RealFourSpace => fun y => iteratedFDeriv ℝ j (fun y => f (z.1, y)) y) =
        (fun z : ℝ × RealFourSpace => iteratedFDeriv ℝ j (fun y => f (z.1, y)) z.2) ∘
          (fun p : (ℝ × RealFourSpace) × RealFourSpace => (p.1.1, p.2)) := by
      funext p; rfl
    refine ContDiffAt.fderiv (f := fun z : ℝ × RealFourSpace => fun y => iteratedFDeriv ℝ j (fun y => f (z.1, y)) y)
      (g := Prod.snd) (n := ∞) (m := ∞) ?_ contDiffAt_snd (by simp)
    rw [h2]
    exact (ih z hz).comp (z, z.2) (by fun_prop)

theorem exists_norm_iteratedFDeriv_snd_le {f : ℝ × RealFourSpace → W} {U : Set RealFourSpace} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f (univ ×ˢ U))
    {K : Set RealFourSpace} (hK : IsCompact K) (hKU : K ⊆ U) (j : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ t ∈ Icc (-1 : ℝ) 2, ∀ y ∈ K, ‖iteratedFDeriv ℝ j (fun y => f (t, y)) y‖ ≤ C := by
  have hc : ContinuousOn (fun z : ℝ × RealFourSpace => iteratedFDeriv ℝ j (fun y => f (z.1, y)) z.2)
      (Icc (-1 : ℝ) 2 ×ˢ K) :=
    fun z hz => (contDiffAt_iteratedFDeriv_snd hU hf j z ⟨trivial, hKU hz.2⟩).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn hc
  exact ⟨max C 0, le_max_right _ _, fun t ht y hy => (hC (t, y) ⟨ht, hy⟩).trans (le_max_left _ _)⟩
end

theorem exists_norm_inverse_le {F : ℝ × RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)} {U : Set RealFourSpace} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ F (univ ×ˢ U)) (hinv : ∀ t, ∀ y ∈ U, (F (t, y)).IsInvertible)
    {K : Set RealFourSpace} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ C, 0 ≤ C ∧ ∀ t ∈ Icc (-1 : ℝ) 2, ∀ y ∈ K, ‖(F (t, y)).inverse‖ ≤ C := by
  have hO : IsOpen ((univ : Set ℝ) ×ˢ U) := isOpen_univ.prod hU
  have hc : ContinuousOn (fun z => (F z).inverse) (Icc (-1 : ℝ) 2 ×ˢ K) := by
    intro z hz
    have hzU : z ∈ (univ : Set ℝ) ×ˢ U := ⟨trivial, hKU hz.2⟩
    have h1 : ContinuousAt F z := ((hf z hzU).contDiffAt (hO.mem_nhds hzU)).continuousAt
    have h2 : ContinuousAt ContinuousLinearMap.inverse (F z) :=
      ((hinv z.1 z.2 hzU.2).contDiffAt_map_inverse (n := 0)).continuousAt
    exact (h2.comp h1).continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn hc
  exact ⟨max C 0, le_max_right _ _, fun t ht y hy => (hC (t, y) ⟨ht, hy⟩).trans (le_max_left _ _)⟩

theorem det_ne_zero_of_isInvertible {L : RealFourSpace →L[ℝ] RealFourSpace} (h : L.IsInvertible) : L.det ≠ 0 := by
  rcases h with ⟨M, rfl⟩
  exact (LinearEquiv.isUnit_det' M.toLinearEquiv).ne_zero

theorem exists_le_inv_abs_det {F : ℝ × RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)} {U : Set RealFourSpace} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ F (univ ×ˢ U)) (hinv : ∀ t, ∀ y ∈ U, (F (t, y)).IsInvertible)
    {K : Set RealFourSpace} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ c, 0 < c ∧ ∀ t ∈ Icc (-1 : ℝ) 2, ∀ y ∈ K, c ≤ |(F (t, y)).det|⁻¹ := by
  have hO : IsOpen ((univ : Set ℝ) ×ˢ U) := isOpen_univ.prod hU
  have hc : ContinuousOn (fun z => (F z).det) (Icc (-1 : ℝ) 2 ×ˢ K) := by
    intro z hz
    have hzU : z ∈ (univ : Set ℝ) ×ˢ U := ⟨trivial, hKU hz.2⟩
    have h1 : ContinuousAt F z := ((hf z hzU).contDiffAt (hO.mem_nhds hzU)).continuousAt
    exact (ContinuousLinearMap.continuous_det.continuousAt.comp h1).continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn hc
  refine ⟨(max C 1)⁻¹, inv_pos.2 (lt_of_lt_of_le one_pos (le_max_right _ _)), fun t ht y hy => ?_⟩
  have hd : 0 < |(F (t, y)).det| := abs_pos.2 (det_ne_zero_of_isInvertible (hinv t y (hKU hy)))
  have hle : |(F (t, y)).det| ≤ max C 1 := by
    have := hC (t, y) ⟨ht, hy⟩
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  exact inv_anti₀ hd hle

theorem exists_abs_le_of_continuous {ι : Type} [Fintype ι] {c : ℝ → ι → ℝ} (hc : Continuous c) :
    ∃ C, 0 ≤ C ∧ ∀ t ∈ Icc (-1 : ℝ) 2, ∀ f, |c t f| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun t ht f => ?_⟩
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm (c t) f).trans ((hC t ht).trans (le_max_left _ _))

end ParametrizedEnergyBounds
end MonopoleEquations
