import MonopoleEquations.SectionSpacesAndFibreAlgebras.JetNormIteratedDerivBounds
open scoped Topology ContDiff
open Set Filter
noncomputable section
namespace MonopoleEquations
namespace OperatorPathDifferentiability

section
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

def timeDeriv (G : ℝ × RealFourSpace → V) (z : ℝ × RealFourSpace) : V := fderiv ℝ G z (1, 0)
def spaceFDeriv (G : ℝ × RealFourSpace → V) (z : ℝ × RealFourSpace) : RealFourSpace →L[ℝ] V :=
  (fderiv ℝ G z).comp (ContinuousLinearMap.inr ℝ ℝ RealFourSpace)
def timeIncrementError (G : ℝ × RealFourSpace → V) (t h : ℝ) (y : RealFourSpace) : V := G (t + h, y) - G (t, y) - h • timeDeriv G (t, y)

variable {U : Set RealFourSpace} {G : ℝ × RealFourSpace → V}

theorem isOpen_univ_prod (hU : IsOpen U) : IsOpen (univ ×ˢ U : Set (ℝ × RealFourSpace)) := isOpen_univ.prod hU

theorem contDiffOn_fderiv_univ_prod (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G (univ ×ˢ U)) :
    ContDiffOn ℝ ∞ (fderiv ℝ G) (univ ×ˢ U) :=
  hG.fderiv_of_isOpen (isOpen_univ_prod hU) (by simp)

theorem contDiffOn_timeDeriv (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G (univ ×ˢ U)) :
    ContDiffOn ℝ ∞ (timeDeriv G) (univ ×ˢ U) :=
  (contDiffOn_fderiv_univ_prod hU hG).clm_apply contDiffOn_const

theorem contDiffOn_spaceFDeriv (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G (univ ×ˢ U)) :
    ContDiffOn ℝ ∞ (spaceFDeriv G) (univ ×ˢ U) :=
  (contDiffOn_fderiv_univ_prod hU hG).clm_comp contDiffOn_const

theorem contDiffOn_slice (hG : ContDiffOn ℝ ∞ G (univ ×ˢ U)) (s : ℝ) :
    ContDiffOn ℝ ∞ (fun y => G (s, y)) U :=
  hG.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => ⟨mem_univ _, hy⟩

theorem differentiableAt_of_contDiffOn_prod (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G (univ ×ˢ U)) {z : ℝ × RealFourSpace} (hz : z.2 ∈ U) :
    DifferentiableAt ℝ G z :=
  (hG.contDiffAt ((isOpen_univ_prod hU).mem_nhds ⟨mem_univ _, hz⟩)).differentiableAt (by simp)

theorem hasDerivAt_timeDeriv (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G (univ ×ˢ U)) {x : RealFourSpace} (hx : x ∈ U)
    (s : ℝ) : HasDerivAt (fun r => G (r, x)) (timeDeriv G (s, x)) s := by
  have h1 : HasDerivAt (fun r : ℝ => (r, x)) ((1 : ℝ), (0 : RealFourSpace)) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s x)
  exact (differentiableAt_of_contDiffOn_prod hU hG (z := (s, x)) hx).hasFDerivAt.comp_hasDerivAt s h1

theorem hasFDerivAt_spaceFDeriv (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G (univ ×ˢ U)) {x : RealFourSpace} (hx : x ∈ U)
    (s : ℝ) : HasFDerivAt (fun y => G (s, y)) (spaceFDeriv G (s, x)) x :=
  (differentiableAt_of_contDiffOn_prod hU hG (z := (s, x)) hx).hasFDerivAt.comp x (hasFDerivAt_prodMk_right s x)

theorem minSmoothness_two_le_top : minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) := by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact WithTop.coe_le_coe.mpr le_top

theorem timeDeriv_spaceFDeriv_comm (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G (univ ×ˢ U)) {z : ℝ × RealFourSpace} (hz : z.2 ∈ U) :
    timeDeriv (spaceFDeriv G) z = spaceFDeriv (timeDeriv G) z := by
  have hmem : univ ×ˢ U ∈ 𝓝 z := (isOpen_univ_prod hU).mem_nhds ⟨mem_univ _, hz⟩
  have hsymm := (hG.contDiffAt hmem).isSymmSndFDerivAt minSmoothness_two_le_top
  have hd : DifferentiableAt ℝ (fderiv ℝ G) z :=
    ((contDiffOn_fderiv_univ_prod hU hG).contDiffAt hmem).differentiableAt (by simp)
  ext w
  show fderiv ℝ (fun z => (fderiv ℝ G z).comp (ContinuousLinearMap.inr ℝ ℝ RealFourSpace)) z (1, 0) w =
    fderiv ℝ (fun z => fderiv ℝ G z ((1 : ℝ), (0 : RealFourSpace))) z (ContinuousLinearMap.inr ℝ ℝ RealFourSpace w)
  rw [fderiv_clm_comp (c := fderiv ℝ G) (d := fun _ => ContinuousLinearMap.inr ℝ ℝ RealFourSpace) hd
      (differentiableAt_const _),
    fderiv_clm_apply (c := fderiv ℝ G) (u := fun _ => ((1 : ℝ), (0 : RealFourSpace))) hd
      (differentiableAt_const _)]
  simp only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply]
  exact hsymm _ _

theorem contDiffOn_timeIncrementError (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G (univ ×ˢ U)) (t h : ℝ) :
    ContDiffOn ℝ ∞ (timeIncrementError G t h) U :=
  ((contDiffOn_slice hG (t + h)).sub (contDiffOn_slice hG t)).sub
    ((contDiffOn_slice (contDiffOn_timeDeriv hU hG) t).const_smul h)

theorem fderiv_timeIncrementError (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G (univ ×ˢ U)) {y : RealFourSpace} (hy : y ∈ U)
    (t h : ℝ) : fderiv ℝ (timeIncrementError G t h) y = timeIncrementError (spaceFDeriv G) t h y := by
  have h1 := hasFDerivAt_spaceFDeriv hU hG hy (t + h)
  have h2 := hasFDerivAt_spaceFDeriv hU hG hy t
  have h3 := hasFDerivAt_spaceFDeriv hU (contDiffOn_timeDeriv hU hG) hy t
  have : HasFDerivAt (fun y => G (t + h, y) - G (t, y) - h • timeDeriv G (t, y))
      (spaceFDeriv G (t + h, y) - spaceFDeriv G (t, y) - h • spaceFDeriv (timeDeriv G) (t, y)) y := (h1.sub h2).sub (h3.const_smul h)
  show fderiv ℝ (fun y => G (t + h, y) - G (t, y) - h • timeDeriv G (t, y)) y = _
  rw [this.fderiv]
  simp only [timeIncrementError]
  rw [timeDeriv_spaceFDeriv_comm hU hG (z := (t, y)) hy]

theorem eventually_norm_timeIncrementError_le {K : Set RealFourSpace} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hG : ContDiffOn ℝ ∞ G (univ ×ˢ U)) (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h in 𝓝 (0 : ℝ), ∀ x ∈ K, ‖timeIncrementError G t h x‖ ≤ ε * |h| := by
  have hKc : IsCompact (Icc (t - 1) (t + 1) ×ˢ K) := isCompact_Icc.prod hK
  have hsub : Icc (t - 1) (t + 1) ×ˢ K ⊆ univ ×ˢ U := prod_mono (subset_univ _) hKU
  have huc := hKc.uniformContinuousOn_of_continuous ((contDiffOn_timeDeriv hU hG).continuousOn.mono hsub)
  obtain ⟨δ, hδ, hδc⟩ := Metric.uniformContinuousOn_iff.1 huc ε hε
  have hδ1 : 0 < min δ 1 := lt_min hδ one_pos
  refine Metric.eventually_nhds_iff.2 ⟨min δ 1, hδ1, fun {h} hh x hx => ?_⟩
  rw [dist_zero_right, Real.norm_eq_abs] at hh
  have hts : t ∈ Metric.ball t (min δ 1) := Metric.mem_ball_self hδ1
  have hths : t + h ∈ Metric.ball t (min δ 1) := by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left]; exact hh
  have hder : ∀ r ∈ Metric.ball t (min δ 1), HasDerivWithinAt (fun r => G (r, x) - r • timeDeriv G (t, x))
      (timeDeriv G (r, x) - timeDeriv G (t, x)) (Metric.ball t (min δ 1)) r := fun r _ => by
    have := (hasDerivAt_timeDeriv hU hG (hKU hx) r).sub ((hasDerivAt_id' r).smul_const (timeDeriv G (t, x)))
    rw [one_smul] at this
    exact this.hasDerivWithinAt
  have hbd : ∀ r ∈ Metric.ball t (min δ 1), ‖timeDeriv G (r, x) - timeDeriv G (t, x)‖ ≤ ε := fun r hr => by
    rw [Metric.mem_ball, Real.dist_eq] at hr
    have hr1 := abs_lt.1 (lt_of_lt_of_le hr (min_le_right _ _))
    have h1 : (r, x) ∈ Icc (t - 1) (t + 1) ×ˢ K := ⟨⟨by linarith, by linarith⟩, hx⟩
    have h2 : (t, x) ∈ Icc (t - 1) (t + 1) ×ˢ K := ⟨⟨by linarith, by linarith⟩, hx⟩
    have := hδc (r, x) h1 (t, x) h2 (by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
      exact lt_of_lt_of_le hr (min_le_left _ _))
    rw [dist_eq_norm] at this
    exact this.le
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder hbd (convex_ball t _) hts hths
  rw [add_sub_cancel_left, Real.norm_eq_abs] at this
  calc ‖timeIncrementError G t h x‖ = ‖G (t + h, x) - (t + h) • timeDeriv G (t, x) - (G (t, x) - t • timeDeriv G (t, x))‖ := by
        congr 1; simp only [timeIncrementError, add_smul]; abel
    _ ≤ ε * |h| := this
end

theorem eventually_norm_iteratedFDeriv_timeIncrementError_le {U K : Set RealFourSpace} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) (t : ℝ) (j : ℕ) :
    ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (G : ℝ × RealFourSpace → V),
    ContDiffOn ℝ ∞ G (univ ×ˢ U) → ∀ ε > 0, ∀ᶠ h in 𝓝 (0 : ℝ), ∀ x ∈ K,
      ‖iteratedFDeriv ℝ j (timeIncrementError G t h) x‖ ≤ ε * |h| := by
  induction j with
  | zero =>
    intro V _ _ G hG ε hε
    filter_upwards [eventually_norm_timeIncrementError_le hU hK hKU hG t hε] with h hh x hx
    rw [norm_iteratedFDeriv_zero]
    exact hh x hx
  | succ j ih =>
    intro V _ _ G hG ε hε
    filter_upwards [ih (RealFourSpace →L[ℝ] V) (spaceFDeriv G) (contDiffOn_spaceFDeriv hU hG) ε hε] with h hh x hx
    rw [← norm_iteratedFDeriv_fderiv]
    have heq : fderiv ℝ (timeIncrementError G t h) =ᶠ[𝓝 x] timeIncrementError (spaceFDeriv G) t h := by
      filter_upwards [hU.mem_nhds (hKU hx)] with y hy
      exact fderiv_timeIncrementError hU hG hy t h
    rw [(heq.iteratedFDeriv ℝ j).eq_of_nhds]
    exact hh x hx

theorem eventually_forall_iteratedFDeriv_timeIncrementError_le {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {G : ℝ × RealFourSpace → V}
    {U K : Set RealFourSpace} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hG : ContDiffOn ℝ ∞ G (univ ×ˢ U)) (t : ℝ) {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    ∀ᶠ h in 𝓝 (0 : ℝ), ∀ j ≤ k, ∀ x ∈ K, ‖iteratedFDeriv ℝ j (timeIncrementError G t h) x‖ ≤ ε * |h| := by
  have := fun j : Fin (k + 1) => eventually_norm_iteratedFDeriv_timeIncrementError_le hU hK hKU t j V G hG ε hε
  filter_upwards [Filter.eventually_all.2 this] with h hh j hj x hx
  exact hh ⟨j, by omega⟩ x hx

end OperatorPathDifferentiability
end MonopoleEquations
