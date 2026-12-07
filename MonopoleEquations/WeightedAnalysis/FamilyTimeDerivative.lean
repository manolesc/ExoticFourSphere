import MonopoleEquations.WeightedAnalysis.WeightedScaleEstimates
import MonopoleEquations.ThickenedFiniteIndexSystems.EllipticRegularity
open scoped Topology ContDiff
open Set Filter
noncomputable section
namespace MonopoleEquations
namespace SmoothFamilyMultiplicationOperator

section
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

def timeDeriv (G : ℝ × ℂ → V) (z : ℝ × ℂ) : V := fderiv ℝ G z (1, 0)

def spaceFderiv (G : ℝ × ℂ → V) (z : ℝ × ℂ) : ℂ →L[ℝ] V :=
  (fderiv ℝ G z).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)

def timeLinearizationError (G : ℝ × ℂ → V) (t h : ℝ) (y : ℂ) : V := G (t + h, y) - G (t, y) - h • timeDeriv G (t, y)

variable {U : Set ℂ} {G : ℝ × ℂ → V}

theorem isOpen_univ_prod (hU : IsOpen U) : IsOpen (univ ×ˢ U : Set (ℝ × ℂ)) := isOpen_univ.prod hU

theorem contDiffOn_fderiv (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G (univ ×ˢ U)) :
    ContDiffOn ℝ ∞ (fderiv ℝ G) (univ ×ˢ U) :=
  hG.fderiv_of_isOpen (isOpen_univ_prod hU) (by simp)

theorem contDiffOn_timeDeriv (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G (univ ×ˢ U)) :
    ContDiffOn ℝ ∞ (timeDeriv G) (univ ×ˢ U) :=
  (contDiffOn_fderiv hU hG).clm_apply contDiffOn_const

theorem contDiffOn_spaceFderiv (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G (univ ×ˢ U)) :
    ContDiffOn ℝ ∞ (spaceFderiv G) (univ ×ˢ U) :=
  (contDiffOn_fderiv hU hG).clm_comp contDiffOn_const

theorem contDiffOn_slice (hG : ContDiffOn ℝ ∞ G (univ ×ˢ U)) (s : ℝ) :
    ContDiffOn ℝ ∞ (fun y => G (s, y)) U :=
  hG.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => ⟨mem_univ _, hy⟩

theorem differentiableAt_of_mem (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G (univ ×ˢ U)) {z : ℝ × ℂ} (hz : z.2 ∈ U) :
    DifferentiableAt ℝ G z :=
  (hG.contDiffAt ((isOpen_univ_prod hU).mem_nhds ⟨mem_univ _, hz⟩)).differentiableAt (by simp)

theorem hasDerivAt_slice_timeDeriv (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G (univ ×ˢ U)) {x : ℂ} (hx : x ∈ U)
    (s : ℝ) : HasDerivAt (fun r => G (r, x)) (timeDeriv G (s, x)) s := by
  have h1 : HasDerivAt (fun r : ℝ => (r, x)) ((1 : ℝ), (0 : ℂ)) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s x)
  exact (differentiableAt_of_mem hU hG (z := (s, x)) hx).hasFDerivAt.comp_hasDerivAt s h1

theorem hasFDerivAt_slice_spaceFderiv (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G (univ ×ˢ U)) {x : ℂ} (hx : x ∈ U)
    (s : ℝ) : HasFDerivAt (fun y => G (s, y)) (spaceFderiv G (s, x)) x :=
  (differentiableAt_of_mem hU hG (z := (s, x)) hx).hasFDerivAt.comp x (hasFDerivAt_prodMk_right s x)

theorem minSmoothness_two_le_top : minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) := by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact WithTop.coe_le_coe.mpr le_top

theorem timeDeriv_spaceFderiv_comm (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G (univ ×ˢ U)) {z : ℝ × ℂ} (hz : z.2 ∈ U) :
    timeDeriv (spaceFderiv G) z = spaceFderiv (timeDeriv G) z := by
  have hmem : univ ×ˢ U ∈ 𝓝 z := (isOpen_univ_prod hU).mem_nhds ⟨mem_univ _, hz⟩
  have hsymm := (hG.contDiffAt hmem).isSymmSndFDerivAt minSmoothness_two_le_top
  have hd : DifferentiableAt ℝ (fderiv ℝ G) z :=
    ((contDiffOn_fderiv hU hG).contDiffAt hmem).differentiableAt (by simp)
  ext w
  show fderiv ℝ (fun z => (fderiv ℝ G z).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)) z (1, 0) w =
    fderiv ℝ (fun z => fderiv ℝ G z ((1 : ℝ), (0 : ℂ))) z (ContinuousLinearMap.inr ℝ ℝ ℂ w)
  rw [fderiv_clm_comp (c := fderiv ℝ G) (d := fun _ => ContinuousLinearMap.inr ℝ ℝ ℂ) hd
      (differentiableAt_const _),
    fderiv_clm_apply (c := fderiv ℝ G) (u := fun _ => ((1 : ℝ), (0 : ℂ))) hd
      (differentiableAt_const _)]
  simp only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply]
  exact hsymm _ _

theorem contDiffOn_timeLinearizationError (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G (univ ×ˢ U)) (t h : ℝ) :
    ContDiffOn ℝ ∞ (timeLinearizationError G t h) U :=
  ((contDiffOn_slice hG (t + h)).sub (contDiffOn_slice hG t)).sub
    ((contDiffOn_slice (contDiffOn_timeDeriv hU hG) t).const_smul h)

theorem fderiv_timeLinearizationError (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G (univ ×ˢ U)) {y : ℂ} (hy : y ∈ U)
    (t h : ℝ) : fderiv ℝ (timeLinearizationError G t h) y = timeLinearizationError (spaceFderiv G) t h y := by
  have h1 := hasFDerivAt_slice_spaceFderiv hU hG hy (t + h)
  have h2 := hasFDerivAt_slice_spaceFderiv hU hG hy t
  have h3 := hasFDerivAt_slice_spaceFderiv hU (contDiffOn_timeDeriv hU hG) hy t
  have : HasFDerivAt (fun y => G (t + h, y) - G (t, y) - h • timeDeriv G (t, y))
      (spaceFderiv G (t + h, y) - spaceFderiv G (t, y) - h • spaceFderiv (timeDeriv G) (t, y)) y := (h1.sub h2).sub (h3.const_smul h)
  show fderiv ℝ (fun y => G (t + h, y) - G (t, y) - h • timeDeriv G (t, y)) y = _
  rw [this.fderiv]
  simp only [timeLinearizationError]
  rw [timeDeriv_spaceFderiv_comm hU hG (z := (t, y)) hy]

theorem timeDeriv_congr_of_eqOn {G' : ℝ × ℂ → V} (hU : IsOpen U) (h : EqOn G G' (univ ×ˢ U)) {z : ℝ × ℂ}
    (hz : z.2 ∈ U) : timeDeriv G z = timeDeriv G' z := by
  have : G =ᶠ[𝓝 z] G' := eventuallyEq_of_mem ((isOpen_univ_prod hU).mem_nhds ⟨mem_univ _, hz⟩) h
  simp only [timeDeriv, this.fderiv_eq]

theorem timeDeriv_timeDeriv_spaceFderiv_comm (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G (univ ×ˢ U)) {z : ℝ × ℂ} (hz : z.2 ∈ U) :
    timeDeriv (timeDeriv (spaceFderiv G)) z = spaceFderiv (timeDeriv (timeDeriv G)) z := by
  rw [timeDeriv_congr_of_eqOn (G := timeDeriv (spaceFderiv G)) (G' := spaceFderiv (timeDeriv G)) hU (fun q hq => timeDeriv_spaceFderiv_comm hU hG hq.2) hz]
  exact timeDeriv_spaceFderiv_comm hU (contDiffOn_timeDeriv hU hG) hz

theorem iteratedDeriv_slice_eq_timeDeriv_iterate (hU : IsOpen U) {x : ℂ} (hx : x ∈ U) (i : ℕ) : ∀ G : ℝ × ℂ → V,
    ContDiffOn ℝ ∞ G (univ ×ˢ U) → iteratedDeriv i (fun r => G (r, x)) = fun r => timeDeriv^[i] G (r, x) := by
  induction i with
  | zero => intro G _; simp
  | succ i ih =>
    intro G hG
    rw [iteratedDeriv_succ', Function.iterate_succ_apply]
    have : deriv (fun r => G (r, x)) = fun r => timeDeriv G (r, x) :=
      funext fun r => (hasDerivAt_slice_timeDeriv hU hG hx r).deriv
    rw [this]
    exact ih (timeDeriv G) (contDiffOn_timeDeriv hU hG)
end

end SmoothFamilyMultiplicationOperator
end MonopoleEquations
