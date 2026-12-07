import MonopoleEquations.QuotientGluingModel.SmoothLocalDiffeomorph
import Mathlib.Analysis.Calculus.Deriv.MeanValue
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.ExtendedCoverCharts
open MonopoleEquations.BubbleGluing

theorem coe_expNegDepth_ne_zero (g : GluingData) : (g.expNegDepth : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.exp_pos _).ne'

def inverseBubblingMap (g : GluingData) (m : ℂ) : ℂ := conj (g.expNegDepth ^ 2 * (1 + m) / (2 * (1 - m)))

theorem isSmoothLocalDiffeomorphAt_horizontalNegBaseCoord (g : GluingData) {x : ComplexTwoSpace} (hx : (2 * conj x.2 + g.expNegDepth ^ 2 : ℂ) ≠ 0) :
    IsSmoothLocalDiffeomorphAt (fun q : ComplexTwoSpace => (q.1, g.horizontalNegBaseCoord q.2)) x := by
  have hq := coe_expNegDepth_ne_zero g
  refine isSmoothLocalDiffeomorphAt_map_snd (f := g.horizontalNegBaseCoord) (g := inverseBubblingMap g) (S := {ζ | (2 * conj ζ + g.expNegDepth ^ 2 : ℂ) ≠ 0})
    (T := {m | 1 - m ≠ 0}) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hx
  · exact isOpen_ne_fun (by fun_prop) continuous_const
  · exact isOpen_ne_fun (by fun_prop) continuous_const
  · intro ζ hζ
    have hζ' : (2 * conj ζ + g.expNegDepth ^ 2 : ℂ) ≠ 0 := hζ
    show 1 - g.horizontalNegBaseCoord ζ ≠ 0
    have : 1 - g.horizontalNegBaseCoord ζ = 2 * g.expNegDepth ^ 2 / (2 * conj ζ + g.expNegDepth ^ 2) := by
      unfold GluingData.horizontalNegBaseCoord; field_simp; ring
    rw [this]; exact div_ne_zero (by simp [hq]) hζ'
  · intro m hm
    have hm' : 1 - m ≠ 0 := hm
    show (2 * conj (inverseBubblingMap g m) + g.expNegDepth ^ 2 : ℂ) ≠ 0
    have : (2 * conj (inverseBubblingMap g m) + g.expNegDepth ^ 2 : ℂ) = 2 * g.expNegDepth ^ 2 / (1 - m) := by
      simp only [inverseBubblingMap, conj_conj]; field_simp; ring
    rw [this]; exact div_ne_zero (by simp [hq]) hm'
  · intro ζ hζ
    have hζ' : (2 * conj ζ + g.expNegDepth ^ 2 : ℂ) ≠ 0 := hζ
    show inverseBubblingMap g (g.horizontalNegBaseCoord ζ) = ζ
    have : (g.expNegDepth ^ 2 * (1 + g.horizontalNegBaseCoord ζ) / (2 * (1 - g.horizontalNegBaseCoord ζ)) : ℂ) = conj ζ := by
      unfold GluingData.horizontalNegBaseCoord; field_simp; ring
    rw [inverseBubblingMap, this, conj_conj]
  · intro m hm
    have hm' : 1 - m ≠ 0 := hm
    show g.horizontalNegBaseCoord (inverseBubblingMap g m) = m
    unfold GluingData.horizontalNegBaseCoord; simp only [inverseBubblingMap, conj_conj]
    field_simp; ring
  · have hc : ContDiffOn ℝ ∞ (fun ζ : ℂ => conj ζ) univ := contDiff_conj.contDiffOn
    exact contDiffOn_div ((contDiffOn_const.mul contDiff_conj.contDiffOn).sub contDiffOn_const)
      ((contDiffOn_const.mul contDiff_conj.contDiffOn).add contDiffOn_const) (fun ζ hζ => hζ)
  · exact contDiff_conj.comp_contDiffOn (contDiffOn_div (contDiffOn_const.mul (contDiffOn_const.add contDiffOn_id))
      (contDiffOn_const.mul (contDiffOn_const.sub contDiffOn_id))
      (fun m hm => mul_ne_zero two_ne_zero hm))

end MonopoleEquations.ExtendedCoverCharts
