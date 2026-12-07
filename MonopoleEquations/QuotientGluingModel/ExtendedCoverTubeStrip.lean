import MonopoleEquations.QuotientGluingModel.ExtendedCoverCoordinates
open scoped ComplexConjugate Real
open Set Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.ExtendedCoverCharts
open MonopoleEquations.BubbleGluing

variable (g : GluingData)

theorem logNorm_exp (z : ℂ) : logNorm (exp z) = z.re := by simp [logNorm, Complex.norm_exp]

theorem scaledLogNorm_eq_of_norm_eq {z w : ℂ} (h : ‖z‖ = ‖w‖) : g.scaledLogNorm z = g.scaledLogNorm w := by simp [GluingData.scaledLogNorm, logNorm, h]

theorem expNegDepth_pos : 0 < g.expNegDepth := Real.exp_pos _

theorem mem_tubeStrip_fifty_of_mem_tubeStrip_one {D : TubeFace} {p : ComplexTwoSpace} (h : p ∈ g.tubeStrip D 1) : p ∈ g.tubeStrip D 50 :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, by linarith [h.2.2.2.2.1], h.2.2.2.2.2⟩

theorem mem_tubeStrip_one_of_scaledLogNorm_lt_one {D : TubeFace} {p : ComplexTwoSpace} (h : p ∈ g.tubeStrip D 50) (h' : g.scaledLogNorm p.1 < 1) : p ∈ g.tubeStrip D 1 :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h', h.2.2.2.2.2⟩

theorem mem_middleDomain_of_mem_tubeStrip (hM : g.MiddleDomainProperties) {D : TubeFace} {p : ComplexTwoSpace} (hp : p ∈ g.tubeStrip D 1) :
    p ∈ g.normalizedTubeDomain D ∧ g.normalizedTubeChart D p ∈ g.middleDomain :=
  (hM.mem_middleDomain_iff_mem_tubeStrip D p (by linarith [hp.2.2.2.2.1])).2 (mem_tubeStrip_fifty_of_mem_tubeStrip_one g hp)

theorem thirty_lt_norm_of_thirty_lt_abs_fst {a b : ℝ} (h : 30 < |a|) : 30 < ‖((a, b) : ℝ × ℝ)‖ := by
  rw [Prod.norm_mk, Real.norm_eq_abs]; exact lt_max_of_lt_left h

end MonopoleEquations.ExtendedCoverCharts
