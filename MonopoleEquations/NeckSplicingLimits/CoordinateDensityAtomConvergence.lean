import MonopoleEquations.NeckSplicingLimits.EnergyDensityConvergence
open scoped ContDiff Topology Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace EnergyConcentrationBounds

theorem tendstoDensityAddAtoms_coordDensity_of_energyDensity [Fact WeakLimitAffineReparametrization] {ι : Type} {l : Filter ι} {r s : ℕ} {e : ι → Frame}
    {A : ι → GaugePotential r s} {z : ι → RealFourSpace} {lam : ι → ℝ} {e' : Frame} {x₀ : RealFourSpace} {R₀ : ℝ} {f : RealFourSpace → ℝ}
    {S : Finset RealFourSpace} {m : RealFourSpace → ℝ} {L₀ : RealFourSpace →L[ℝ] RealFourSpace} (hR₀ : 0 < R₀) (hf : Continuous f)
    (hmeas : TendstoDensityAddAtoms l (fun n y => lam n ^ 4 * antiSelfDualEnergyDensity (e n) (A n) (rescalingMap (e n) (z n) (lam n) (1, 1) y)) f S m)
    (hctl : ∀ᶠ n in l, (e n).IsSmoothOn (ball x₀ R₀) ∧ ContDiffOn ℝ ∞ (A n) (ball x₀ R₀))
    (hmaps : ∀ ρ > 0, ∀ R : ℝ, ∀ᶠ n in l,
      MapsTo (rescalingMap (e n) (z n) (lam n) (1, 1)) (ball 0 R) (ball x₀ ρ))
    (hconv : TendstoSmoothLocally l (ball x₀ R₀) e e') (he' : e'.IsSmoothOn (ball x₀ R₀))
    (hL : Tendsto (fun n => frameLeftRightMulConj (e n) (z n) (1, 1)) l (𝓝 L₀)) (hdet : |L₀.det| * e'.volumeDensity x₀ = 1) :
    TendstoDensityAddAtoms l (fun n y => lam n ^ 4 * |(frameLeftRightMulConj (e n) (z n) (1, 1)).det| *
      antiSelfDualEnergyCoordDensity (e n) (A n) (affineRescale (z n) (lam n) (frameLeftRightMulConj (e n) (z n) (1, 1)) y)) f S m := by
  set ψ := fun n => rescalingMap (e n) (z n) (lam n) (1, 1) with hψ
  have hx : x₀ ∈ ball x₀ R₀ := mem_ball_self hR₀
  have hpos : ∀ R, EventuallyContinuousNonnegOn l (fun n y => lam n ^ 4 * antiSelfDualEnergyDensity (e n) (A n) (ψ n y)) (ball 0 R) := by
    intro R
    filter_upwards [hctl, hmaps R₀ hR₀ R] with n hn hm
    refine ⟨continuousOn_const.mul ((continuousOn_antiSelfDualEnergyDensity hn.1 hn.2).comp (continuous_rescalingMap _ _ _ _).continuousOn hm),
      fun y _ => ?_⟩
    have := antiSelfDualEnergyDensity_nonneg (e n) (A n) (ψ n y)
    have : 0 ≤ lam n ^ 4 * antiSelfDualEnergyDensity (e n) (A n) (ψ n y) := by
      rcases le_total 0 (lam n) with h | h
      · positivity
      · exact mul_nonneg (by positivity) this
    exact this
  have hacont : ∀ R, ∀ᶠ n in l, ContinuousOn
      (fun y => |(frameLeftRightMulConj (e n) (z n) (1, 1)).det| * (e n).volumeDensity (ψ n y)) (ball 0 R) := by
    intro R
    filter_upwards [hctl, hmaps R₀ hR₀ R] with n hn hm
    exact continuousOn_const.mul ((continuousOn_volumeDensity hn.1).comp (continuous_rescalingMap _ _ _ _).continuousOn hm)
  have hid : |(ContinuousLinearMap.id ℝ RealFourSpace).det| = 1 := by
    rw [ContinuousLinearMap.det, ContinuousLinearMap.coe_id, LinearMap.det_id, abs_one]
  have hunif : ∀ R, TendstoUniformlyOn
      (fun n y => |(frameLeftRightMulConj (e n) (z n) (1, 1)).det| * (e n).volumeDensity (ψ n y))
      (fun _ => |(ContinuousLinearMap.id ℝ RealFourSpace).det|) l (ball 0 R) := by
    intro R
    rw [hid, ← hdet]
    refine tendstoUniformlyOn_mul_of_tendsto ((ContinuousLinearMap.continuous_det.abs.tendsto L₀).comp hL) ?_
    intro ε hε
    obtain ⟨ρ, hρ, hv⟩ := exists_ball_abs_volumeDensity_sub_lt hconv he' hx ε hε
    filter_upwards [hv, hmaps ρ hρ R] with n h1 h2 y hy
    exact h1 _ (h2 hy)
  have hinv : (ContinuousLinearMap.id ℝ RealFourSpace).IsInvertible := ⟨ContinuousLinearEquiv.refl ℝ RealFourSpace, rfl⟩
  have h := (Fact.out : WeakLimitAffineReparametrization) ι l (fun n y => lam n ^ 4 * antiSelfDualEnergyDensity (e n) (A n) (ψ n y))
    (fun n y => |(frameLeftRightMulConj (e n) (z n) (1, 1)).det| * (e n).volumeDensity (ψ n y)) f S S m (fun _ => 0) 0
    (fun _ => ContinuousLinearMap.id ℝ RealFourSpace) (ContinuousLinearMap.id ℝ RealFourSpace) hpos hf hmeas
    tendsto_const_nhds tendsto_const_nhds hinv hacont hunif (fun y => by simp)
  have e1 : (fun n y => |(frameLeftRightMulConj (e n) (z n) (1, 1)).det| * (e n).volumeDensity (ψ n y) *
      (lam n ^ 4 * antiSelfDualEnergyDensity (e n) (A n) (ψ n ((fun _ => (0 : RealFourSpace)) n + (fun _ => ContinuousLinearMap.id ℝ RealFourSpace) n y)))) =
      fun n y => lam n ^ 4 * |(frameLeftRightMulConj (e n) (z n) (1, 1)).det| *
        antiSelfDualEnergyCoordDensity (e n) (A n) (affineRescale (z n) (lam n) (frameLeftRightMulConj (e n) (z n) (1, 1)) y) := by
    funext n y
    simp only [zero_add, ContinuousLinearMap.id_apply, antiSelfDualEnergyCoordDensity, hψ]
    rw [show affineRescale (z n) (lam n) (frameLeftRightMulConj (e n) (z n) (1, 1)) y = rescalingMap (e n) (z n) (lam n) (1, 1) y from rfl]
    ring
  have e2 : (fun y => |(ContinuousLinearMap.id ℝ RealFourSpace).det| * f (0 + ContinuousLinearMap.id ℝ RealFourSpace y)) = f := by
    funext y; simp [hid]
  have e3 : (fun y => m (0 + ContinuousLinearMap.id ℝ RealFourSpace y)) = m := by funext y; simp
  rw [e1, e2, e3] at h
  exact h

end EnergyConcentrationBounds
end MonopoleEquations
