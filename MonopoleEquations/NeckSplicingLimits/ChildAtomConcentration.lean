import MonopoleEquations.NeckSplicingLimits.ChildAtomDensityContinuity
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ChildAtomRescaling
variable {r s : ℕ}

theorem det_id : (ContinuousLinearMap.id ℝ RealFourSpace).det = 1 := LinearMap.det_id

theorem isConcentratingEnergyAtomAt_childAtom [Fact ChartLimitMassIdentity] [Fact WeakLimitAffineReparametrization] [Fact CoordinatePotentialComparison] [Fact EnergyDensityProperties] {V : Type}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (P : QuaternionicRepresentation r s V)
    (τ : GaugeFactor r s → ℝ) (hP : P.IsQuaternionicUnitary) {ι : Type} (l : Ultrafilter ι) {C : ℕ → ℝ → ℝ} {K : ℕ → ℝ}
    {e : ι → Frame} {A : ι → GaugePotential r s} {j : ι → ℕ → RealFourSpace → ℝ} {x₀ : RealFourSpace} {R₀ : ℝ} {e' : Frame}
    (hL : ControlledFamilyOnBall (l : Filter ι) C K e A j x₀ R₀ e') {a : EnergyAtom ι} {v : BubbleNode ι r s}
    (hv : ResolvesAtom (l : Filter ι) e A j x₀ a v) : ∀ w ∈ v.bubblePoints, IsConcentratingEnergyAtomAt (l : Filter ι) e A x₀ (v.childAtom e w) := by
  intro w hw
  have hR₀ : 0 < R₀ := hL.radius_pos_and_le_one.1
  have hx₀ : x₀ ∈ ball x₀ R₀ := mem_ball_self hR₀
  obtain ⟨hShr, hdet1, -, hmaps, -⟩ := (Fact.out : CoordinatePotentialComparison).2 r s V P τ hP ι l (ball x₀ R₀) e e' A v.center
    v.scale v.rotation x₀ hL.smoothOn_limitFrame hx₀ hL.tendstoSmoothLocally_frames (hL.eventually_controlled.mono fun n hn => hn.contDiffOn) hv.isBlowUpSequenceAt
  obtain ⟨-, hsm, -, -, -, -, hint, -⟩ := (Fact.out : EnergyDensityProperties) r s V P τ hP v.limitConnection hv.limit_isSmoothAntiSelfDual
  have hcont : Continuous v.limitConnection.energyDensity := hsm.continuous
  have hsmE : ∀ᶠ n in (l : Filter ι), (e n).IsSmoothOn (ball x₀ R₀) ∧ ContDiffOn ℝ ∞ (A n) (ball x₀ R₀) :=
    hL.eventually_controlled.mono fun n hn => ⟨(hn.jetDensityInequalities 0).frame_isSmoothOn, hn.contDiffOn⟩
  let m : RealFourSpace → ℝ := fun w => 8 * Real.pi ^ 2 * v.charge w
  let u : ι → RealFourSpace → ℝ := fun n y => v.scale n ^ 4 * antiSelfDualEnergyDensity (e n) (A n) (rescalingMap (e n) (v.center n) (v.scale n) v.rotation y)
  let a' : ι → RealFourSpace → ℝ := fun n y =>
    |(frameLeftRightMulConj (e n) (v.center n) v.rotation).det| * (e n).volumeDensity (rescalingMap (e n) (v.center n) (v.scale n) v.rotation y)
  have hPos : ∀ R, EventuallyContinuousNonnegOn (l : Filter ι) u (ball 0 R) := by
    intro R
    filter_upwards [hmaps R₀ hR₀ R, hsmE] with n hn hs
    refine ⟨continuousOn_const.mul ((continuousOn_antiSelfDualEnergyDensity hs.1 hs.2).comp (continuous_rescalingMap _ _ _ _).continuousOn hn.2),
      fun x _ => mul_nonneg (by have := (hv.isBlowUpSequenceAt.scale_pos n).le; positivity) (antiSelfDualEnergyDensity_nonneg _ _ _)⟩
  have hacont : ∀ R, ∀ᶠ n in (l : Filter ι), ContinuousOn (a' n) (ball 0 R) := by
    intro R
    filter_upwards [hmaps R₀ hR₀ R, hsmE] with n hn hs
    exact continuousOn_const.mul ((continuousOn_volumeDensity hs.1).comp (continuous_rescalingMap _ _ _ _).continuousOn hn.2)
  obtain ⟨ρ, hρ, hρe⟩ := exists_eventually_norm_sub_le_of_tendstoSmoothLocally hL.tendstoSmoothLocally_frames hx₀
  have he' : ContinuousAt e' x₀ :=
    hL.smoothOn_limitFrame.contDiffOn.continuousOn.continuousAt (hL.smoothOn_limitFrame.isOpen.mem_nhds hx₀)
  have hdet : (e' x₀).det ≠ 0 := det_ne_zero_of_isInvertible (hL.smoothOn_limitFrame.isInvertible x₀ hx₀)
  have hunif : ∀ R, TendstoUniformlyOn a' (fun _ => |(ContinuousLinearMap.id ℝ RealFourSpace).det|)
      (l : Filter ι) (ball 0 R) := by
    intro R
    have h := tendstoUniformlyOn_abs_det_mul_volumeDensity (ψ := fun n => rescalingMap (e n) (v.center n) (v.scale n) v.rotation) (R := R) hShr.tendsto_linearPart hρ hρe he'
      (fun δ hδ => (hmaps δ hδ R).mono fun n hn => hn.2) hdet
    rw [hdet1] at h
    rw [det_id, abs_one]
    exact h
  have hMR := (Fact.out : WeakLimitAffineReparametrization) ι l u a' v.limitConnection.energyDensity v.bubblePoints v.bubblePoints m (fun _ => 0) 0
    (fun _ => ContinuousLinearMap.id ℝ RealFourSpace) (ContinuousLinearMap.id ℝ RealFourSpace) hPos hcont hv.tendstoDensityAddAtoms
    tendsto_const_nhds tendsto_const_nhds ⟨ContinuousLinearEquiv.refl ℝ RealFourSpace, rfl⟩ hacont hunif
    (fun y => by simp)
  have hMC : TendstoDensityAddAtoms (l : Filter ι) (fun n y => v.scale n ^ 4 * |(frameLeftRightMulConj (e n) (v.center n) v.rotation).det| *
      antiSelfDualEnergyCoordDensity (e n) (A n) (affineRescale (v.center n) (v.scale n) (frameLeftRightMulConj (e n) (v.center n) v.rotation) y)) v.limitConnection.energyDensity v.bubblePoints m := by
    have e1 : (fun n y => v.scale n ^ 4 * |(frameLeftRightMulConj (e n) (v.center n) v.rotation).det| *
        antiSelfDualEnergyCoordDensity (e n) (A n) (affineRescale (v.center n) (v.scale n) (frameLeftRightMulConj (e n) (v.center n) v.rotation) y)) =
        fun n y => a' n y * u n ((fun _ => (0 : RealFourSpace)) n + (fun _ => ContinuousLinearMap.id ℝ RealFourSpace) n y) := by
      funext n y
      have hr : affineRescale (v.center n) (v.scale n) (frameLeftRightMulConj (e n) (v.center n) v.rotation) y = rescalingMap (e n) (v.center n) (v.scale n) v.rotation y := rfl
      simp only [hr, zero_add, ContinuousLinearMap.id_apply, a', u, antiSelfDualEnergyCoordDensity]
      ring
    have e2 : (fun y => |(ContinuousLinearMap.id ℝ RealFourSpace).det| * v.limitConnection.energyDensity (0 + ContinuousLinearMap.id ℝ RealFourSpace y)) =
        v.limitConnection.energyDensity := by funext y; simp [det_id]
    have e3 : (fun y => m (0 + ContinuousLinearMap.id ℝ RealFourSpace y)) = m := by funext y; simp
    rw [e1]; rw [e2, e3] at hMR; exact hMR
  have hPd : EventuallyContinuousNonnegOn (l : Filter ι) (fun n => antiSelfDualEnergyCoordDensity (e n) (A n)) (ball x₀ R₀) := by
    filter_upwards [hsmE] with n hs
    exact ⟨(continuousOn_antiSelfDualEnergyDensity hs.1 hs.2).mul (continuousOn_volumeDensity hs.1), fun x _ => antiSelfDualEnergyCoordDensity_nonneg _ _ _⟩
  have hMI := (Fact.out : ChartLimitMassIdentity) ι l (fun n => antiSelfDualEnergyCoordDensity (e n) (A n)) v.center v.scale
    (fun n => frameLeftRightMulConj (e n) (v.center n) v.rotation) x₀ (frameLeftRightMulConj e' x₀ v.rotation) R₀ v.limitConnection.energyDensity v.bubblePoints m hR₀ hPd hShr hcont hint hMC
  refine ⟨?_, ?_, (hv.charge_pos_and_lt w hw).1, (hMI.1 w hw).2⟩
  · have h1 : Tendsto (fun n => (frameLeftRightMulConj (e n) (v.center n) v.rotation) w) (l : Filter ι) (𝓝 ((frameLeftRightMulConj e' x₀ v.rotation) w)) :=
      ((ContinuousLinearMap.apply ℝ RealFourSpace w).continuous.tendsto _).comp hShr.tendsto_linearPart
    have := hShr.tendsto_center.add (hShr.tendsto_scale_zero.smul h1)
    rw [zero_smul, add_zero] at this
    exact this
  · exact (hv.isBlowUpSequenceAt.tendsto_scale_zero.eventually (eventually_le_nhds one_pos)).mono fun n hn => ⟨hv.isBlowUpSequenceAt.scale_pos n, hn⟩

end ChildAtomRescaling
end MonopoleEquations
