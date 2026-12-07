import MonopoleEquations.NeckSplicingLimits.AffinePullbackNeckGauges
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace NeckTransitionShellBounds
variable {r s : ℕ}

section
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
theorem cotangentTensorMap_id_apply (D : RealFourSpace →L[ℝ] RealFourSpace) (a : CotangentTensor W) (m : Fin 4) :
    pullbackTensorMap D (ContinuousLinearMap.id ℝ W) a m = ∑ j, D (EuclideanSpace.single m 1) j • a j := by
  simp [pullbackTensorMap, piLpProj, piLpCLM]

theorem norm_cotangentTensorMap_id_le (D : RealFourSpace →L[ℝ] RealFourSpace) (a : CotangentTensor W) :
    ‖pullbackTensorMap D (ContinuousLinearMap.id ℝ W) a‖ ≤ 2 * (‖D‖ * ‖a‖) := by
  have h1 : ∀ m, ‖pullbackTensorMap D (ContinuousLinearMap.id ℝ W) a m‖ ≤ ‖D‖ * ‖a‖ := by
    intro m
    rw [cotangentTensorMap_id_apply]
    set d := D (EuclideanSpace.single m 1) with hd
    have hn : ‖d‖ ≤ ‖D‖ := by
      have := D.le_opNorm (EuclideanSpace.single m 1)
      simpa using this
    calc _ ≤ ∑ j, ‖d j • a j‖ := norm_sum_le _ _
      _ = ∑ j, ‖d j‖ * ‖a j‖ := by simp only [norm_smul]
      _ ≤ √(∑ j, ‖d j‖ ^ 2) * √(∑ j, ‖a j‖ ^ 2) := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ = ‖d‖ * ‖a‖ := by rw [EuclideanSpace.norm_eq d, PiLp.norm_eq_of_L2 a]
      _ ≤ ‖D‖ * ‖a‖ := by gcongr
  rw [PiLp.norm_eq_of_L2]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  calc _ ≤ ∑ m : Fin 4, (‖D‖ * ‖a‖) ^ 2 := by
        refine Finset.sum_le_sum fun m _ => ?_
        gcongr
        exact h1 m
    _ = _ := by simp; ring
end

theorem norm_pullbackPotential_le (A : GaugePotential r s) (χ : RealFourSpace → RealFourSpace) (O : RealFourSpace → RealFourSpace →L[ℝ] RealFourSpace) (x : RealFourSpace) :
    ‖pullbackPotential A χ O x‖ ≤ 2 * (‖O x‖ * ‖A (χ x)‖) := norm_cotangentTensorMap_id_le _ _

theorem flat_isSmoothOn {V : Set RealFourSpace} (hV : IsOpen V) : Frame.flat.IsSmoothOn V :=
  ⟨hV, contDiffOn_const, fun _ _ => ⟨ContinuousLinearEquiv.refl ℝ RealFourSpace, rfl⟩⟩

theorem gaugeTransform_congr_of_eventuallyEq (e : Frame) {g g' : RealFourSpace → GaugeAmbientAlgebra r s} {A : GaugePotential r s} {x : RealFourSpace} (h : g =ᶠ[𝓝 x] g') :
    gaugeTransform e g A x = gaugeTransform e g' A x := by
  simp only [gaugeTransform, Frame.directionalDeriv, h.fderiv_eq, h.eq_of_nhds]

theorem gaugeTransform_congr_of_eq_apply (e : Frame) (g : RealFourSpace → GaugeAmbientAlgebra r s) {A A' : GaugePotential r s} {y : RealFourSpace} (h : A y = A' y) :
    gaugeTransform e g A y = gaugeTransform e g A' y := by
  simp only [gaugeTransform, h]

def starCLM (r s : ℕ) : GaugeAmbientAlgebra r s →L[ℝ] GaugeAmbientAlgebra r s := LinearMap.toContinuousLinearMap
  { toFun := star
    map_add' := star_add
    map_smul' := fun c a => by
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
      · change star (c • a.1 i) = c • star (a.1 i)
        ext <;> simp
      · change star (c • a.2 i) = c • star (a.2 i)
        apply Complex.ext <;> simp }

theorem isSmoothUnitaryOn_mono {g : RealFourSpace → GaugeAmbientAlgebra r s} {V V' : Set RealFourSpace} (hg : IsSmoothUnitaryOn g V') (h : V ⊆ V') : IsSmoothUnitaryOn g V :=
  ⟨hg.contDiffOn.mono h, fun x hx => hg.mem_unitary x (h hx)⟩

theorem isSmoothUnitaryOn_comp_mul_star {V V' : Set RealFourSpace} {σ h : RealFourSpace → GaugeAmbientAlgebra r s} {χ : RealFourSpace → RealFourSpace} (hσ : IsSmoothUnitaryOn σ V')
    (hh : IsSmoothUnitaryOn h V) (hχ : ContDiffOn ℝ ∞ χ V) (hm : MapsTo χ V V') :
    IsSmoothUnitaryOn (fun x => σ (χ x) * star (h x)) V :=
  ⟨(hσ.contDiffOn.comp hχ hm).mul
      ((starCLM r s).contDiff.comp_contDiffOn hh.contDiffOn),
    fun x hx => Submonoid.mul_mem _ (hσ.mem_unitary _ (hm hx)) (Unitary.star_mem (hh.mem_unitary x hx))⟩

theorem gaugeTransform_comp_mul_star_eq_pullbackPotential [Fact CurvatureGaugeCovariant] [Fact FieldStrengthPullbackNaturality] {A A₂ : GaugePotential r s} {χ : RealFourSpace → RealFourSpace}
    {h σ : RealFourSpace → GaugeAmbientAlgebra r s} {V V' : Set RealFourSpace} (hV : IsOpen V) (hV' : IsOpen V')
    (hχ : ContDiffOn ℝ ∞ χ V) (hm : MapsTo χ V V') (hA : ContDiffOn ℝ ∞ A V') (hσ : IsSmoothUnitaryOn σ V')
    (hh : IsSmoothUnitaryOn h V) (hA₂ : EqOn A₂ (gaugeTransform Frame.flat h (pullbackPotential A χ (fderiv ℝ χ))) V) :
    ∀ x ∈ V, gaugeTransform Frame.flat (fun y => σ (χ y) * star (h y)) A₂ x =
      pullbackPotential (gaugeTransform Frame.flat σ A) χ (fderiv ℝ χ) x := by
  intro x hx
  have hP := (Fact.out : FieldStrengthPullbackNaturality) r s Frame.flat Frame.flat V V' χ (fderiv ℝ χ) A (flat_isSmoothOn hV)
    (flat_isSmoothOn hV') hχ hm (fun _ _ => by ext1 v; simp [Frame.flat]) hA
  have hG := (Fact.out : CurvatureGaugeCovariant) r s Frame.flat V (pullbackPotential A χ (fderiv ℝ χ)) h (flat_isSmoothOn hV) hP.1 hh
  have hσ₂ := isSmoothUnitaryOn_comp_mul_star hσ hh hχ hm
  rw [gaugeTransform_congr_of_eq_apply _ _ (hA₂ hx), hG.2.2.2.1 _ hσ₂ hx, hP.2.2.2 σ hσ.contDiffOn hx]
  apply gaugeTransform_congr_of_eventuallyEq
  filter_upwards [hV.mem_nhds hx] with y hy
  rw [mul_assoc, (Unitary.mem_iff.1 (hh.mem_unitary y hy)).1, mul_one]
  rfl

end NeckTransitionShellBounds
end MonopoleEquations
