import MonopoleEquations.RoundFourSphere.WeightedSectionStatements
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace FlatConnectionTriviality
variable {r s : ℕ}

local instance instStarModuleRealQuaternion : StarModule ℝ ℍ := ⟨fun c a => by ext <;> simp⟩

theorem basisVector_flat (i : Fin 4) (x : RealFourSpace) : Frame.flat.basisVector i x = EuclideanSpace.single i 1 := rfl

theorem gaugeTransform_const_zero (c : GaugeAmbientAlgebra r s) : gaugeTransform Frame.flat (fun _ => c) (0 : GaugePotential r s) = 0 := by
  funext x; ext i : 1; simp [gaugeTransform, Frame.directionalDeriv]

theorem gaugeTransform_apply_congr {g : RealFourSpace → GaugeAmbientAlgebra r s} {A A' : GaugePotential r s} {x : RealFourSpace} (h : A x = A' x) :
    gaugeTransform Frame.flat g A x = gaugeTransform Frame.flat g A' x := by
  simp [gaugeTransform, h]

theorem isSmoothUnitaryOn_const {c : GaugeAmbientAlgebra r s} (hc : c ∈ unitary (GaugeAmbientAlgebra r s)) (U : Set RealFourSpace) :
    IsSmoothUnitaryOn (fun _ : RealFourSpace => c) U := ⟨contDiffOn_const, fun _ _ => hc⟩

theorem isSmoothUnitaryOn_mul {g h : RealFourSpace → GaugeAmbientAlgebra r s} {U : Set RealFourSpace} (hg : IsSmoothUnitaryOn g U) (hh : IsSmoothUnitaryOn h U) :
    IsSmoothUnitaryOn (fun x => g x * h x) U :=
  ⟨hg.contDiffOn.mul hh.contDiffOn, fun x hx => Submonoid.mul_mem _ (hg.mem_unitary x hx) (hh.mem_unitary x hx)⟩

theorem isSmoothUnitaryOn_star {g : RealFourSpace → GaugeAmbientAlgebra r s} {U : Set RealFourSpace} (hg : IsSmoothUnitaryOn g U) :
    IsSmoothUnitaryOn (fun x => star (g x)) U :=
  ⟨(starL' ℝ : GaugeAmbientAlgebra r s ≃L[ℝ] GaugeAmbientAlgebra r s).contDiff.comp_contDiffOn hg.contDiffOn,
    fun x hx => Unitary.star_mem (hg.mem_unitary x hx)⟩

theorem isSmoothUnitaryOn_of_univ {g : RealFourSpace → GaugeAmbientAlgebra r s} {U : Set RealFourSpace} (hg : IsSmoothUnitaryOn g univ) : IsSmoothUnitaryOn g U :=
  ⟨hg.contDiffOn.mono (subset_univ _), fun x _ => hg.mem_unitary x (mem_univ _)⟩

theorem gaugeTransform_const_mul_eq_zero [Fact CurvatureGaugeCovariant] {A : GaugePotential r s} {h : RealFourSpace → GaugeAmbientAlgebra r s} {c : GaugeAmbientAlgebra r s}
    (hA : ContDiff ℝ ∞ A) (hh : IsSmoothUnitaryOn h univ) (hc : c ∈ unitary (GaugeAmbientAlgebra r s))
    (h0 : gaugeTransform Frame.flat h A = 0) : gaugeTransform Frame.flat (fun x => c * h x) A = 0 := by
  have hG := (Fact.out : CurvatureGaugeCovariant) r s Frame.flat univ A h (Frame.isSmoothOn_flat isOpen_univ)
    (contDiffOn_univ.2 hA) hh
  funext x
  rw [← hG.2.2.2.1 _ (isSmoothUnitaryOn_const hc univ) (mem_univ x), h0, gaugeTransform_const_zero]

theorem exists_based_gaugeTransform_eq_zero_of_flat [Fact RadialGaugeExistsUnique] [Fact CurvatureGaugeCovariant] {A : GaugePotential r s} (hA : ContDiff ℝ ∞ A)
    (hF : ∀ w, fieldStrength Frame.flat A w = 0) :
    ∃ h : RealFourSpace → GaugeAmbientAlgebra r s, IsSmoothUnitaryOn h univ ∧ h 0 = 1 ∧ gaugeTransform Frame.flat h A = 0 := by
  obtain ⟨hU, -, -, hz⟩ := (Fact.out : RadialGaugeExistsUnique) r s A hA
  have hc : star (segmentParallelTransport A 0 0) ∈ unitary (GaugeAmbientAlgebra r s) := Unitary.star_mem (hU.mem_unitary 0 (mem_univ _))
  exact ⟨fun w => star (segmentParallelTransport A 0 0) * segmentParallelTransport A w 0, isSmoothUnitaryOn_mul (isSmoothUnitaryOn_const hc univ) hU,
    Unitary.star_mul_self_of_mem (hU.mem_unitary 0 (mem_univ _)), gaugeTransform_const_mul_eq_zero hA hU hc (hz hF)⟩

theorem eq_const_of_directionalDeriv_eq_zero {f : RealFourSpace → GaugeAmbientAlgebra r s} (hf : ContDiffOn ℝ ∞ f {0}ᶜ)
    (hd : ∀ x, x ≠ 0 → ∀ i, Frame.flat.directionalDeriv i f x = 0) : ∀ x, x ≠ 0 → f x = f (EuclideanSpace.single 0 1) := by
  have hU : IsOpen ({0}ᶜ : Set RealFourSpace) := isOpen_compl_singleton
  have hc : IsConnected ({0}ᶜ : Set RealFourSpace) := isConnected_compl_singleton_of_one_lt_rank (by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0
  have hdiff : DifferentiableOn ℝ f {0}ᶜ := hf.differentiableOn (by simp)
  have hfd : EqOn (fderiv ℝ f) 0 {0}ᶜ := by
    intro x hx
    have hx' : x ≠ 0 := hx
    show fderiv ℝ f x = 0
    apply ContinuousLinearMap.coe_injective
    refine (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.ext fun i => ?_
    have := hd x hx' i
    simp only [Frame.directionalDeriv, basisVector_flat] at this
    simpa using this
  intro x hx
  exact hU.is_const_of_fderiv_eq_zero hc.isPreconnected hdiff hfd hx (by simp)

theorem exists_basedIsomorphism_trivial_of_flat [Fact RadialGaugeExistsUnique] [Fact CurvatureGaugeCovariant] [Fact FieldStrengthPullbackNaturality] [Fact NegInvPullbackIsConformal] {v : TwoChartConnection r s}
    (hv : v.IsSmoothAntiSelfDual) (h0F : ∀ y, fieldStrength Frame.flat v.potential y = 0) (h1F : ∀ w, fieldStrength Frame.flat v.potentialAtInfinity w = 0) :
    ∃ h0 h1, v.BasedIsomorphism ⟨fun _ => 1, 0, 0⟩ h0 h1 := by
  have hG := (Fact.out : CurvatureGaugeCovariant)
  have hUo : IsOpen ({0}ᶜ : Set RealFourSpace) := isOpen_compl_singleton
  have hfU : Frame.flat.IsSmoothOn {0}ᶜ := Frame.isSmoothOn_flat hUo
  obtain ⟨h0', hu0, -, hz0⟩ := exists_based_gaugeTransform_eq_zero_of_flat hv.contDiff_potential h0F
  obtain ⟨h1, hu1, hb1, hz1⟩ := exists_based_gaugeTransform_eq_zero_of_flat hv.contDiff_potentialAtInfinity h1F
  have hgU : IsSmoothUnitaryOn v.clutchingMap {0}ᶜ := ⟨hv.isClutchingMap.1, hv.isClutchingMap.2⟩
  have hqinv : ContDiffOn ℝ ∞ quaternionNegInv {0}ᶜ :=
    ((Fact.out : NegInvPullbackIsConformal) r s 0 univ isOpen_univ contDiffOn_const).1.1
  have hPC := (Fact.out : FieldStrengthPullbackNaturality) r s Frame.flat Frame.flat {0}ᶜ univ quaternionNegInv (fderiv ℝ quaternionNegInv) v.potentialAtInfinity hfU
    (Frame.isSmoothOn_flat isOpen_univ) hqinv (mapsTo_univ _ _) (fun x _ => by simp [Frame.flat])
    (contDiffOn_univ.2 hv.contDiff_potentialAtInfinity)
  have hB1 : ContDiffOn ℝ ∞ (pullbackPotential v.potentialAtInfinity quaternionNegInv (fderiv ℝ quaternionNegInv)) {0}ᶜ := hPC.1
  have hF1 : ∀ x ∈ ({0}ᶜ : Set RealFourSpace),
      gaugeTransform Frame.flat (h1 ∘ quaternionNegInv) (pullbackPotential v.potentialAtInfinity quaternionNegInv (fderiv ℝ quaternionNegInv)) x = 0 := by
    intro x hx
    rw [← hPC.2.2.2 h1 hu1.contDiffOn hx, hz1]
    ext i : 1
    simp [pullbackPotential]
  have hu1q : IsSmoothUnitaryOn (h1 ∘ quaternionNegInv) {0}ᶜ :=
    ⟨hu1.contDiffOn.comp hqinv (mapsTo_univ _ _), fun x _ => hu1.mem_unitary _ (mem_univ _)⟩
  obtain ⟨κ, hκdef⟩ : ∃ κ : RealFourSpace → GaugeAmbientAlgebra r s, κ = fun x => h0' x * v.clutchingMap x * star (h1 (quaternionNegInv x)) := ⟨_, rfl⟩
  have hκ : IsSmoothUnitaryOn κ {0}ᶜ := by
    rw [hκdef]
    exact isSmoothUnitaryOn_mul (isSmoothUnitaryOn_mul (isSmoothUnitaryOn_of_univ hu0) hgU) (isSmoothUnitaryOn_star hu1q)
  have hκ0 : ∀ x ∈ ({0}ᶜ : Set RealFourSpace), gaugeTransform Frame.flat κ 0 x = 0 := by
    intro x hx
    have e1 : gaugeTransform Frame.flat κ 0 x =
        gaugeTransform Frame.flat κ (gaugeTransform Frame.flat (h1 ∘ quaternionNegInv) (pullbackPotential v.potentialAtInfinity quaternionNegInv (fderiv ℝ quaternionNegInv))) x :=
      gaugeTransform_apply_congr (hF1 x hx).symm
    have e2 := (hG r s Frame.flat {0}ᶜ _ (h1 ∘ quaternionNegInv) hfU hB1 hu1q).2.2.2.1 κ hκ hx
    have e3 : (fun y => κ y * (h1 ∘ quaternionNegInv) y) = fun y => h0' y * v.clutchingMap y := by
      funext y
      rw [hκdef]
      simp only [Function.comp, mul_assoc, Unitary.star_mul_self_of_mem (hu1.mem_unitary _ (mem_univ _)),
        mul_one]
    have e4 := (hG r s Frame.flat {0}ᶜ _ v.clutchingMap hfU hB1 hgU).2.2.2.1 h0' (isSmoothUnitaryOn_of_univ hu0) hx
    have e5 : gaugeTransform Frame.flat v.clutchingMap (pullbackPotential v.potentialAtInfinity quaternionNegInv (fderiv ℝ quaternionNegInv)) x = v.potential x :=
      (hv.potential_eq_gaugeTransform_pullback_of_ne_zero x hx).symm
    rw [e1, e2, e3, ← e4, gaugeTransform_apply_congr e5, hz0]
    rfl
  have hd : ∀ x, x ≠ 0 → ∀ i, Frame.flat.directionalDeriv i κ x = 0 := by
    intro x hx i
    have := (hG r s Frame.flat {0}ᶜ 0 κ hfU contDiffOn_const hκ).2.2.1 x hx i
    rw [this, hκ0 x hx]
    simp
  have hconst := eq_const_of_directionalDeriv_eq_zero hκ.contDiffOn hd
  obtain ⟨k, hkdef⟩ : ∃ k, k = κ (EuclideanSpace.single 0 1) := ⟨_, rfl⟩
  have hk : k ∈ unitary (GaugeAmbientAlgebra r s) := by
    rw [hkdef]
    refine hκ.mem_unitary _ ?_
    simp
  refine ⟨fun y => star k * h0' y, h1,
    ⟨isSmoothUnitaryOn_mul (isSmoothUnitaryOn_const (Unitary.star_mem hk) univ) hu0, hu1, hb1, ?_,
      (gaugeTransform_const_mul_eq_zero hv.contDiff_potential hu0 (Unitary.star_mem hk) hz0).symm, hz1.symm⟩⟩
  intro y hy
  have e := hconst y hy
  rw [← hkdef, hκdef] at e
  have hh := Unitary.star_mul_self_of_mem (hu1.mem_unitary (quaternionNegInv y) (mem_univ _))
  have e' : h0' y * v.clutchingMap y = k * h1 (quaternionNegInv y) := by
    rw [← e]
    simp only [mul_assoc, hh, mul_one]
  show star k * h0' y * v.clutchingMap y = 1 * h1 (quaternionNegInv y)
  rw [mul_assoc, e', ← mul_assoc, Unitary.star_mul_self_of_mem hk, one_mul]

end FlatConnectionTriviality
end MonopoleEquations
