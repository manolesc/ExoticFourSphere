import MonopoleEquations.RoundFourSphere.EnergyCenterSymmetry
import MonopoleEquations.RoundFourSphere.ClutchingConjugateRayLimit
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ClutchingConjugateDecay
variable {r s : ℕ}

theorem energy_pullbackSimilarity_eq [Fact SimilarityPullbackLaws] (v : TwoChartConnection r s) (hv : v.IsSmoothAntiSelfDual) (v' : TwoChartConnection r s) (c0 : RealFourSpace)
    (hA : v'.potential = pullbackSimilarity v.potential c0 1) : v'.energy = v.energy := by
  have hen : ∀ y, v'.energyDensity y = v.energyDensity (quaternionAffineMap c0 1 y) := fun y => by
    show ‖antiSelfDualFieldStrength Frame.flat v'.potential y‖ ^ 2 = ‖antiSelfDualFieldStrength Frame.flat v.potential (quaternionAffineMap c0 1 y)‖ ^ 2
    rw [hA, ((((Fact.out : SimilarityPullbackLaws) r s v.potential c0 1).2.2.2.1 univ isOpen_univ
      hv.contDiff_potential.contDiffOn).2.1 y (mem_univ _)).1]
    simp
  have cv := (((Fact.out : SimilarityPullbackLaws) r s v.potential c0 1).2.2.2.2 ℝ v.energyDensity one_ne_zero).2
  simp only [TwoChartConnection.energy, hen]
  rw [← cv]; simp

theorem framedAntiSelfDualFieldStrength_leftRightMul_eq [Fact FramingAtInfinityProperties] [Fact SegmentTransportProperties] [Fact SimilarityPullbackLaws] [Fact CurvatureGaugeCovariant] [Fact NegInvPullbackIsConformal] [Fact FactorwiseNormalizeIsSmoothRetraction]
    (v : TwoChartConnection r s) (hv : v.IsSmoothAntiSelfDual) {c : RealFourSpace} {h : ℍ} (hh : ‖h‖ = 1) {k : RealFourSpace → GaugeAmbientAlgebra r s}
    (hk : IsSmoothUnitaryOn k univ) (hA : ∀ y, v.potential y = gaugeTransform Frame.flat k
      (pullbackPotential v.potential (fun y => c + (1 : ℝ) • leftRightMulCLM h 1 y) fun _ => (1 : ℝ) • leftRightMulCLM h 1) y)
    (h0 : ∀ θ : RealFourSpace, ‖θ‖ = 1 → v.transportFromInfinity 0 θ = k 0 * v.transportFromInfinity c (leftRightMulCLM h 1 θ))
    (hc : c = energyCenter v - leftRightMulCLM h 1 (energyCenter v)) (v' : TwoChartConnection r s) (hvA : v'.potential = pullbackSimilarity v.potential (energyCenter v) 1)
    (hvinf : ∀ Y θ, θ ≠ 0 → v'.transportFromInfinity Y θ = v.transportFromInfinity (quaternionAffineMap (energyCenter v) 1 Y) (leftRightMulCLM 1 1 θ))
    (y : RealFourSpace) (hy : y ≠ 0) : v'.framedAntiSelfDualFieldStrength (leftRightMulCLM h 1 y) = v'.framedAntiSelfDualFieldStrength y := by
  set c0 := energyCenter v
  have hA' : v.potential = gaugeTransform Frame.flat k (pullbackSimilarity v.potential c h) := funext fun y => by
    rw [hA y]; simp only [one_smul]; rfl
  have hkey := transportFromInfinity_eq_of_symmetry v hv hh hk hA' h0
  have hm : ∀ y, quaternionAffineMap c h (c0 + y) = c0 + leftRightMulCLM h 1 y := fun y => by
    rw [hc]; simp only [quaternionAffineMap, map_add]; abel
  have hPQ := (((Fact.out : SimilarityPullbackLaws) r s v.potential c h).2.2.2.1 univ isOpen_univ hv.contDiff_potential.contDiffOn)
  have hsm : ContDiffOn ℝ ∞ (pullbackSimilarity v.potential c h) univ := by simpa using hPQ.1
  have hfM : ∀ z, antiSelfDualFieldStrength Frame.flat v.potential z =
      selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction (k z)) (antiSelfDualFieldStrength Frame.flat v.potential (quaternionAffineMap c h z)) := fun z => by
    conv_lhs => rw [hA']
    rw [antiSelfDualFieldStrength_gaugeTransform isOpen_univ hsm hk (mem_univ z), (hPQ.2.1 z (mem_univ _)).1, hh, one_pow, one_smul]
  have hPQ' := (((Fact.out : SimilarityPullbackLaws) r s v.potential c0 1).2.2.2.1 univ isOpen_univ hv.contDiff_potential.contDiffOn)
  have hfM' : ∀ z, antiSelfDualFieldStrength Frame.flat v'.potential z = antiSelfDualFieldStrength Frame.flat v.potential (c0 + z) := fun z => by
    rw [hvA, (hPQ'.2.1 z (mem_univ _)).1]
    simp [quaternionAffineMap, leftRightMulCLM_one_one]
  have hinf' : ∀ Y θ, θ ≠ 0 → v'.transportFromInfinity Y θ = v.transportFromInfinity (c0 + Y) θ := fun Y θ hθ => by
    rw [hvinf Y θ hθ]; simp [quaternionAffineMap, leftRightMulCLM_one_one]
  have hny : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  set θ := ‖y‖⁻¹ • y with hθdef
  have hθ : ‖θ‖ = 1 := by rw [hθdef, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hny]
  have hθ0 : θ ≠ 0 := by rintro h0; rw [h0, norm_zero] at hθ; exact zero_ne_one hθ
  have hLθ : ‖leftRightMulCLM h 1 θ‖ = 1 := by rw [norm_leftRightMulCLM_apply, hh, hθ]; simp
  have hLθ0 : leftRightMulCLM h 1 θ ≠ 0 := by rintro h0; rw [h0, norm_zero] at hLθ; exact zero_ne_one hLθ
  have hLy : ‖leftRightMulCLM h 1 y‖ = ‖y‖ := by rw [norm_leftRightMulCLM_apply, hh]; simp
  have hdir : ‖leftRightMulCLM h 1 y‖⁻¹ • leftRightMulCLM h 1 y = leftRightMulCLM h 1 θ := by rw [hLy, hθdef, map_smul]
  have hkz := hk.mem_unitary (c0 + y) (mem_univ _)
  show selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction (star (v'.transportFromInfinity (leftRightMulCLM h 1 y) (‖leftRightMulCLM h 1 y‖⁻¹ • leftRightMulCLM h 1 y))))
      (antiSelfDualFieldStrength Frame.flat v'.potential (leftRightMulCLM h 1 y)) =
    selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction (star (v'.transportFromInfinity y (‖y‖⁻¹ • y)))) (antiSelfDualFieldStrength Frame.flat v'.potential y)
  rw [hdir, ← hθdef, hinf' _ _ hLθ0, hinf' _ _ hθ0, hfM', hfM', hkey (c0 + y) θ hθ, hfM (c0 + y), hm]
  ext1 a
  simp only [selfDualTensorMap_one_apply]
  rw [adjointAction_adjointAction, star_mul, mul_assoc, Unitary.star_mul_self_of_mem hkz, mul_one]

end ClutchingConjugateDecay

theorem similaritySymmetriesFinite_holds [Fact FramingAtInfinityProperties] [Fact EnergyDensityProperties] [Fact ExistsSimilarityPullbackConnection] [Fact SimilarityPullbackLaws] [Fact SegmentTransportProperties] [Fact RotationInvariantConnectionEnergyZero]
    [Fact InfiniteStabilizerHasInfinitesimalGenerator] [Fact CurvatureGaugeCovariant] [Fact FactorwiseNormalizeIsSmoothRetraction] [Fact NegInvPullbackIsConformal] : SimilaritySymmetriesFinite := by
  intro r s v hv hm
  apply Set.Finite.of_finite_image (f := fun w : RealFourSpace × ℝ × ℍ => w.2.2)
  · by_contra hinf
    obtain ⟨v', hv', hvA, hvinf⟩ := (Fact.out : ExistsSimilarityPullbackConnection) r s v hv (ClutchingConjugateDecay.energyCenter v) 1 one_ne_zero
    have hrot := (Fact.out : RotationInvariantConnectionEnergyZero) r s v' hv'
    have hsub : (fun w : RealFourSpace × ℝ × ℍ => w.2.2) '' {w : RealFourSpace × ℝ × ℍ | 0 < w.2.1 ∧ ‖w.2.2‖ = 1 ∧
        ∃ h : RealFourSpace → GaugeAmbientAlgebra r s, IsSmoothUnitaryOn h univ ∧
        (∀ y, v.potential y = gaugeTransform Frame.flat h
          (pullbackPotential v.potential (fun y => w.1 + w.2.1 • leftRightMulCLM w.2.2 1 y) fun _ => w.2.1 • leftRightMulCLM w.2.2 1) y) ∧
        ∀ θ, ‖θ‖ = 1 → v.transportFromInfinity 0 θ = h 0 * v.transportFromInfinity w.1 (leftRightMulCLM w.2.2 1 θ)} ⊆
        {h : ℍ | ‖h‖ = 1 ∧ ∀ y, y ≠ 0 → v'.framedAntiSelfDualFieldStrength (leftRightMulCLM h 1 y) = v'.framedAntiSelfDualFieldStrength y} := by
      rintro _ ⟨⟨c, l, h⟩, ⟨hl, hh, k, hk, hA, h0⟩, rfl⟩
      obtain ⟨rfl, hc⟩ := ClutchingConjugateDecay.scale_eq_one_and_fixes_energyCenter_of_symmetry v hv hm hl hh hk hA
      exact ⟨hh, ClutchingConjugateDecay.framedAntiSelfDualFieldStrength_leftRightMul_eq v hv hh hk hA h0 hc v' hvA hvinf⟩
    obtain ⟨I, hI0, hIre, hIf⟩ := (Fact.out : InfiniteStabilizerHasInfinitesimalGenerator) (SelfDualTensor (InfinitesimalGaugeAlgebra r s)) v'.framedAntiSelfDualFieldStrength
      (hrot.1.differentiableOn (by simp)) (Set.Infinite.mono hsub hinf)
    have h0 := hrot.2 I hI0 hIre hIf
    rw [ClutchingConjugateDecay.energy_pullbackSimilarity_eq v hv v' _ hvA] at h0
    linarith
  · rintro ⟨c, l, h⟩ ⟨hl, hh, k, hk, hA, h0⟩ ⟨c', l', h'⟩ ⟨hl', hh', k', hk', hA', h0'⟩ he
    simp only at he
    subst he
    obtain ⟨rfl, hc⟩ := ClutchingConjugateDecay.scale_eq_one_and_fixes_energyCenter_of_symmetry v hv hm hl hh hk hA
    obtain ⟨rfl, hc'⟩ := ClutchingConjugateDecay.scale_eq_one_and_fixes_energyCenter_of_symmetry v hv hm hl' hh hk' hA'
    simp only at hc hc'
    rw [hc, hc']

instance instFactFramedMapProperties
    [Fact FramingAtInfinityProperties] [Fact EnergyDensityProperties] [Fact ExistsSimilarityPullbackConnection] [Fact SimilarityPullbackLaws] [Fact SegmentTransportProperties] [Fact RotationInvariantConnectionEnergyZero]
    [Fact InfiniteStabilizerHasInfinitesimalGenerator] [Fact CurvatureGaugeCovariant] [Fact FactorwiseNormalizeIsSmoothRetraction] [Fact NegInvPullbackIsConformal] : Fact SimilaritySymmetriesFinite := ⟨similaritySymmetriesFinite_holds⟩

end MonopoleEquations
