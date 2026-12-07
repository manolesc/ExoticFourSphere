import MonopoleEquations.ThinTubeGluing.TubeFieldFamilies
import MonopoleEquations.BubblingCompactness.SmoothLocalConvergenceAlgebra
import MonopoleEquations.BubblingCompactness.FactorwiseNormalization
import MonopoleEquations.BubblingCompactness.SmoothLocalConvergenceProperties
import MonopoleEquations.BubblingCompactness.UltrafilterSmoothLimit
import MonopoleEquations.BubblingCompactness.UniformContDiffBoundOperations
import MonopoleEquations.BubblingCompactness.UniformContDiffBoundComp
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
import MonopoleEquations.ThinTubeGluing.InhomogeneousGaugeTransform
open scoped ContDiff Topology Quaternion
open Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace ScrewMotionCocycle

theorem complexCoord_complexEmbedding (u : ℂ) : planeComplexCoord (complexEmbedding u) = u := by
  apply Complex.ext <;> simp [planeComplexCoord, complexEmbedding]

theorem contDiff_complexCoord [Fact CoverCoordinateDeckProperties] : ContDiff ℝ ∞ planeComplexCoord := by
  obtain ⟨-, -, -, -, -, -, -, -, h, -⟩ := (Fact.out : CoverCoordinateDeckProperties); exact h

theorem one_mem_ineffectiveKernel [Fact CoverCoordinateDeckProperties] : (1 : GaugeAmbientAlgebra 2 2) ∈ ineffectiveKernel := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h⟩ := (Fact.out : CoverCoordinateDeckProperties); exact h.2.1

theorem mul_comm_of_mem_ineffectiveKernel [Fact CoverCoordinateDeckProperties] {γ : GaugeAmbientAlgebra 2 2} (hγ : γ ∈ ineffectiveKernel) (g : GaugeAmbientAlgebra 2 2) : γ * g = g * γ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h⟩ := (Fact.out : CoverCoordinateDeckProperties)
  exact (h.2.2 γ hγ).2.1 g

theorem eq_of_mem_ineffectiveKernel_of_norm_sub_lt_two [Fact CoverCoordinateDeckProperties] {γ γ' : GaugeAmbientAlgebra 2 2} (hγ : γ ∈ ineffectiveKernel) (hγ' : γ' ∈ ineffectiveKernel) (h : ‖γ - γ'‖ < 2) :
    γ = γ' := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hG⟩ := (Fact.out : CoverCoordinateDeckProperties)
  exact ((hG.2.2 γ hγ).2.2.2.2.1 γ' hγ').2 h

theorem quaternionExpJ_zero : quaternionExpJ 0 = 1 := by ext <;> simp [quaternionExpJ, quaternionMk]

theorem rotationLift_zero (q : GaugeAmbientAlgebra 2 2) : rotationLift 0 q = ((1, 1, q) : SpinGaugeMonoid 2 2) := by
  simp only [rotationLift, neg_zero, zero_div, quaternionExpJ_zero]

theorem contDiff_of_isSmoothUnitaryGauge {k : ℂ → GaugeAmbientAlgebra 2 2} (hk : IsSmoothUnitaryGauge univ k) : ContDiff ℝ ∞ k := contDiffOn_univ.1 hk.contDiffOn

theorem exists_kernel_intertwiner_of_framedDistSeedOrbit_le [Fact StabilizerInIneffectiveKernel] [Fact DeformationOperatorCalculus] [Fact CoverCoordinateDeckProperties] [Fact PlaneLiftCompatibility] [Fact FrameChangeActionProperties] [Fact ConformalCoordChangeCovariance]
    [Fact BranchedCoverMetricProperties] :
    ∃ δ > 0, ∀ (z z' : ℂ → FieldSpace) (h' h'' : GaugeAmbientAlgebra 2 2) (k : ℂ → GaugeAmbientAlgebra 2 2) (u₀ : ℂ),
      ContDiff ℝ ∞ z' → h' ∈ unitary (GaugeAmbientAlgebra 2 2) → h'' ∈ unitary (GaugeAmbientAlgebra 2 2) → IsThreefoldEquivariant h' z → IsThreefoldEquivariant h'' z' →
      IsSmoothUnitaryGauge univ k → z = planarGaugeAction branchedCoverMetric k z' → framedDistSeedOrbit (complexEmbedding u₀) (z' u₀).snd ≤ δ →
      ∃ γ₀ ∈ ineffectiveKernel, ∀ u, star (k u) * h' * k (cubeRootOfUnity * u) = γ₀ * h'' := by
  obtain ⟨δ, hδ, hS⟩ := (Fact.out : StabilizerInIneffectiveKernel)
  refine ⟨δ, hδ, ?_⟩
  intro z z' h' h'' k u₀ hz' hh' hh'' e' e'' hk hzk hd
  obtain ⟨act1, -, -, -, act5, act6, -⟩ := (Fact.out : FrameChangeActionProperties)
  have hq : h' * star h'' ∈ unitary (GaugeAmbientAlgebra 2 2) := mul_mem hh' (Unitary.star_mem hh'')
  have hkc := contDiff_of_isSmoothUnitaryGauge hk
  have hc1 : ∀ u, fieldSymmetryAction (rotationLift (2 * Real.pi / 3) h') (z' (cubeRootOfUnity * u)) = fieldSymmetryAction (1, 1, h' * star h'') (z' u) := by
    intro u
    have hqh : h' * star h'' * h'' = h' := by
      rw [mul_assoc, Unitary.star_mul_self_of_mem hh'', mul_one]
    have hr := act6 0 (2 * Real.pi / 3) (h' * star h'') h''
    rw [zero_add, hqh] at hr
    rw [hr, (act1 _ _ (act5 0 _ hq) (act5 _ h'' hh'')).1, ← e'' u, rotationLift_zero]
  have hup := (Fact.out : PlaneLiftCompatibility) z' hz'
  have hgq : ∀ u, planarGaugeAction branchedCoverMetric (fun _ => h' * star h'') z' u = fieldSymmetryAction (1, 1, h' * star h'') (z' u) := by
    intro u
    have := congrFun (hup.2.2.2.1 (fun _ => h' * star h'') ⟨contDiffOn_const, fun _ _ => hq⟩) (complexEmbedding u)
    simp only [pullback, complexCoord_complexEmbedding] at this
    rw [← this, fieldGaugeTransform_const hq]
    simp [pullback, complexCoord_complexEmbedding]
  have hChg := (Fact.out : BranchedCoverMetricProperties).2.2.1
  have hconf := (Fact.out : ConformalCoordChangeCovariance) univ branchedCoverMetric univ branchedCoverMetric (fun u => cubeRootOfUnity * u) (fun _ => 2 * Real.pi / 3) hChg h' hh' z'
    hz'.contDiffOn
  set P : ℂ → GaugeAmbientAlgebra 2 2 := fun y => h' * k (cubeRootOfUnity * y) * star h' with hPdef
  have hPc : ContDiff ℝ ∞ P :=
    (contDiff_const.mul (hkc.comp (contDiff_const.mul contDiff_id))).mul contDiff_const
  have hPu : ∀ y, P y ∈ unitary (GaugeAmbientAlgebra 2 2) := fun y =>
    mul_mem (mul_mem hh' (hk.mem_unitary _ (mem_univ _))) (Unitary.star_mem hh')
  have hP : IsSmoothUnitaryGauge univ P := ⟨hPc.contDiffOn, fun y _ => hPu y⟩
  set c1 : ℂ → FieldSpace := planarGaugeAction branchedCoverMetric (fun _ => h' * star h'') z' with hc1def
  have hc1e : c1 = fun u => fieldSymmetryAction (1, 1, h' * star h'') (z' u) := funext hgq
  have hc1c : ContDiff ℝ ∞ c1 := by rw [hc1e]; exact (fieldSymmetryAction _).contDiff.comp hz'
  have hzP : z = planarGaugeAction branchedCoverMetric P c1 := by
    funext u
    have hg := (hconf.2 u (mem_univ u)).2.2.2.1 k hk
    simp only [fieldPullback] at hg
    rw [← hzk] at hg
    rw [e' u, ← hg]
    congr 1
    funext y
    rw [hc1e]; simp only [fieldPullback]; exact hc1 y
  set Z' : RealFourSpace → FieldSpace := pullback z' with hZ'
  have hZc : ContDiff ℝ ∞ Z' := hup.1
  have hq1 : IsSmoothUnitaryOn (fun _ : RealFourSpace => h' * star h'') univ := ⟨contDiffOn_const, fun _ _ => hq⟩
  have hPt : IsSmoothUnitaryOn (fun x => P (planeComplexCoord x)) univ := ⟨(hPc.comp contDiff_complexCoord).contDiffOn, fun x _ => hPu _⟩
  have hkt : IsSmoothUnitaryOn (fun x => k (planeComplexCoord x)) univ := ⟨(hkc.comp contDiff_complexCoord).contDiffOn, fun x _ => hk.mem_unitary _ (mem_univ _)⟩
  have hskt : IsSmoothUnitaryOn (fun x => star (k (planeComplexCoord x))) univ :=
    ⟨(starCLM.contDiff.comp (hkc.comp contDiff_complexCoord)).contDiffOn, fun x _ => Unitary.star_mem (hk.mem_unitary _ (mem_univ _))⟩
  have e1 : pullback z = fieldGaugeTransform branchedCoverMetric.orthonormalFrame (fun x => P (planeComplexCoord x)) (pullback c1) := by
    rw [hzP]; exact ((Fact.out : PlaneLiftCompatibility) c1 hc1c).2.2.2.1 P hP |>.symm
  have e2 : pullback c1 = fieldGaugeTransform branchedCoverMetric.orthonormalFrame (fun _ => h' * star h'') Z' :=
    (hup.2.2.2.1 (fun _ => h' * star h'') ⟨contDiffOn_const, fun _ _ => hq⟩).symm
  have e3 : pullback z = fieldGaugeTransform branchedCoverMetric.orthonormalFrame (fun x => k (planeComplexCoord x)) Z' := by
    rw [hzk]; exact (hup.2.2.2.1 k hk).symm
  have hb1 := fieldGaugeTransform_smooth_affine_mul_kernel isOpen_univ hZc.contDiffOn hq1
  have e4 : EqOn (pullback z) (fieldGaugeTransform branchedCoverMetric.orthonormalFrame (fun x => P (planeComplexCoord x) * (h' * star h'')) Z') univ := by
    rw [e1, e2]; exact hb1.2.2.1 _ hPt
  have hgt : IsSmoothUnitaryOn (fun x => P (planeComplexCoord x) * (h' * star h'')) univ :=
    ⟨hPt.contDiffOn.mul contDiffOn_const, fun x _ => mul_mem (hPu _) hq⟩
  have hb2 := fieldGaugeTransform_smooth_affine_mul_kernel isOpen_univ hZc.contDiffOn hgt
  have hb3 := fieldGaugeTransform_smooth_affine_mul_kernel isOpen_univ hZc.contDiffOn hkt
  have e5 : fieldGaugeTransform branchedCoverMetric.orthonormalFrame (fun x => P (planeComplexCoord x) * (h' * star h'')) Z' = fieldGaugeTransform branchedCoverMetric.orthonormalFrame (fun x => k (planeComplexCoord x)) Z' := by
    funext x; rw [← e4 (mem_univ x), e3]
  set g : RealFourSpace → GaugeAmbientAlgebra 2 2 := fun x => star (k (planeComplexCoord x)) * (P (planeComplexCoord x) * (h' * star h'')) with hgdef
  have hgu : IsSmoothUnitaryOn g univ := ⟨hskt.contDiffOn.mul hgt.contDiffOn, fun x _ => mul_mem (hskt.mem_unitary x (mem_univ _))
    (hgt.mem_unitary x (mem_univ _))⟩
  have hfix : EqOn (fieldGaugeTransform branchedCoverMetric.orthonormalFrame g Z') Z' univ := by
    intro x _
    rw [← hb2.2.2.1 _ hskt (mem_univ x), e5, hb3.2.2.1 _ hskt (mem_univ x)]
    have : (fun y => star (k (planeComplexCoord y)) * k (planeComplexCoord y)) = fun _ => (1 : GaugeAmbientAlgebra 2 2) := by
      funext y; exact Unitary.star_mul_self_of_mem (hk.mem_unitary _ (mem_univ _))
    rw [this]
    exact (fieldGaugeTransform_smooth_affine_mul_kernel isOpen_univ hZc.contDiffOn hkt).2.2.2 1 one_mem_ineffectiveKernel (mem_univ x)
  have hd' : framedDistSeedOrbit (complexEmbedding u₀) (Z' (complexEmbedding u₀)).snd ≤ δ := by simp only [hZ', pullback, complexCoord_complexEmbedding]; exact hd
  obtain ⟨γ, hγ, hγx⟩ := hS univ Z' g (complexEmbedding u₀) isOpen_univ isPreconnected_univ hZc.contDiffOn hgu
    (mem_univ _) hd' hfix
  refine ⟨γ, hγ, fun u => ?_⟩
  have hx := hγx (complexEmbedding u) (mem_univ _)
  simp only [hgdef, hPdef, complexCoord_complexEmbedding] at hx
  have e6 : star (k u) * (h' * k (cubeRootOfUnity * u) * star h' * (h' * star h'')) =
      star (k u) * h' * k (cubeRootOfUnity * u) * star h'' := by
    simp only [mul_assoc]
    rw [← mul_assoc (star h') h' (star h''), Unitary.star_mul_self_of_mem hh', one_mul]
  rw [e6] at hx
  calc star (k u) * h' * k (cubeRootOfUnity * u) = star (k u) * h' * k (cubeRootOfUnity * u) * star h'' * h'' := by
        rw [mul_assoc _ (star h''), Unitary.star_mul_self_of_mem hh'', mul_one]
    _ = γ * h'' := by rw [hx]

end ScrewMotionCocycle
end MonopoleEquations
