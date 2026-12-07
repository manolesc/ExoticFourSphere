import MonopoleEquations.RoundFourSphere.WeightedSectionStatements
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
import MonopoleEquations.ConnectionsAndCurvature.LeftRightMulDoubleCover
import MonopoleEquations.BubblingCompactness.GaugeCovariance
import MonopoleEquations.BubblingCompactness.GaugeInvarianceProperties
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace SimilarityOrbitCurves
variable {r s : ℕ}

def zeroSpaceRep (r s : ℕ) : QuaternionicRepresentation r s (EuclideanSpace ℝ (Fin 0)) := ⟨0, fun _ => 0⟩

theorem zeroSpaceRep_isQuaternionicUnitary : (zeroSpaceRep r s).IsQuaternionicUnitary where
  quaternionMul_one := ContinuousLinearMap.ext fun _ => Subsingleton.elim _ _
  quaternionMul_mul := fun _ _ => ContinuousLinearMap.ext fun _ => Subsingleton.elim _ _
  inner_quaternionMul_left := by intros; simp [zeroSpaceRep]
  contDiff_groupAction := contDiff_const
  groupAction_one := ContinuousLinearMap.ext fun _ => Subsingleton.elim _ _
  groupAction_mul := fun _ _ => ContinuousLinearMap.ext fun _ => Subsingleton.elim _ _
  inner_groupAction_left := by intros; simp [zeroSpaceRep]
  groupAction_commute_quaternionMul := fun _ _ => ContinuousLinearMap.ext fun _ => Subsingleton.elim _ _

theorem integrable_energyDensity_and_moments [Fact EnergyDensityProperties] (v : TwoChartConnection r s) (hv : v.IsSmoothAntiSelfDual) : Integrable v.energyDensity ∧
    Integrable (fun y => v.energyDensity y • y) ∧ Integrable (fun y => v.energyDensity y * ‖y‖ ^ 2) := by
  have h := (Fact.out : EnergyDensityProperties) r s _ (zeroSpaceRep r s) (fun _ => 0) zeroSpaceRep_isQuaternionicUnitary v hv
  exact ⟨h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1⟩

theorem antiSelfDualFieldStrength_gaugeTransform {A : GaugePotential r s} {g : RealFourSpace → GaugeAmbientAlgebra r s} (hA : ContDiff ℝ ∞ A)
    (hg : IsSmoothUnitaryOn g univ) (y : RealFourSpace) (a : Fin 3) :
    antiSelfDualFieldStrength Frame.flat (gaugeTransform Frame.flat g A) y a = InfinitesimalGaugeAlgebra.adjointAction (g y) (antiSelfDualFieldStrength Frame.flat A y a) := by
  have h := ((Fact.out : CurvatureGaugeCovariant) r s Frame.flat univ A g (Frame.isSmoothOn_flat isOpen_univ)
    hA.contDiffOn hg).2.1 y (mem_univ y)
  fin_cases a <;> simp [antiSelfDualFieldStrength, antiSelfDualComponents, cotangentTensorEntry, h, map_sub]

theorem norm_antiSelfDualFieldStrength_gaugeTransform {A : GaugePotential r s} {g : RealFourSpace → GaugeAmbientAlgebra r s} (hA : ContDiff ℝ ∞ A)
    (hg : IsSmoothUnitaryOn g univ) (y : RealFourSpace) :
    ‖antiSelfDualFieldStrength Frame.flat (gaugeTransform Frame.flat g A) y‖ = ‖antiSelfDualFieldStrength Frame.flat A y‖ := by
  simp only [PiLp.norm_eq_of_L2, antiSelfDualFieldStrength_gaugeTransform hA hg, InfinitesimalGaugeAlgebra.norm_adjointAction_of_mem_unitary (hg.mem_unitary y (mem_univ y))]

theorem contDiff_pullbackSimilarity [Fact SimilarityPullbackLaws] {A : GaugePotential r s} (hA : ContDiff ℝ ∞ A) (c : RealFourSpace) (q : ℍ) :
    ContDiff ℝ ∞ (pullbackSimilarity A c q) := by
  have := (((Fact.out : SimilarityPullbackLaws) r s A c q).2.2.2.1 univ isOpen_univ hA.contDiffOn).1
  rw [preimage_univ] at this
  exact contDiffOn_univ.1 this

theorem antiSelfDualFieldStrength_pullbackSimilarity [Fact SimilarityPullbackLaws] {A : GaugePotential r s} (hA : ContDiff ℝ ∞ A) (c : RealFourSpace) (q : ℍ) (y : RealFourSpace) :
    antiSelfDualFieldStrength Frame.flat (pullbackSimilarity A c q) y = ‖q‖ ^ 2 • antiSelfDualFieldStrength Frame.flat A (quaternionAffineMap c q y) :=
  ((((Fact.out : SimilarityPullbackLaws) r s A c q).2.2.2.1 univ isOpen_univ hA.contDiffOn).2.1 y (mem_univ _)).1

theorem energyDensity_eq_of_gaugeTransform_pullbackSimilarity [Fact SimilarityPullbackLaws] {v w : TwoChartConnection r s} (hv : v.IsSmoothAntiSelfDual) {u : RealFourSpace → GaugeAmbientAlgebra r s} {c : RealFourSpace} {q : ℍ}
    (hu : IsSmoothUnitaryOn u univ) (hw : w.potential = gaugeTransform Frame.flat u (pullbackSimilarity v.potential c q)) (y : RealFourSpace) :
    w.energyDensity y = ‖q‖ ^ 4 * v.energyDensity (quaternionAffineMap c q y) := by
  simp only [TwoChartConnection.energyDensity, antiSelfDualEnergyDensity, hw]
  rw [norm_antiSelfDualFieldStrength_gaugeTransform (contDiff_pullbackSimilarity hv.contDiff_potential c q) hu, antiSelfDualFieldStrength_pullbackSimilarity hv.contDiff_potential, norm_smul, norm_pow, norm_norm]
  ring

theorem integral_norm_pow_four_smul_comp_quaternionAffineMap [Fact SimilarityPullbackLaws] {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (f : RealFourSpace → W)
    (c : RealFourSpace) {q : ℍ} (hq : q ≠ 0) : ∫ y, (‖q‖ ^ 4 : ℝ) • f (quaternionAffineMap c q y) = ∫ y, f y := by
  rw [integral_smul]
  exact (((Fact.out : SimilarityPullbackLaws) 0 0 0 c q).2.2.2.2 W f hq).2

theorem centreAndScale_eq_of_gaugeTransform_pullbackSimilarity [Fact SimilarityPullbackLaws] {v w : TwoChartConnection r s} (hv : v.IsSmoothAntiSelfDual) {u : RealFourSpace → GaugeAmbientAlgebra r s} {c : RealFourSpace} {q : ℍ}
    (hq : q ≠ 0) (hu : IsSmoothUnitaryOn u univ) (hw : w.potential = gaugeTransform Frame.flat u (pullbackSimilarity v.potential c q))
    (h : RealFourSpace → RealFourSpace) (hh : ∀ y, h (quaternionAffineMap c q y) = y) :
    w.centreAndScale = (∫ x, v.energyDensity x • h x, (∫ x, v.energyDensity x * ‖h x‖ ^ 2) - v.energy) := by
  have he : w.energyDensity = fun y => ‖q‖ ^ 4 * v.energyDensity (quaternionAffineMap c q y) := funext (energyDensity_eq_of_gaugeTransform_pullbackSimilarity hv hu hw)
  have hmass : w.energy = v.energy := by
    simp only [TwoChartConnection.energy, he]
    rw [← integral_norm_pow_four_smul_comp_quaternionAffineMap v.energyDensity c hq]
    rfl
  have h1 : ∫ y, (‖q‖ ^ 4 * v.energyDensity (quaternionAffineMap c q y)) • y = ∫ x, v.energyDensity x • h x := by
    rw [← integral_norm_pow_four_smul_comp_quaternionAffineMap (fun x => v.energyDensity x • h x) c hq]
    congr 1; funext y; rw [hh, mul_smul]
  have h2 : ∫ y, ‖q‖ ^ 4 * v.energyDensity (quaternionAffineMap c q y) * ‖y‖ ^ 2 = ∫ x, v.energyDensity x * ‖h x‖ ^ 2 := by
    rw [← integral_norm_pow_four_smul_comp_quaternionAffineMap (fun x => v.energyDensity x * ‖h x‖ ^ 2) c hq]
    congr 1; funext y; rw [hh, smul_eq_mul]; ring
  simp only [TwoChartConnection.centreAndScale, hmass, he, h1, h2]

end SimilarityOrbitCurves
end MonopoleEquations

namespace MonopoleEquations
namespace SimilarityOrbitCurves
variable {r s : ℕ}

theorem leftRightMulCLM_one_one : leftRightMulCLM 1 1 = 1 := (Fact.out : LeftRightMulIsDoubleCover).2.1

theorem quaternionAffineMap_one (c y : RealFourSpace) : quaternionAffineMap c 1 y = c + y := by simp [quaternionAffineMap, leftRightMulCLM_one_one]

theorem leftRightMulCLM_smul_one_one [Fact SimilarityPullbackLaws] (t : ℝ) : leftRightMulCLM (t • (1 : ℍ)) 1 = t • (1 : RealFourSpace →L[ℝ] RealFourSpace) := by
  rw [((Fact.out : SimilarityPullbackLaws) 0 0 0 0 1).2.1 t 1, leftRightMulCLM_one_one]

theorem leftRightMulCLM_star_apply_of_norm_eq_one {q : ℍ} (hq : ‖q‖ = 1) (y : RealFourSpace) : leftRightMulCLM (star q) 1 (leftRightMulCLM q 1 y) = y := by
  have h := (Fact.out : LeftRightMulIsDoubleCover).1 (star q) 1 q 1
  have hs : star q * q = 1 := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hq]; simp
  rw [hs, one_mul, leftRightMulCLM_one_one] at h
  have := congrArg (fun L : RealFourSpace →L[ℝ] RealFourSpace => L y) h
  simpa using this.symm

theorem centreAndScale_of_translation [Fact SimilarityPullbackLaws] [Fact EnergyDensityProperties] {v w : TwoChartConnection r s} (hv : v.IsSmoothAntiSelfDual) (hc : v.IsCentred)
    {u : RealFourSpace → GaugeAmbientAlgebra r s} {c : RealFourSpace} (hu : IsSmoothUnitaryOn u univ)
    (hw : w.potential = gaugeTransform Frame.flat u (pullbackSimilarity v.potential c 1)) :
    w.centreAndScale = (-v.energy • c, v.energy * ‖c‖ ^ 2) := by
  rw [centreAndScale_eq_of_gaugeTransform_pullbackSimilarity hv one_ne_zero hu hw (fun x => x - c) (fun y => by simp [quaternionAffineMap_one])]
  obtain ⟨i0, i1, i2⟩ := integrable_energyDensity_and_moments v hv
  obtain ⟨c1, c2⟩ := hc
  have e1 : ∫ x, v.energyDensity x • (x - c) = -v.energy • c := by
    simp_rw [smul_sub]
    rw [integral_sub i1 (i0.smul_const c), integral_smul_const, c1]
    simp [TwoChartConnection.energy]
  have e2 : ∫ x, v.energyDensity x * ‖x - c‖ ^ 2 = v.energy + v.energy * ‖c‖ ^ 2 := by
    have : ∀ x, v.energyDensity x * ‖x - c‖ ^ 2 =
        v.energyDensity x * ‖x‖ ^ 2 - 2 * ⟪c, v.energyDensity x • x⟫ + v.energyDensity x * ‖c‖ ^ 2 := by
      intro x; rw [norm_sub_sq_real, inner_smul_right, real_inner_comm]; ring
    simp_rw [this]
    have j1 : Integrable fun x => 2 * ⟪c, v.energyDensity x • x⟫ := (i1.const_inner c).const_mul 2
    have j2 : Integrable fun x => v.energyDensity x * ‖x‖ ^ 2 - 2 * ⟪c, v.energyDensity x • x⟫ := i2.sub j1
    rw [integral_add j2 (i0.mul_const _), integral_sub i2 j1, integral_const_mul,
      integral_inner i1, c1, c2, integral_mul_const]
    simp [TwoChartConnection.energy]
  rw [e1, e2]
  ext <;> simp

theorem centreAndScale_of_dilation [Fact SimilarityPullbackLaws] [Fact EnergyDensityProperties] {v w : TwoChartConnection r s} (hv : v.IsSmoothAntiSelfDual) (hc : v.IsCentred)
    {u : RealFourSpace → GaugeAmbientAlgebra r s} {t : ℝ} (ht : 0 < t) (hu : IsSmoothUnitaryOn u univ)
    (hw : w.potential = gaugeTransform Frame.flat u (pullbackSimilarity v.potential 0 (t • (1 : ℍ)))) :
    w.centreAndScale = (0, v.energy * t⁻¹ ^ 2 - v.energy) := by
  have hq : t • (1 : ℍ) ≠ 0 := smul_ne_zero ht.ne' one_ne_zero
  rw [centreAndScale_eq_of_gaugeTransform_pullbackSimilarity hv hq hu hw (fun x => t⁻¹ • x)
    (fun y => by simp [quaternionAffineMap, leftRightMulCLM_smul_one_one, smul_smul, ht.ne'])]
  obtain ⟨c1, c2⟩ := hc
  have e1 : ∫ x, v.energyDensity x • t⁻¹ • x = 0 := by
    simp_rw [smul_comm (v.energyDensity _) t⁻¹]
    rw [integral_smul, c1, smul_zero]
  have e2 : ∫ x, v.energyDensity x * ‖t⁻¹ • x‖ ^ 2 = v.energy * t⁻¹ ^ 2 := by
    have : ∀ x, v.energyDensity x * ‖t⁻¹ • x‖ ^ 2 = t⁻¹ ^ 2 * (v.energyDensity x * ‖x‖ ^ 2) := by
      intro x; rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring
    simp_rw [this]
    rw [integral_const_mul, c2]; ring
  rw [e1, e2]

theorem centreAndScale_of_rotation [Fact SimilarityPullbackLaws] [Fact EnergyDensityProperties] {v w : TwoChartConnection r s} (hv : v.IsSmoothAntiSelfDual) (hc : v.IsCentred)
    {u : RealFourSpace → GaugeAmbientAlgebra r s} {q : ℍ} (hq1 : ‖q‖ = 1) (hu : IsSmoothUnitaryOn u univ)
    (hw : w.potential = gaugeTransform Frame.flat u (pullbackSimilarity v.potential 0 q)) : w.centreAndScale = (0, 0) := by
  have hq : q ≠ 0 := by rintro rfl; simp at hq1
  rw [centreAndScale_eq_of_gaugeTransform_pullbackSimilarity hv hq hu hw (fun x => leftRightMulCLM (star q) 1 x) (fun y => by simp [quaternionAffineMap, leftRightMulCLM_star_apply_of_norm_eq_one hq1])]
  obtain ⟨i0, i1, i2⟩ := integrable_energyDensity_and_moments v hv
  obtain ⟨c1, c2⟩ := hc
  have e1 : ∫ x, v.energyDensity x • leftRightMulCLM (star q) 1 x = 0 := by
    have : ∀ x, v.energyDensity x • leftRightMulCLM (star q) 1 x = leftRightMulCLM (star q) 1 (v.energyDensity x • x) :=
      fun x => (map_smul _ _ _).symm
    simp_rw [this]
    rw [ContinuousLinearMap.integral_comp_comm _ i1, c1, map_zero]
  have e2 : ∫ x, v.energyDensity x * ‖leftRightMulCLM (star q) 1 x‖ ^ 2 = v.energy := by
    have hn := ((Fact.out : LeftRightMulIsDoubleCover).2.2.1 (star q) 1 (by rw [Quaternion.norm_star, hq1]) norm_one).1
    simp_rw [hn]; exact c2
  rw [e1, e2, sub_self]

end SimilarityOrbitCurves
end MonopoleEquations
