import MonopoleEquations.RadialAndCylinderGauges.SpinorLogCoordinateSlice
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Filter Metric
noncomputable section
namespace MonopoleEquations
namespace BranchedSpinorMonodromy
open PlanarFieldEquations

def cylinderCoordOfPolar (R θ : ℝ) : ℂ := (Real.log R : ℂ) + ((3 / 2 * θ : ℝ) : ℂ) * Complex.I

@[simp] theorem cylinderCoordOfPolar_re (R θ : ℝ) : (cylinderCoordOfPolar R θ).re = Real.log R := by simp [cylinderCoordOfPolar]
@[simp] theorem cylinderCoordOfPolar_im (R θ : ℝ) : (cylinderCoordOfPolar R θ).im = 3 / 2 * θ := by simp [cylinderCoordOfPolar]

theorem expTwoThirds_cylinderCoordOfPolar {R : ℝ} (hR : 0 < R) (θ : ℝ) :
    expTwoThirds (cylinderCoordOfPolar R θ) = ((R ^ (2 / 3 : ℝ) : ℝ) : ℂ) * Complex.exp (θ * Complex.I) := by
  unfold expTwoThirds cylinderCoordOfPolar
  rw [Real.rpow_def_of_pos hR, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1; push_cast; ring

theorem cylinderCoordOfPolar_two_pi (R : ℝ) : cylinderCoordOfPolar R (2 * Real.pi) = cylinderCoordOfPolar R 0 + piMulI + piMulI + piMulI := by
  unfold cylinderCoordOfPolar piMulI; push_cast; ring

theorem norm_quaternionExpJ (a : ℝ) : ‖quaternionExpJ a‖ = 1 := by
  have h : Quaternion.normSq (quaternionExpJ a) = 1 := by
    rw [Quaternion.normSq_def']; simp [Real.cos_sq_add_sin_sq]
  rw [Quaternion.normSq_eq_norm_mul_self] at h
  nlinarith [norm_nonneg (quaternionExpJ a)]

theorem torusExp_mem_unitary [Fact FrameChangeActionProperties] (y : Fin 4 → ℝ) (θ : ℝ) : torusExp y θ ∈ unitary (GaugeAmbientAlgebra 2 2) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h, -⟩ := (Fact.out : FrameChangeActionProperties); exact h y θ

end BranchedSpinorMonodromy

open PlanarFieldEquations BranchedSpinorMonodromy

theorem branchedExtensionClass_holds [Fact UnitaryGaugeOnConvex] [Fact ExistsPointwiseUnitaryGauge] [Fact BasePointOrbitFree] [Fact TorusGaugeCylinderProperties] [Fact BranchedCylinderCoverProperties] [Fact CylinderCoverProperties] [Fact TypeClassificationProperties]
    [Fact ActionKernelProperties] [Fact WeightedVariationCharacterization] [Fact FrameChangeActionProperties] : BranchedExtensionClass := by
  obtain ⟨δ₁, hδ₁, C, hC, hsec⟩ := exists_smoothUnitaryGauge_inSlice_far
  refine ⟨δ₁, hδ₁, C + 1, by linarith, ?_⟩
  intro δ hδ hδ1 R hR y hy c cU hc hext hnear
  have hK : 0 < C + 1 := by linarith
  obtain ⟨hsm, heq, -, -, -, -, hlim, -⟩ := ((Fact.out : WeightedVariationCharacterization) 0 ⟨le_refl 0, zero_le_one⟩).2.2 y c hc
  have hd : 0 < δ / (C + 1) := div_pos hδ hK
  have hd1 : δ / (C + 1) ≤ δ₁ := (div_le_self hδ.le (by linarith)).trans hδ1
  obtain ⟨R', hR', hR'R, hnear'⟩ := exists_lt_radius_nearBasePointOrbit hsm.continuousOn hR hnear
  obtain ⟨m, hm, hmS, hper⟩ := hsec _ hd hd1 c R' hR' hsm heq hlim hnear'
  obtain ⟨-, -, -, -, -, htor_contDiff, -⟩ := (Fact.out : TypeClassificationProperties)
  have hwU : ∀ θ, Real.log R' < (cylinderCoordOfPolar R θ).re := fun θ => by
    rw [cylinderCoordOfPolar_re]; exact Real.log_lt_log hR' hR'R
  have hmun : ∀ θ, m (cylinderCoordOfPolar R θ) ∈ unitary (GaugeAmbientAlgebra 2 2) := fun θ => hm.mem_unitary _ (hwU θ)
  refine ⟨fun θ => torusExpIm (-y) (cylinderCoordOfPolar R θ) * star (m (cylinderCoordOfPolar R θ)), ?_, ?_, ?_, ?_⟩
  · have h1 : Continuous fun θ => torusExpIm (-y) (cylinderCoordOfPolar R θ) := by
      show Continuous fun θ => torusExp (-y) (cylinderCoordOfPolar R θ).im
      simp only [cylinderCoordOfPolar_im]
      exact (htor_contDiff (-y)).1.continuous.comp (by fun_prop)
    have h2 : Continuous fun θ => m (cylinderCoordOfPolar R θ) :=
      hm.contDiffOn.continuousOn.comp_continuous (by unfold cylinderCoordOfPolar; fun_prop) hwU
    exact h1.mul h2.star
  · exact fun θ => mul_mem (torusExp_mem_unitary _ _) (Unitary.star_mem (hmun θ))
  · intro θ _
    rw [← expTwoThirds_cylinderCoordOfPolar hR θ]; dsimp only
    rw [isBranchedExtension_snd_expTwoThirds hy hsm heq hext, cylinderCoordOfPolar_im, show -(2 / 3 * (3 / 2 * θ)) / 4 = -θ / 4 by ring,
      groupAction_mul_apply, ← map_sub, ← map_sub, bifundamentalDoubletFirstRep_isQuaternionicUnitary.norm_quaternionMul, norm_quaternionExpJ, one_mul,
      bifundamentalDoubletFirstRep_isQuaternionicUnitary.norm_groupAction (show torusExpIm (-y) (cylinderCoordOfPolar R θ) ∈ unitary (GaugeAmbientAlgebra 2 2) from torusExp_mem_unitary _ _)]
    have e : (c (Complex.exp (cylinderCoordOfPolar R θ))).snd - bifundamentalDoubletFirstRep.groupAction (star (m (cylinderCoordOfPolar R θ))) basePointSpinor =
        bifundamentalDoubletFirstRep.groupAction (star (m (cylinderCoordOfPolar R θ))) (bifundamentalDoubletFirstRep.groupAction (m (cylinderCoordOfPolar R θ)) (c (Complex.exp (cylinderCoordOfPolar R θ))).snd - basePointSpinor) := by
      rw [map_sub, groupAction_star_groupAction_of_mem_unitary (hmun θ)]
    rw [e, bifundamentalDoubletFirstRep_isQuaternionicUnitary.norm_groupAction (Unitary.star_mem (hmun θ))]
    calc _ ≤ C * (δ / (C + 1)) := (hmS _ (hwU θ)).1
      _ < δ := by
        rw [mul_div_assoc', div_lt_iff₀ hK]; nlinarith
  · have hw0 : Real.log R' < (cylinderCoordOfPolar R 0).re := hwU 0
    have hs1 : Real.log R' < (cylinderCoordOfPolar R 0 + piMulI).re := by simpa [piMulI] using hw0
    have hs2 : Real.log R' < (cylinderCoordOfPolar R 0 + piMulI + piMulI).re := by simpa [piMulI] using hw0
    have hm3 : m (cylinderCoordOfPolar R (2 * Real.pi)) = star imaginaryUnitGauge * (star imaginaryUnitGauge * (star imaginaryUnitGauge * m (cylinderCoordOfPolar R 0) * imaginaryUnitGauge) * imaginaryUnitGauge) * imaginaryUnitGauge := by
      rw [cylinderCoordOfPolar_two_pi, hper _ hs2, hper _ hs1, hper _ hw0]
    have ht : torusExpIm (-y) (cylinderCoordOfPolar R (2 * Real.pi)) = torusExp (-y) (0 + 3 * Real.pi) := by
      show torusExp (-y) (cylinderCoordOfPolar R (2 * Real.pi)).im = _
      rw [cylinderCoordOfPolar_im]; congr 1; ring
    have ht0 : torusExpIm (-y) (cylinderCoordOfPolar R 0) = torusExp (-y) 0 := by
      show torusExp (-y) (cylinderCoordOfPolar R 0).im = _
      rw [cylinderCoordOfPolar_im]; congr 1; ring
    have key := torusExp_add_three_pi_monodromy hy 0 (m (cylinderCoordOfPolar R 0))
    show ‖(torusExpIm (-y) (cylinderCoordOfPolar R (2 * Real.pi)) * star (m (cylinderCoordOfPolar R (2 * Real.pi)))).1 1 * imaginaryUnits 1 -
      typeClassSign y • (torusExpIm (-y) (cylinderCoordOfPolar R 0) * star (m (cylinderCoordOfPolar R 0))).1 1‖ < 1
    rw [hm3, ht, ht0, key, sub_self, norm_zero]; exact zero_lt_one

instance instFactBranchedExtensionClass
    [Fact UnitaryGaugeOnConvex] [Fact ExistsPointwiseUnitaryGauge] [Fact BasePointOrbitFree] [Fact TorusGaugeCylinderProperties] [Fact BranchedCylinderCoverProperties] [Fact CylinderCoverProperties] [Fact TypeClassificationProperties]
    [Fact ActionKernelProperties] [Fact WeightedVariationCharacterization] [Fact FrameChangeActionProperties] : Fact BranchedExtensionClass := ⟨branchedExtensionClass_holds⟩

end MonopoleEquations
