import MonopoleEquations.RadialAndCylinderGauges.CylinderCoverGluing
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
import MonopoleEquations.ConnectionsAndCurvature.GeometricHypothesisInstances
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Filter Metric
noncomputable section
namespace MonopoleEquations
namespace BranchedSpinorMonodromy
open PlanarFieldEquations

theorem bifundamentalDoubletFirstRep_isQuaternionicUnitary : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary

@[simp] theorem imaginaryUnits_one_re : (imaginaryUnits 1).re = 0 := rfl
@[simp] theorem imaginaryUnits_one_imI : (imaginaryUnits 1).imI = 0 := rfl
@[simp] theorem imaginaryUnits_one_imJ : (imaginaryUnits 1).imJ = 1 := rfl
@[simp] theorem imaginaryUnits_one_imK : (imaginaryUnits 1).imK = 0 := rfl
@[simp] theorem quaternionExpJ_re (a : ℝ) : (quaternionExpJ a).re = Real.cos a := rfl
@[simp] theorem quaternionExpJ_imI (a : ℝ) : (quaternionExpJ a).imI = 0 := rfl
@[simp] theorem quaternionExpJ_imJ (a : ℝ) : (quaternionExpJ a).imJ = Real.sin a := rfl
@[simp] theorem quaternionExpJ_imK (a : ℝ) : (quaternionExpJ a).imK = 0 := rfl

theorem star_imaginaryUnits_one_mul_self : star (imaginaryUnits 1) * imaginaryUnits 1 = 1 := by
  ext <;> simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]

theorem norm_imaginaryUnits_one : ‖imaginaryUnits 1‖ = 1 := by
  have h : Quaternion.normSq (imaginaryUnits 1) = 1 := by rw [Quaternion.normSq_def']; simp [imaginaryUnits, quaternionMk]
  rw [Quaternion.normSq_eq_norm_mul_self] at h
  nlinarith [norm_nonneg (imaginaryUnits 1)]

theorem positiveAction_negationLift_apply (v : MatterSpace) : bifundamentalDoubletFirstRep.positiveAction negationLift v = bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 1) (bifundamentalDoubletFirstRep.groupAction imaginaryUnitGauge v) := rfl

theorem imaginaryUnitGauge_mem_unitary [Fact FrameChangeActionProperties] : imaginaryUnitGauge ∈ unitary (GaugeAmbientAlgebra 2 2) := by
  obtain ⟨-, -, -, -, -, -, -, -, h, -⟩ := (Fact.out : FrameChangeActionProperties); exact h

theorem positiveAction_negationLift_basePointSpinor [Fact FrameChangeActionProperties] : bifundamentalDoubletFirstRep.positiveAction negationLift basePointSpinor = basePointSpinor := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := (Fact.out : FrameChangeActionProperties); exact h

theorem norm_positiveAction_negationLift [Fact FrameChangeActionProperties] (v : MatterSpace) : ‖bifundamentalDoubletFirstRep.positiveAction negationLift v‖ = ‖v‖ := by
  rw [positiveAction_negationLift_apply, bifundamentalDoubletFirstRep_isQuaternionicUnitary.norm_quaternionMul, norm_imaginaryUnits_one, one_mul, bifundamentalDoubletFirstRep_isQuaternionicUnitary.norm_groupAction imaginaryUnitGauge_mem_unitary]

theorem inSlice_positiveAction_negationLift [Fact FrameChangeActionProperties] {d : ℝ} {v : MatterSpace} (h : InSlice d v) : InSlice d (bifundamentalDoubletFirstRep.positiveAction negationLift v) := by
  have hx : bifundamentalDoubletFirstRep.positiveAction negationLift v - basePointSpinor = bifundamentalDoubletFirstRep.positiveAction negationLift (v - basePointSpinor) := by
    rw [map_sub, positiveAction_negationLift_basePointSpinor]
  refine ⟨by rw [hx, norm_positiveAction_negationLift]; exact h.1, fun ξ => ?_⟩
  rw [hx, positiveAction_negationLift_apply, bifundamentalDoubletFirstRep_isQuaternionicUnitary.inner_quaternionMul_left]
  have h1 : bifundamentalDoubletFirstRep.quaternionMul (star (imaginaryUnits 1)) basePointSpinor = bifundamentalDoubletFirstRep.groupAction imaginaryUnitGauge basePointSpinor := by
    conv_lhs => rw [← positiveAction_negationLift_basePointSpinor, positiveAction_negationLift_apply]
    have e := congrArg (fun L => L (bifundamentalDoubletFirstRep.groupAction imaginaryUnitGauge basePointSpinor)) (bifundamentalDoubletFirstRep_isQuaternionicUnitary.quaternionMul_mul (star (imaginaryUnits 1)) (imaginaryUnits 1))
    rw [star_imaginaryUnits_one_mul_self, bifundamentalDoubletFirstRep_isQuaternionicUnitary.quaternionMul_one] at e
    exact e.symm
  rw [← QuaternionicActionDerivative.infinitesimalAction_quaternionMul_apply bifundamentalDoubletFirstRep_isQuaternionicUnitary, h1, bifundamentalDoubletFirstRep_isQuaternionicUnitary.inner_groupAction_left]
  have h2 : bifundamentalDoubletFirstRep.groupAction (star imaginaryUnitGauge) (bifundamentalDoubletFirstRep.infinitesimalAction ξ (bifundamentalDoubletFirstRep.groupAction imaginaryUnitGauge basePointSpinor)) =
      bifundamentalDoubletFirstRep.infinitesimalAction (InfinitesimalGaugeAlgebra.adjointAction (star imaginaryUnitGauge) ξ) (bifundamentalDoubletFirstRep.groupAction (star imaginaryUnitGauge) (bifundamentalDoubletFirstRep.groupAction imaginaryUnitGauge basePointSpinor)) :=
    congrArg (fun L => L (bifundamentalDoubletFirstRep.groupAction imaginaryUnitGauge basePointSpinor)) (bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_mul_infinitesimalAction (Unitary.star_mem imaginaryUnitGauge_mem_unitary) ξ)
  have h3 : bifundamentalDoubletFirstRep.groupAction (star imaginaryUnitGauge) (bifundamentalDoubletFirstRep.groupAction imaginaryUnitGauge basePointSpinor) = basePointSpinor :=
    congrArg (fun L => L basePointSpinor) (bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_star_mul_self imaginaryUnitGauge_mem_unitary)
  rw [h2, h3]
  exact h.2 _

theorem isOpen_setOf_nearBasePointOrbit (d : ℝ) : IsOpen {v : MatterSpace | NearBasePointOrbit d v} := by
  have : {v : MatterSpace | NearBasePointOrbit d v} = ⋃ g ∈ (unitary (GaugeAmbientAlgebra 2 2) : Set (GaugeAmbientAlgebra 2 2)), ball (bifundamentalDoubletFirstRep.groupAction g basePointSpinor) d := by
    ext v; simp [NearBasePointOrbit, dist_eq_norm]
  rw [this]; exact isOpen_biUnion fun _ _ => isOpen_ball

theorem exists_lt_radius_nearBasePointOrbit {c : ℂ → FieldSpace} (hc : ContinuousOn c puncturedPlane) {d R : ℝ} (hR : 0 < R)
    (h : ∀ z : ℂ, R ≤ ‖z‖ → NearBasePointOrbit d (c z).snd) :
    ∃ R', 0 < R' ∧ R' < R ∧ ∀ z : ℂ, R' < ‖z‖ → NearBasePointOrbit d (c z).snd := by
  have hsc : ContinuousOn (fun z => (c z).snd) puncturedPlane := (WithLp.continuous_snd ..).comp_continuousOn hc
  have hO := hsc.isOpen_inter_preimage isOpen_compl_singleton (isOpen_setOf_nearBasePointOrbit d)
  have hs : sphere (0 : ℂ) R ⊆ puncturedPlane ∩ (fun z => (c z).snd) ⁻¹' {v | NearBasePointOrbit d v} := fun z hz => by
    have hz' : ‖z‖ = R := mem_sphere_zero_iff_norm.1 hz
    refine ⟨Set.mem_compl_singleton_iff.2 ?_, h z hz'.ge⟩
    rintro rfl; simp at hz'; linarith
  obtain ⟨ε, hε, hsub⟩ := (isCompact_sphere (0 : ℂ) R).exists_thickening_subset_open hO hs
  have e0 : 0 < min ε R := lt_min hε hR
  have e1 : min ε R ≤ ε := min_le_left _ _
  have e2 : min ε R ≤ R := min_le_right _ _
  refine ⟨R - min ε R / 2, by linarith, by linarith, fun z hz => ?_⟩
  rcases le_or_gt R ‖z‖ with hzR | hzR
  · exact h z hzR
  have hzpos : 0 < ‖z‖ := by linarith
  have hmem : z ∈ thickening ε (sphere (0 : ℂ) R) := by
    rw [mem_thickening_iff]
    refine ⟨((R / ‖z‖ : ℝ) : ℂ) * z, ?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (div_pos hR hzpos), div_mul_cancel₀ _ hzpos.ne']
    · rw [dist_eq_norm]
      have e3 : z - ((R / ‖z‖ : ℝ) : ℂ) * z = ((1 - R / ‖z‖ : ℝ) : ℂ) * z := by push_cast; ring
      have h1 : 1 - R / ‖z‖ < 0 := by rw [sub_neg, one_lt_div hzpos]; exact hzR
      rw [e3, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_neg h1]
      have e4 : -(1 - R / ‖z‖) * ‖z‖ = R - ‖z‖ := by field_simp; ring
      rw [e4]; linarith
  exact (hsub hmem).2

theorem isBranchedExtension_snd_expTwoThirds [Fact BranchedCylinderCoverProperties] [Fact CylinderCoverProperties] [Fact TorusGaugeCylinderProperties] {y : Fin 4 → ℝ} (hy : y ∈ allTypes) {c cU : ℂ → FieldSpace}
    (hsm : ContDiffOn ℝ ∞ c puncturedPlane) (heq : ∀ z ∈ puncturedPlane, c z = fieldSymmetryAction negationLift (c (-z))) (hext : IsBranchedExtension y c cU) (w : ℂ) :
    (cU (expTwoThirds w)).snd = bifundamentalDoubletFirstRep.quaternionMul (quaternionExpJ (-(2 / 3 * w.im) / 4))
      (bifundamentalDoubletFirstRep.groupAction (torusExpIm (-y) w) (c (Complex.exp w)).snd) := by
  have h1 := (((Fact.out : BranchedCylinderCoverProperties).2.1 cU).2.1 w).2.1
  have h2 := (((((Fact.out : TorusGaugeCylinderProperties) y).2.2 c hsm heq).2.2.2 hy).2.2 cU hext).1
  have h3 := ((Fact.out : CylinderCoverProperties).2.1 c).2.1 w
  change spinorField cU (expTwoThirds w) = _
  rw [h1, h2]
  change _ = bifundamentalDoubletFirstRep.quaternionMul _ (bifundamentalDoubletFirstRep.groupAction _ (spinorField c (Complex.exp w)))
  rw [← h3]
  show bifundamentalDoubletFirstRep.quaternionMul _ (bifundamentalDoubletFirstRep.quaternionMul (quaternionExpJ (w.im / 2)) (bifundamentalDoubletFirstRep.groupAction (torusExpIm (-y) w) (toCylinderFrame c w).snd)) =
    bifundamentalDoubletFirstRep.quaternionMul _ (bifundamentalDoubletFirstRep.groupAction (torusExpIm (-y) w) (bifundamentalDoubletFirstRep.quaternionMul (quaternionExpJ (w.im / 2)) (toCylinderFrame c w).snd))
  congr 1
  exact (congrArg (fun L => L (toCylinderFrame c w).snd) (bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_commute_quaternionMul (torusExpIm (-y) w) (quaternionExpJ (w.im / 2)))).symm

theorem quaternionExpJ_add (a b : ℝ) : quaternionExpJ (a + b) = quaternionExpJ a * quaternionExpJ b := by
  ext <;> simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Real.cos_add, Real.sin_add] <;> ring

theorem mul_star_triple_conj_imaginaryUnits_one_mul (E B M : ℍ) :
    E * B * star (star (imaginaryUnits 1) * (star (imaginaryUnits 1) * (star (imaginaryUnits 1) * M * imaginaryUnits 1) * imaginaryUnits 1) * imaginaryUnits 1) * imaginaryUnits 1 =
      E * (B * imaginaryUnits 1) * star M := by
  ext <;> simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring

theorem quaternionExpJ_mul_imaginaryUnits_one_eq_typeClassSign {y : Fin 4 → ℝ} (hy : y ∈ allTypes) : quaternionExpJ (3 * Real.pi * -(y 1)) * imaginaryUnits 1 = ((typeClassSign y : ℝ) : ℍ) := by
  rcases hy.2 with h | h | h | h
  · have ha : 3 * Real.pi * -(y 1) = -(Real.pi / 2) := by rw [h]; ring
    have hw : typeClassSign y = 1 := by simp [typeClassSign, h]
    rw [ha, hw]
    ext <;> simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
  · have ha : 3 * Real.pi * -(y 1) = Real.pi / 2 + Real.pi := by rw [h]; ring
    have hw : typeClassSign y = 1 := by simp [typeClassSign, h]
    rw [ha, hw]
    ext <;> simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      Real.cos_add_pi, Real.sin_add_pi]
  · have ha : 3 * Real.pi * -(y 1) = Real.pi / 2 := by rw [h]; ring
    have hw : typeClassSign y = -1 := by simp only [typeClassSign, h]; norm_num
    rw [ha, hw]
    ext <;> simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
  · have ha : 3 * Real.pi * -(y 1) = -(Real.pi / 2) - Real.pi := by rw [h]; ring
    have hw : typeClassSign y = -1 := by simp only [typeClassSign, h]; norm_num
    rw [ha, hw]
    ext <;> simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      Real.cos_sub_pi, Real.sin_sub_pi]

theorem torusExp_add_three_pi_monodromy {y : Fin 4 → ℝ} (hy : y ∈ allTypes) (t : ℝ) (M : GaugeAmbientAlgebra 2 2) :
    (torusExp (-y) (t + 3 * Real.pi) * star (star imaginaryUnitGauge * (star imaginaryUnitGauge * (star imaginaryUnitGauge * M * imaginaryUnitGauge) * imaginaryUnitGauge) * imaginaryUnitGauge)).1 1 * imaginaryUnits 1 =
      typeClassSign y • (torusExp (-y) t * star M).1 1 := by
  have hc : ∀ θ, (torusExp (-y) θ).1 1 = quaternionExpJ (θ * -(y 1)) := fun θ => by simp [torusExp]
  have hn : imaginaryUnitGauge.1 1 = imaginaryUnits 1 := rfl
  simp only [Prod.fst_mul, Prod.fst_star, Pi.mul_apply, Pi.star_apply, hc, hn]
  rw [show (t + 3 * Real.pi) * -(y 1) = t * -(y 1) + 3 * Real.pi * -(y 1) by ring, quaternionExpJ_add, mul_star_triple_conj_imaginaryUnits_one_mul, quaternionExpJ_mul_imaginaryUnits_one_eq_typeClassSign hy]
  ext <;> simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring

end BranchedSpinorMonodromy
end MonopoleEquations
