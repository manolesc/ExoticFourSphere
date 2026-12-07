import MonopoleEquations.RadialAndCylinderGauges.WeightedAlgebraMapCriterion
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace WeightedDerivativeClosure
open PlanarFieldEquations

theorem starCLM_commutatorTorusVector (y : Fin 4 → ℝ) (x : GaugeAmbientAlgebra 2 2) : starCLM (commutatorTorusVector y x) = commutatorTorusVector y (star x) := by
  rw [starCLM_apply, commutatorTorusVector_apply, commutatorTorusVector_apply, star_sub, star_mul, star_mul, star_toGaugeAlgebra_torusVector]; noncomm_ring

theorem star_commutatorTorusVector (y : Fin 4 → ℝ) (x : GaugeAmbientAlgebra 2 2) : star (commutatorTorusVector y x) = commutatorTorusVector y (star x) := starCLM_commutatorTorusVector y x

theorem star_eq_starCLM_comp (f : ℂ → GaugeAmbientAlgebra 2 2) : star f = fun z => starCLM (f z) := funext fun _ => rfl

theorem contDiffOn_star {f : ℂ → GaugeAmbientAlgebra 2 2} (hs : ContDiffOn ℝ ∞ f puncturedPlane) : ContDiffOn ℝ ∞ (star f) puncturedPlane := by
  rw [star_eq_starCLM_comp]; exact starCLM.contDiff.comp_contDiffOn hs

theorem fderiv_star_apply {f : ℂ → GaugeAmbientAlgebra 2 2} {z : ℂ} (hd : DifferentiableAt ℝ f z) (v : ℂ) :
    fderiv ℝ (star f) z v = star (fderiv ℝ f z v) := by
  have h : HasFDerivAt (fun z => starCLM (f z)) (starCLM.comp (fderiv ℝ f z)) z :=
    starCLM.hasFDerivAt.comp z hd.hasFDerivAt
  rw [star_eq_starCLM_comp, h.fderiv]; rfl

theorem fderiv_mul_apply {f f' : ℂ → GaugeAmbientAlgebra 2 2} {z : ℂ} (hd : DifferentiableAt ℝ f z) (hd' : DifferentiableAt ℝ f' z)
    (v : ℂ) : fderiv ℝ (f * f') z v = fderiv ℝ f z v * f' z + f z * fderiv ℝ f' z v := by
  have h : HasFDerivAt (fun z => f z * f' z) (f z • fderiv ℝ f' z + (fderiv ℝ f z).smulRight (f' z)) z :=
    hd.hasFDerivAt.mul' hd'.hasFDerivAt
  rw [show f * f' = fun z => f z * f' z from rfl, h.fderiv]
  simp [add_comm]

theorem differentiableAt_of_contDiffOn_puncturedPlane {f : ℂ → GaugeAmbientAlgebra 2 2} (hs : ContDiffOn ℝ ∞ f puncturedPlane) {z : ℂ} (hz : z ∈ puncturedPlane) : DifferentiableAt ℝ f z :=
  (hs.contDiffAt (isOpen_compl_zero.mem_nhds hz)).differentiableAt (by simp)

theorem scaledCovariantDeriv_star (y : Fin 4 → ℝ) {f : ℂ → GaugeAmbientAlgebra 2 2} (hs : ContDiffOn ℝ ∞ f puncturedPlane) {z : ℂ} (hz : z ∈ puncturedPlane) :
    scaledCovariantDeriv y (star f) z = (starCLM (scaledCovariantDeriv y f z).1, starCLM (scaledCovariantDeriv y f z).2) := by
  have hd := differentiableAt_of_contDiffOn_puncturedPlane hs hz
  rw [scaledCovariantDeriv_eq, scaledCovariantDeriv_eq, fderiv_star_apply hd, fderiv_star_apply hd]
  simp only [← commutatorTorusVector_apply, map_add, map_sub, map_smul, starCLM_apply, star_commutatorTorusVector, Pi.star_apply]

theorem scaledCovariantDeriv_mul (y : Fin 4 → ℝ) {f f' : ℂ → GaugeAmbientAlgebra 2 2} (hs : ContDiffOn ℝ ∞ f puncturedPlane) (hs' : ContDiffOn ℝ ∞ f' puncturedPlane)
    {z : ℂ} (hz : z ∈ puncturedPlane) : scaledCovariantDeriv y (f * f') z =
      ((scaledCovariantDeriv y f z).1 * f' z + f z * (scaledCovariantDeriv y f' z).1, (scaledCovariantDeriv y f z).2 * f' z + f z * (scaledCovariantDeriv y f' z).2) := by
  rw [scaledCovariantDeriv_eq, scaledCovariantDeriv_eq, scaledCovariantDeriv_eq, fderiv_mul_apply (differentiableAt_of_contDiffOn_puncturedPlane hs hz) (differentiableAt_of_contDiffOn_puncturedPlane hs' hz),
    fderiv_mul_apply (differentiableAt_of_contDiffOn_puncturedPlane hs hz) (differentiableAt_of_contDiffOn_puncturedPlane hs' hz)]
  simp only [Pi.mul_apply]
  refine Prod.ext ?_ ?_ <;>
  simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_assoc, smul_add, smul_sub] <;>
  abel

section
variable [Fact ScaledDerivBigOCalculus] [Fact AwayFromOriginCalculus] {y : Fin 4 → ℝ}

theorem allDerivsBounded_of_weightedAlgebraMap {l : GaugeAmbientAlgebra 2 2} {f : ℂ → GaugeAmbientAlgebra 2 2} (hw : WeightedAlgebraMap y l f) : AllDerivsBoundedAwayFromOrigin f := by
  have hs' : ContDiffOn ℝ ∞ (fun z => f z - l) puncturedPlane := hw.contDiffOn.sub contDiffOn_const
  have hb := allDerivsBoundedAwayFromOrigin_comp_contDiff (fun x : GaugeAmbientAlgebra 2 2 => x + l) (contDiff_id.add contDiff_const) hs' (allDerivsBounded_of_allDerivsWeightedL2 hs' hw.exists_bound_away_from_origin)
  simpa only [sub_add_cancel] using hb

theorem scaledDerivBigO_zero_of_weightedAlgebraMap {l : GaugeAmbientAlgebra 2 2} {f : ℂ → GaugeAmbientAlgebra 2 2} (hw : WeightedAlgebraMap y l f) : ScaledDerivBigONearOrigin 0 1 f :=
  scaledDerivBigO_of_forall_exists_scaledDerivBound one_pos hw.contDiffOn (fun j => let ⟨C, h⟩ := hw.exists_bound_near_origin j; ⟨C, h.2⟩) le_rfl

theorem scaledDerivBigO_scaledCovariantDeriv_of_weightedAlgebraMap {l : GaugeAmbientAlgebra 2 2} {f : ℂ → GaugeAmbientAlgebra 2 2} (hw : WeightedAlgebraMap y l f) : ScaledDerivBigONearOrigin (1 / 10) 1 (scaledCovariantDeriv y f) :=
  scaledDerivBigO_of_forall_exists_scaledDerivBound one_pos (contDiffOn_scaledCovariantDeriv y f hw.contDiffOn) (fun j => let ⟨C, h⟩ := hw.exists_bound_near_origin j; ⟨C, h.1⟩) le_rfl

theorem weightedAlgebraMap_star {l : GaugeAmbientAlgebra 2 2} {f : ℂ → GaugeAmbientAlgebra 2 2} (hw : WeightedAlgebraMap y l f) : WeightedAlgebraMap y (star l) (star f) := by
  have hs := contDiffOn_star hw.contDiffOn
  have hs' : ContDiffOn ℝ ∞ (fun z => f z - l) puncturedPlane := hw.contDiffOn.sub contDiffOn_const
  have hs'' : ContDiffOn ℝ ∞ (fun z => starCLM (f z - l)) puncturedPlane := starCLM.contDiff.comp_contDiffOn hs'
  have tN : ScaledDerivBigONearOrigin (1 / 10) 1 (scaledCovariantDeriv y (star f)) :=
    scaledDerivBigONearOrigin_congr_of_pos one_pos (scaledDerivBigONearOrigin_clm_apply one_pos (starCLM.prodMap starCLM) (scaledDerivBigO_scaledCovariantDeriv_of_weightedAlgebraMap hw)) fun z hz => by
      rw [scaledCovariantDeriv_star y hw.contDiffOn hz.2]; rfl
  have t0 : ScaledDerivBigONearOrigin 0 1 (star f) := by rw [star_eq_starCLM_comp]; exact scaledDerivBigONearOrigin_clm_apply one_pos starCLM (scaledDerivBigO_zero_of_weightedAlgebraMap hw)
  have h1 : AllDerivsWeightedL2AwayFromOrigin fun z => f z - l := hw.exists_bound_away_from_origin
  have far : AllDerivsWeightedL2AwayFromOrigin fun z => (star f) z - star l := allDerivsWeightedL2AwayFromOrigin_congr hs'' (allDerivsWeightedL2AwayFromOrigin_clm_apply starCLM hs' h1) fun z _ => by
    show starCLM (f z - l) = star (f z) - star l
    rw [starCLM_apply, star_sub]
  refine ⟨hs, fun z hz => ?_, exists_common_scaledDerivBound_const (exists_scaledDerivBound_of_scaledDerivBigO one_pos tN (contDiffOn_scaledCovariantDeriv y _ hs)) (exists_scaledDerivBound_of_scaledDerivBigO one_pos t0 hs), far⟩
  have h := congrArg star (hw.mul_eq_mul_apply_neg z hz)
  rw [star_mul, star_mul] at h
  show star (f z) * imaginaryUnitGauge = imaginaryUnitGauge * star (f (-z))
  calc star (f z) * imaginaryUnitGauge = imaginaryUnitGauge * (star imaginaryUnitGauge * star (f z)) * imaginaryUnitGauge := by rw [← mul_assoc imaginaryUnitGauge, imaginaryUnitGauge_mul_star_self, one_mul]
    _ = imaginaryUnitGauge * (star (f (-z)) * star imaginaryUnitGauge) * imaginaryUnitGauge := by rw [h]
    _ = imaginaryUnitGauge * star (f (-z)) * (star imaginaryUnitGauge * imaginaryUnitGauge) := by simp only [mul_assoc]
    _ = imaginaryUnitGauge * star (f (-z)) := by rw [star_imaginaryUnitGauge_mul_self, mul_one]

theorem weightedAlgebraMap_mul {l l' : GaugeAmbientAlgebra 2 2} {f f' : ℂ → GaugeAmbientAlgebra 2 2} (hw : WeightedAlgebraMap y l f) (hw' : WeightedAlgebraMap y l' f') :
    WeightedAlgebraMap y (l * l') (f * f') := by
  have hs1 : ContDiffOn ℝ ∞ (fun z => f z - l) puncturedPlane := hw.contDiffOn.sub contDiffOn_const
  have hs2 : ContDiffOn ℝ ∞ (fun z => f' z - l') puncturedPlane := hw'.contDiffOn.sub contDiffOn_const
  have hsm : ContDiffOn ℝ ∞ (f * f') puncturedPlane := hw.contDiffOn.mul hw'.contDiffOn
  have fN := scaledDerivBigONearOrigin_clm_apply one_pos (ContinuousLinearMap.fst ℝ (GaugeAmbientAlgebra 2 2) (GaugeAmbientAlgebra 2 2)) (scaledDerivBigO_scaledCovariantDeriv_of_weightedAlgebraMap hw)
  have fN' := scaledDerivBigONearOrigin_clm_apply one_pos (ContinuousLinearMap.fst ℝ (GaugeAmbientAlgebra 2 2) (GaugeAmbientAlgebra 2 2)) (scaledDerivBigO_scaledCovariantDeriv_of_weightedAlgebraMap hw')
  have sN := scaledDerivBigONearOrigin_clm_apply one_pos (ContinuousLinearMap.snd ℝ (GaugeAmbientAlgebra 2 2) (GaugeAmbientAlgebra 2 2)) (scaledDerivBigO_scaledCovariantDeriv_of_weightedAlgebraMap hw)
  have sN' := scaledDerivBigONearOrigin_clm_apply one_pos (ContinuousLinearMap.snd ℝ (GaugeAmbientAlgebra 2 2) (GaugeAmbientAlgebra 2 2)) (scaledDerivBigO_scaledCovariantDeriv_of_weightedAlgebraMap hw')
  have p1 := scaledDerivBigONearOrigin_of_exponent_eq (scaledDerivBigONearOrigin_bilin_add one_pos mulCLM fN (scaledDerivBigO_zero_of_weightedAlgebraMap hw')) (by norm_num : (1 / 10 : ℝ) + 0 = 1 / 10)
  have p2 := scaledDerivBigONearOrigin_of_exponent_eq (scaledDerivBigONearOrigin_bilin_add one_pos mulCLM (scaledDerivBigO_zero_of_weightedAlgebraMap hw) fN') (by norm_num : (0 : ℝ) + 1 / 10 = 1 / 10)
  have q1 := scaledDerivBigONearOrigin_of_exponent_eq (scaledDerivBigONearOrigin_bilin_add one_pos mulCLM sN (scaledDerivBigO_zero_of_weightedAlgebraMap hw')) (by norm_num : (1 / 10 : ℝ) + 0 = 1 / 10)
  have q2 := scaledDerivBigONearOrigin_of_exponent_eq (scaledDerivBigONearOrigin_bilin_add one_pos mulCLM (scaledDerivBigO_zero_of_weightedAlgebraMap hw) sN') (by norm_num : (0 : ℝ) + 1 / 10 = 1 / 10)
  have t0 : ScaledDerivBigONearOrigin 0 1 (f * f') :=
    scaledDerivBigONearOrigin_congr_of_pos one_pos (scaledDerivBigONearOrigin_of_exponent_eq (scaledDerivBigONearOrigin_bilin_add one_pos mulCLM (scaledDerivBigO_zero_of_weightedAlgebraMap hw) (scaledDerivBigO_zero_of_weightedAlgebraMap hw')) (by norm_num)) fun z _ => rfl
  have tN : ScaledDerivBigONearOrigin (1 / 10) 1 (scaledCovariantDeriv y (f * f')) :=
    scaledDerivBigONearOrigin_congr_of_pos one_pos (scaledDerivBigONearOrigin_prodMk one_pos (scaledDerivBigONearOrigin_add_of_pos one_pos p1 p2) (scaledDerivBigONearOrigin_add_of_pos one_pos q1 q2)) fun z hz =>
      (scaledCovariantDeriv_mul y hw.contDiffOn hw'.contDiffOn hz.2).symm
  refine ⟨hsm, fun z hz => ?_, exists_common_scaledDerivBound_const (exists_scaledDerivBound_of_scaledDerivBigO one_pos tN (contDiffOn_scaledCovariantDeriv y _ hsm)) (exists_scaledDerivBound_of_scaledDerivBigO one_pos t0 hsm), ?_⟩
  · show f z * f' z * imaginaryUnitGauge = imaginaryUnitGauge * (f (-z) * f' (-z))
    rw [mul_assoc, hw'.mul_eq_mul_apply_neg z hz, ← mul_assoc, hw.mul_eq_mul_apply_neg z hz, mul_assoc]
  · have hA : ContDiffOn ℝ ∞ (fun z => mulCLM (f z - l) (f' z)) puncturedPlane := hs1.mul hw'.contDiffOn
    have hB : ContDiffOn ℝ ∞ (fun z => mulCLM l (f' z - l')) puncturedPlane := contDiffOn_const.mul hs2
    refine allDerivsWeightedL2AwayFromOrigin_congr (hA.add hB) (allDerivsWeightedL2AwayFromOrigin_add hA (allDerivsWeightedL2_bilin_of_allDerivsBounded mulCLM hs1 hw.exists_bound_away_from_origin hw'.contDiffOn (allDerivsBounded_of_weightedAlgebraMap hw')) hB
      (allDerivsWeightedL2AwayFromOrigin_clm_apply (mulCLM l) hs2 hw'.exists_bound_away_from_origin)) fun z _ => ?_
    show (f z - l) * f' z + l * (f' z - l') = f z * f' z - l * l'
    noncomm_ring

end

end WeightedDerivativeClosure
end MonopoleEquations
