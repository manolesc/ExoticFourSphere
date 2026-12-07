import MonopoleEquations.NeckMetricEstimates.LocalIsometryQuaternionAction
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Set Filter
noncomputable section
namespace MonopoleEquations.LocalIsometryInvariance
open MonopoleEquations

theorem cotangentTensorMap_cotangentTensorMap_apply (O : RealFourSpace →L[ℝ] RealFourSpace) (F : CotangentTensor (CotangentTensor ℝ)) (i j : Fin 4) :
    pullbackTensorMap O (pullbackTensorMap O (1 : ℝ →L[ℝ] ℝ)) F i j =
      ∑ k, ∑ l, (O (EuclideanSpace.single i 1) k * O (EuclideanSpace.single j 1) l) * F k l := by
  simp [pullbackTensorMap, piLpCLM_apply, Finset.mul_sum, mul_assoc]

theorem curvature_smul_eq_antisymmetrize_smul {e : Frame} {U : Set RealFourSpace} {w : RealFourSpace → RealFourSpace} (hU : IsOpen U) (hw : ContDiffOn ℝ ∞ w U)
    {x : RealFourSpace} (hx : x ∈ U) (Q : ℍ →L[ℝ] ℍ) (i j : Fin 4) :
    curvature e (fun y i => w y i • Q) x i j = antisymmetrize ℝ (covariantDeriv e (Connection.cotangentTensor 0 e) w x) i j • Q := by
  have hd : DifferentiableAt ℝ w x := (hw.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hdj : ∀ b, DifferentiableAt ℝ (fun y => w y b) x := fun b =>
    (piLpProj ℝ b).differentiableAt.comp x hd
  have hdQ : ∀ a b, e.directionalDeriv a (fun y => w y b • Q) x = e.directionalDeriv a (fun y => w y b) x • Q := by
    intro a b
    unfold Frame.directionalDeriv
    rw [fderiv_smul_const (hdj b)]
    rfl
  have h1 : ∀ a b, covariantDeriv e (Connection.cotangentTensor 0 e) w x a b = e.directionalDeriv a (fun y => w y b) x - ∑ k, e.connectionCoeff a b k x * w x k := by
    intro a b
    change covariantDerivAlong e (Connection.cotangentTensor 0 e) a w x b = _
    rw [covariantDerivAlong_cotangentTensor_apply hd]; simp [covariantDerivAlong]
  have hs : antisymmetrize ℝ (covariantDeriv e (Connection.cotangentTensor 0 e) w x) i j =
      e.directionalDeriv i (fun y => w y j) x - e.directionalDeriv j (fun y => w y i) x - ∑ k, e.structureCoeff i j k x * w x k := by
    simp only [antisymmetrize, cotangentTensorEntry, piLpCLM_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
      piLpProj_apply, h1]
    rw [show ∑ k, e.structureCoeff i j k x * w x k = ∑ k, (e.connectionCoeff i j k x - e.connectionCoeff j i k x) * w x k from by
      simp [Frame.connectionCoeff_sub_swap]]
    simp only [sub_mul, Finset.sum_sub_distrib]; ring
  rw [hs]
  simp only [curvature, hdQ, smul_mul_smul_comm, Finset.sum_smul, smul_smul, sub_smul]
  rw [mul_comm (w x j) (w x i), sub_self, add_zero]

theorem contDiffOn_connectionFormICoeff {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) : ContDiffOn ℝ ∞ e.connectionFormICoeff U := by
  have h : ∀ i, ContDiffOn ℝ ∞ (fun y => (e.selfDualConnectionForm y i).imI) U := by
    intro i
    have hs : ContDiffOn ℝ ∞ (fun y => e.selfDualConnectionForm y i) U := contDiffOn_pi.1 he.contDiffOn_selfDualConnectionForm i
    refine ((contDiffOn_const (c := imaginaryUnits 0)).inner ℝ hs).congr fun y _ => ?_
    rw [← QuaternionicConnectionTensor.imCoords_eq_inner]; rfl
  exact contDiffOn_toLp h

theorem contDiffOn_scaledComplexGradient {e : Frame} {U : Set RealFourSpace} {f : RealFourSpace → ℝ} (c : ℝ) (he : e.IsSmoothOn U)
    (hf : ContDiffOn ℝ ∞ f U) : ContDiffOn ℝ ∞ (e.scaledComplexGradient c f) U := by
  unfold Frame.scaledComplexGradient complexStructure
  exact ((leftRightMulCLM (imaginaryUnits 0) 1).contDiff.comp_contDiffOn (contDiffOn_covariantDeriv he contDiffOn_const hf)).const_smul (-c)

theorem contDiffOn_coord_smul_const {U : Set RealFourSpace} {w : RealFourSpace → RealFourSpace} (hw : ContDiffOn ℝ ∞ w U) (Q : ℍ →L[ℝ] ℍ) :
    ContDiffOn ℝ ∞ (fun y (i : Fin 4) => w y i • Q) U := by
  exact contDiffOn_pi.2 fun i => ((piLpProj ℝ i).contDiff.comp_contDiffOn hw).smul contDiffOn_const

theorem twistedConnection_leftMulRep_eq (e : Frame) (A : GaugePotential 0 0) (θ : RealFourSpace → RealFourSpace) :
    leftMulRep.twistedConnection e A θ = fun y (i : Fin 4) => (e.connectionFormICoeff y + θ y) i • leftMulRep.quaternionMul (imaginaryUnits 0) := by
  funext y i; simp [QuaternionicRepresentation.twistedConnection, leftMulRep_infinitesimalAction]

def quaternionStarCLM : ℍ →L[ℝ] ℍ := LinearMap.toContinuousLinearMap
  { toFun := star, map_add' := star_add, map_smul' := fun c a => Quaternion.star_smul c a }

theorem star_mul_self_and_mul_star_of_norm_eq_one {p : ℍ} (hp : ‖p‖ = 1) : star p * p = 1 ∧ p * star p = 1 := by
  have h := re_sq_add_imI_sq_add_imJ_sq_add_imK_sq_eq_one hp
  constructor <;> ext <;>
    simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;>
    first | linear_combination h | ring

theorem exists_local_isTransition_of_isLocalIsometry [Fact OrthogonalComplexStructureFacts] {e e' : Frame} {U U' : Set RealFourSpace} {ψ : RealFourSpace → RealFourSpace}
    {O : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)} (hI : e.IsLocalIsometry U e' U' ψ O) {x : RealFourSpace} (hx : x ∈ U)
    (hO : ∀ᶠ y in 𝓝 x, IsOrientedOrthogonalNormalizingIf (O y) True) :
    ∃ V : Set RealFourSpace, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ ∃ k : RealFourSpace → SpinGaugeMonoid 0 0, IsTransition e V e' U' ψ k ∧
      ∀ y ∈ V, NormalizesImagI (k y).1 ∧ ‖(k y).1‖ = 1 ∧ ‖(k y).2.1‖ = 1 := by
  obtain ⟨N, pj, qj, hN, hcov⟩ := (Fact.out (p := SpinCoverLiftProperties)).exists_local_sections
  have hOx : IsOrientedOrthogonalNormalizingIf (O x) True := hO.self_of_nhds
  obtain ⟨⟨j, hj⟩, -⟩ := hcov (O x) hOx.1 hOx.2.1
  have hsO : ContDiffOn ℝ ∞ O U := (Fact.out (p := LocalIsometryNaturality)).contDiffOn_frameChange hI
  have hUo : IsOpen U := hI.source_smoothOn.isOpen
  set V := U ∩ O ⁻¹' N j ∩ interior {y | IsOrientedOrthogonalNormalizingIf (O y) True} with hV
  have hVo : IsOpen V := (hsO.continuousOn.isOpen_inter_preimage hUo (hN j).1).inter isOpen_interior
  have hxV : x ∈ V := ⟨⟨hx, hj⟩, mem_interior_iff_mem_nhds.2 hO⟩
  have hVU : V ⊆ U := fun y hy => hy.1.1
  have hL : ∀ y ∈ V, IsOrientedOrthogonalNormalizingIf (O y) True := fun y hy => (interior_subset hy.2 : y ∈ {y | IsOrientedOrthogonalNormalizingIf (O y) True})
  have hNV : ∀ y ∈ V, O y ∈ N j := fun y hy => hy.1.2
  have hpq : ∀ y ∈ V, ‖pj j (O y)‖ = 1 ∧ ‖qj j (O y)‖ = 1 ∧ leftRightMulCLM (pj j (O y)) (qj j (O y)) = O y :=
    fun y hy => (hcov (O y) (hL y hy).1 (hL y hy).2.1).2 j (hNV y hy)
  set k : RealFourSpace → SpinGaugeMonoid 0 0 := fun y => (star (pj j (O y)), star (qj j (O y)), 1) with hk
  have hTO : ∀ y ∈ V, SpinGaugeMonoid.frameChange k y = O y := by
    intro y hy; simp only [SpinGaugeMonoid.frameChange, hk, star_star]; exact (hpq y hy).2.2
  have hp_s : ContDiffOn ℝ ∞ (fun y => pj j (O y)) V := (hN j).2.1.comp (hsO.mono hVU) hNV
  have hq_s : ContDiffOn ℝ ∞ (fun y => qj j (O y)) V := (hN j).2.2.comp (hsO.mono hVU) hNV
  have hks : ContDiffOn ℝ ∞ k V :=
    (quaternionStarCLM.contDiff.comp_contDiffOn hp_s).prodMk
      ((quaternionStarCLM.contDiff.comp_contDiffOn hq_s).prodMk contDiffOn_const)
  have hu : ∀ y ∈ V, k y ∈ unitary (SpinGaugeMonoid 0 0) := by
    intro y hy
    obtain ⟨hp1, hq1, -⟩ := hpq y hy
    obtain ⟨a1, a2⟩ := star_mul_self_and_mul_star_of_norm_eq_one hp1
    obtain ⟨b1, b2⟩ := star_mul_self_and_mul_star_of_norm_eq_one hq1
    refine Unitary.mem_iff.2 ⟨?_, ?_⟩ <;> refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp [hk, a1, a2, b1, b2]
  refine ⟨V, hVo, hxV, hVU, k, ⟨⟨hI.source_smoothOn.mono hVo hVU, hI.target_smoothOn, hI.contDiffOn.mono hVU,
    hI.mapsTo.mono_left hVU, fun y hy v => ?_, fun y hy => ?_⟩, hks, hu⟩, fun y hy => ?_⟩
  · rw [hTO y hy]; exact hI.norm_frameChange_apply y (hVU hy) v
  · rw [hTO y hy]; exact hI.fderiv_comp_frame_eq y (hVU hy)
  · obtain ⟨hp1, hq1, hact⟩ := hpq y hy
    obtain ⟨-, hJ, hst, -⟩ := (Fact.out (p := OrthogonalComplexStructureFacts)).isOrientedOrthogonalNormalizingIf_quaternionAction _ _ hp1 hq1
    refine ⟨hst.1 (hJ.1 (by rw [hact]; exact (hL y hy).2.2 trivial)), ?_, ?_⟩
    · simp [hk, hp1]
    · simp [hk, hq1]

end MonopoleEquations.LocalIsometryInvariance
