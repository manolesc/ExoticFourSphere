import MonopoleEquations.NeckMetricEstimates.LocalIsometryInvariance
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Set Filter
noncomputable section
namespace MonopoleEquations.LocalIsometryInvariance
open MonopoleEquations

theorem norm_covariantDeriv_comp_eq_of_isLocalIsometry {e e' : Frame} {U U' : Set RealFourSpace} {ψ : RealFourSpace → RealFourSpace} {O : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)}
    {f' : RealFourSpace → ℝ} (hI : e.IsLocalIsometry U e' U' ψ O) (hf' : ContDiffOn ℝ ∞ f' U') {x : RealFourSpace} (hx : x ∈ U) :
    ‖covariantDeriv e (0 : Connection ℝ) (f' ∘ ψ) x‖ = ‖covariantDeriv e' (0 : Connection ℝ) f' (ψ x)‖ := by
  have IC : NaturalUnderLocalIsometry := Fact.out
  have IA : LocalIsometryNaturality := Fact.out
  have hPar0 : IsParallel e U ((0 : Connection ℝ).pullback ψ O) (0 : Connection ℝ) (fun _ => (1 : ℝ →L[ℝ] ℝ)) :=
    ⟨contDiffOn_const, fun y _ i => by simp [Frame.directionalDeriv, Connection.pullback]⟩
  have h := (IC.covariantDeriv_eq_of_isParallel (u := f' ∘ ψ) (u' := f') hI hPar0 contDiffOn_const hf'
    (fun y _ => by simp) x hx).1
  rw [h]; exact (IA.norm_cotangentTensorMap (hI.norm_frameChange_apply x hx) (fun v => by simp)).1 _

theorem eq_conjImMatrix_mul_of_smul_mul_eq {k1 : ℍ} (hN : NormalizesImagI k1) (h1 : ‖k1‖ = 1) (a G : ℝ)
    (h : a • (imaginaryUnits 0 * k1) = G • (k1 * imaginaryUnits 0)) : a = conjImMatrix k1 0 0 * G := by
  rw [imaginaryUnits_zero_mul hN h1, smul_smul] at h
  have hk : k1 ≠ 0 := norm_ne_zero_iff.1 (by rw [h1]; norm_num)
  have hq : imaginaryUnits 0 ≠ 0 := by
    intro h0; have := congrArg (fun q : ℍ => q.imI) h0; simp [imaginaryUnits] at this
  have h2 := smul_left_injective ℝ (mul_ne_zero hk hq) h
  have hε := conjImMatrix_zero_zero_sq hN h1
  linear_combination conjImMatrix k1 0 0 * h2 - a * hε

theorem norm_connectionForm_twistCurvature_eq_of_isLocalIsometry [Fact OrthogonalComplexStructureFacts] [Fact TwistedConnectionCovariance] {e e' : Frame} {U U' : Set RealFourSpace} {ψ : RealFourSpace → RealFourSpace}
    {O : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)} {f' : RealFourSpace → ℝ} (hI : e.IsLocalIsometry U e' U' ψ O)
    (hf' : ContDiffOn ℝ ∞ f' U') {x : RealFourSpace} (hx : x ∈ U) (hO : ∀ᶠ y in 𝓝 x, IsOrientedOrthogonalNormalizingIf (O y) True) :
    ‖e.connectionFormJKPart x‖ = ‖e'.connectionFormJKPart (ψ x)‖ ∧
    ‖e.twistSelfDualCurvature (e.scaledComplexGradient (1 / 4) (f' ∘ ψ)) x - unitSelfDualI‖ = ‖e'.twistSelfDualCurvature (e'.scaledComplexGradient (1 / 4) f') (ψ x) - unitSelfDualI‖ ∧
    ‖e.twistAntiSelfDualCurvature (e.scaledComplexGradient (1 / 4) (f' ∘ ψ)) x‖ = ‖e'.twistAntiSelfDualCurvature (e'.scaledComplexGradient (1 / 4) f') (ψ x)‖ := by
  obtain ⟨V, hVo, hxV, hVU, k, hT, hk⟩ := exists_local_isTransition_of_isLocalIsometry hI hx hO
  have hf : ContDiffOn ℝ ∞ (f' ∘ ψ) V := hf'.comp (hI.contDiffOn.mono hVU) (hI.mapsTo.mono_left hVU)
  have WC0 : TwistedConnectionCovariance := Fact.out (p := TwistedConnectionCovariance)
  unfold TwistedConnectionCovariance at WC0
  obtain ⟨hPar, hrest⟩ := WC0 (P := leftMulRep) (A' := 0) (f := f' ∘ ψ) (f' := f') (Ψ' := 0)
    (A := transitionPotential e ψ k 0) (Ψ := fun y => leftMulRep.positiveAction (k y) 0) (1 / 4) leftMulRep_isQuaternionicUnitary hT
    (fun y hy => (hk y hy).1) contDiffOn_const hf' contDiffOn_const (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)
  have hx' := hrest x hxV
  dsimp only at hx'
  obtain ⟨-, -, hkap, -, -, -, -, -, hphi0, -⟩ := hx'
  refine ⟨hkap, ?_⟩
  have he := hT.isLocalIsometry.source_smoothOn
  have he' := hT.isLocalIsometry.target_smoothOn
  have hψx : ψ x ∈ U' := hI.mapsTo hx
  have hwV : ContDiffOn ℝ ∞ (fun y => e.connectionFormICoeff y + e.scaledComplexGradient (1 / 4) (f' ∘ ψ) y) V :=
    (contDiffOn_connectionFormICoeff he).add (contDiffOn_scaledComplexGradient _ he hf)
  have hwU' : ContDiffOn ℝ ∞ (fun y => e'.connectionFormICoeff y + e'.scaledComplexGradient (1 / 4) f' y) U' :=
    (contDiffOn_connectionFormICoeff he').add (contDiffOn_scaledComplexGradient _ he' hf')
  rw [twistedConnection_leftMulRep_eq, twistedConnection_leftMulRep_eq] at hPar
  have hΓ's := contDiffOn_coord_smul_const hwU' (leftMulRep.quaternionMul (imaginaryUnits 0))
  have hpull_s := ((Fact.out (p := LocalIsometryNaturality)).isMetricOn_pullback hT.isLocalIsometry).1 hΓ's
  obtain ⟨hN1, h1, h2⟩ := hk x hxV
  have hε := conjImMatrix_zero_zero_sq hN1 h1
  have hFF : antisymmetrize ℝ (covariantDeriv e (Connection.cotangentTensor 0 e) (fun y => e.connectionFormICoeff y + e.scaledComplexGradient (1 / 4) (f' ∘ ψ) y) x) =
      conjImMatrix (k x).1 0 0 • pullbackTensorMap (SpinGaugeMonoid.frameChange k x) (pullbackTensorMap (SpinGaugeMonoid.frameChange k x) 1)
        (antisymmetrize ℝ (covariantDeriv e' (Connection.cotangentTensor 0 e') (fun y => e'.connectionFormICoeff y + e'.scaledComplexGradient (1 / 4) f' y) (ψ x))) := by
    ext i j
    have c1 := (Fact.out (p := ParallelMapProperties)).curvature_comp_eq_comp_curvature he hpull_s (contDiffOn_coord_smul_const hwV _) hPar x hxV i j
    rw [(Fact.out (p := NaturalUnderLocalIsometry)).curvature_pullback hT.isLocalIsometry hΓ's x hxV i j, curvature_smul_eq_antisymmetrize_smul hVo hwV hxV _ i j] at c1
    simp only [curvature_smul_eq_antisymmetrize_smul he'.isOpen hwU' hψx _, smul_smul] at c1
    have c2 := congrArg (fun L : ℍ →L[ℝ] ℍ => L 1) c1
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sum_apply, leftMulRep_positiveAction, leftMulRep_quaternionMul, mul_one, Finset.mul_sum, mul_smul_comm] at c2
    simp only [← Finset.sum_smul] at c2
    have c3 := eq_conjImMatrix_mul_of_smul_mul_eq hN1 h1 _ _ c2
    rw [c3]
    simp only [PiLp.smul_apply, smul_eq_mul]
    rw [cotangentTensorMap_cotangentTensorMap_apply]
  obtain ⟨hP, hM⟩ := selfDualPart_antiSelfDualPart_of_eq_smul_cotangentTensorMap h1 h2 _ _ _ (antisymmetrize_apply_swap _) hFF
  have habs : ‖conjImMatrix (k x).1 0 0‖ = 1 := by
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs, hε, Real.sqrt_one]
  have hnP : ‖e.twistSelfDualCurvature (e.scaledComplexGradient (1 / 4) (f' ∘ ψ)) x‖ = ‖e'.twistSelfDualCurvature (e'.scaledComplexGradient (1 / 4) f') (ψ x)‖ := by
    change ‖selfDualComponents ℝ _‖ = ‖selfDualComponents ℝ _‖
    rw [hP, norm_smul, (norm_selfDualTensorMap h1 h2 _).1, habs, one_mul]
  refine ⟨?_, ?_⟩
  · have a1 := norm_sub_unitSelfDualI_sq (e.twistSelfDualCurvature (e.scaledComplexGradient (1 / 4) (f' ∘ ψ)) x)
    have a2 := norm_sub_unitSelfDualI_sq (e'.twistSelfDualCurvature (e'.scaledComplexGradient (1 / 4) f') (ψ x))
    rw [hnP, hphi0, ← a2] at a1
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 a1
  · change ‖antiSelfDualComponents ℝ _‖ = ‖antiSelfDualComponents ℝ _‖
    rw [hM, norm_smul, (norm_selfDualTensorMap h1 h2 _).2, habs, one_mul]

theorem curvatureQuantitiesIsometryInvariant [Fact OrthogonalComplexStructureFacts] [Fact TwistedConnectionCovariance] : CurvatureQuantitiesIsometryInvariant := by
  intro e e' U U' ψ O f' hI hf' x hx
  exact ⟨norm_covariantDeriv_comp_eq_of_isLocalIsometry hI hf' hx, ((Fact.out : NaturalUnderLocalIsometry).curvatureAsTensor_eq_and_scalarCurvature_eq hI x hx).2, fun hO => norm_connectionForm_twistCurvature_eq_of_isLocalIsometry hI hf' hx hO⟩

end MonopoleEquations.LocalIsometryInvariance

namespace MonopoleEquations
theorem curvatureQuantitiesIsometryInvariant [Fact OrthogonalComplexStructureFacts] [Fact TwistedConnectionCovariance] : CurvatureQuantitiesIsometryInvariant := LocalIsometryInvariance.curvatureQuantitiesIsometryInvariant
instance instFactCurvatureQuantitiesIsometryInvariant [Fact OrthogonalComplexStructureFacts] [Fact TwistedConnectionCovariance] : Fact CurvatureQuantitiesIsometryInvariant :=
  ⟨curvatureQuantitiesIsometryInvariant⟩
end MonopoleEquations
