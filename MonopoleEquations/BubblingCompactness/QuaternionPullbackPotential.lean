import MonopoleEquations.BubblingCompactness.ChargeDensityCotangentTensor
open scoped Quaternion RealInnerProductSpace ContDiff Topology Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace TopologicalChargePullbackIntegral
open GaugeAlgebraBracketFormulas MonopoleEquations.InfinitesimalGaugeAlgebra
variable {r s : ℕ}

def ofQuaternionCLM : ℍ →L[ℝ] RealFourSpace := LinearMap.toContinuousLinearMap
  { toFun := fun p => WithLp.toLp 2 ![p.re, p.imI, p.imJ, p.imK]
    map_add' := fun p q => by ext i; fin_cases i <;> simp
    map_smul' := fun c p => by ext i; fin_cases i <;> simp }

theorem ofQuaternionCLM_apply (p : ℍ) : ofQuaternionCLM p = WithLp.toLp 2 ![p.re, p.imI, p.imJ, p.imK] := rfl

theorem toQuaternion_ofQuaternionCLM (p : ℍ) : coordsToQuaternion (ofQuaternionCLM p) = p := by
  ext <;> simp [coordsToQuaternion, ofQuaternionCLM_apply]

theorem norm_ofQuaternionCLM (p : ℍ) : ‖ofQuaternionCLM p‖ = ‖p‖ := by
  have h1 : ‖ofQuaternionCLM p‖ ^ 2 = ‖p‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, sq ‖p‖, ← Quaternion.normSq_eq_norm_mul_self,
      Quaternion.normSq_def']
    simp [ofQuaternionCLM_apply]
  rw [← Real.sqrt_sq (norm_nonneg (ofQuaternionCLM p)), h1, Real.sqrt_sq (norm_nonneg p)]

theorem norm_factorQuaternion_of_mem_unitary (f : GaugeFactor r s) {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) :
    ‖factorQuaternion f g‖ = 1 := by
  have h : star (factorQuaternion f g) * factorQuaternion f g = 1 := by
    rw [← factorQuaternion_star, ← factorQuaternion_mul, Unitary.star_mul_self_of_mem hg, factorQuaternion_one]
  rw [Quaternion.star_mul_self] at h
  have h2 : Quaternion.normSq (factorQuaternion f g) = 1 := by
    have := congrArg (fun q : ℍ => q.re) h
    simpa using this
  rw [Quaternion.normSq_eq_norm_mul_self] at h2
  nlinarith [norm_nonneg (factorQuaternion f g)]

theorem exists_contDiff_eqOn_zero_eqOn_one_compl {K Ω : Set RealFourSpace} (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) :
    ∃ (L1 L2 : Set RealFourSpace) (χ : RealFourSpace → ℝ), IsCompact L2 ∧ L2 ⊆ Ω ∧ K ⊆ interior L1 ∧
      L1 ⊆ interior L2 ∧ ContDiff ℝ ∞ χ ∧ EqOn χ 0 L1 ∧ EqOn χ 1 (interior L2)ᶜ := by
  obtain ⟨L1, hL1, hKL1, hL1Ω⟩ := exists_compact_between hK hΩ hKΩ
  obtain ⟨L2, hL2, hL12, hL2Ω⟩ := exists_compact_between hL1 hΩ hL1Ω
  obtain ⟨χ, h0, h1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := ⊤) 𝓘(ℝ, RealFourSpace)
    hL1.isClosed isOpen_interior.isClosed_compl (disjoint_compl_right_iff_subset.2 hL12)
  exact ⟨L1, L2, χ, hL2, hL2Ω, hKL1, hL12, contMDiff_iff_contDiff.1 χ.contMDiff, h0, h1⟩

theorem det_eq_zero_of_forall_apply_two_eq_zero {L : RealFourSpace →L[ℝ] RealFourSpace} (h : ∀ v, L v 2 = 0) : L.det = 0 := by
  by_contra hd
  have hu : IsUnit (L : RealFourSpace →ₗ[ℝ] RealFourSpace) :=
    (LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hd)
  obtain ⟨v, hv⟩ := ((Module.End.isUnit_iff _).1 hu).2 (EuclideanSpace.single 2 1)
  have h2 := h v
  rw [show L v = (L : RealFourSpace →ₗ[ℝ] RealFourSpace) v from rfl, hv] at h2
  simp at h2

theorem det_fderiv_eq_zero_of_forall_apply_two_eq_zero {G : RealFourSpace → RealFourSpace} {x : RealFourSpace} (hG : DifferentiableAt ℝ G x)
    (h : ∀ y, G y 2 = 0) : (fderiv ℝ G x).det = 0 := by
  have h1 : HasFDerivAt ((piLpProj ℝ 2) ∘ G) ((piLpProj ℝ 2).comp (fderiv ℝ G x)) x :=
    (piLpProj ℝ 2).hasFDerivAt.comp x hG.hasFDerivAt
  have h2 : (piLpProj ℝ 2) ∘ G = fun _ => (0 : ℝ) := funext fun y => h y
  rw [h2] at h1
  have h3 := h1.unique (hasFDerivAt_const (0 : ℝ) x)
  apply det_eq_zero_of_forall_apply_two_eq_zero
  intro v
  have := congrArg (fun T : RealFourSpace →L[ℝ] ℝ => T v) h3
  simpa using this

theorem sum_mul_imCoords_quaternionBasis_mul_star (w : RealFourSpace) (p : ℍ) (k : Fin 3) :
    ∑ j, w j * imCoords (quaternionBasis j * star p) k = imCoords (coordsToQuaternion w * star p) k := by
  fin_cases k <;> simp [imCoords, quaternionBasis, coordsToQuaternion, Fin.sum_univ_four]

theorem pullbackPotential_eq_cotangentTensorMap_gaugeTransform {A0 : GaugePotential 1 0} (hA0 : ∀ y : RealFourSpace, 1 / 2 ≤ ‖y‖ → ∀ i k,
      A0 y i (.inl (0, k)) = -(imCoords (quaternionBasis i * star (coordsToQuaternion y)) k) / ‖y‖ ^ 2)
    {G : RealFourSpace → RealFourSpace} {g : RealFourSpace → GaugeAmbientAlgebra r s} {f : GaugeFactor r s} {x : RealFourSpace}
    (hG : ∀ v, fderiv ℝ G x v = ofQuaternionCLM (factorQuaternion f (fderiv ℝ g x v)))
    (hGx : G x = ofQuaternionCLM (factorQuaternion f (g x))) (hn : ‖factorQuaternion f (g x)‖ = 1) :
    pullbackPotential A0 G (fderiv ℝ G) x = slotwiseLinearMap (projFactorInfinitesimal f) (gaugeTransform Frame.flat g 0 x) := by
  have hnG : ‖G x‖ = 1 := by rw [hGx, norm_ofQuaternionCLM, hn]
  ext i β
  rcases β with ⟨a, k⟩ | b
  · obtain rfl : a = 0 := Subsingleton.elim a 0
    have hL : (pullbackPotential A0 G (fderiv ℝ G) x) i (.inl (0, k)) =
        ∑ j, fderiv ℝ G x (EuclideanSpace.single i 1) j * A0 (G x) j (.inl (0, k)) := by
      simp [pullbackPotential, pullbackTensorMap]
    have hA : ∀ j, A0 (G x) j (.inl (0, k)) = -(imCoords (quaternionBasis j * star (factorQuaternion f (g x))) k) := by
      intro j
      rw [hA0 (G x) (by rw [hnG]; norm_num) j k, hnG, hGx, toQuaternion_ofQuaternionCLM]
      simp
    rw [hL]
    simp only [hA, hG, mul_neg, Finset.sum_neg_distrib, sum_mul_imCoords_quaternionBasis_mul_star, toQuaternion_ofQuaternionCLM]
    simp only [cotangentTensorMap_apply, gaugeTransform, Pi.zero_apply, PiLp.zero_apply, map_zero,
      zero_sub, map_neg, projFactorInfinitesimal_ofGaugeAlgebra, PiLp.neg_apply, ofGaugeAlgebra_inl, factorToUnitQuaternionAlgebra_fst, factorQuaternion_mul, factorQuaternion_star,
      Frame.directionalDeriv, flat_basisVector]
  · exact b.elim0

end TopologicalChargePullbackIntegral
end MonopoleEquations
