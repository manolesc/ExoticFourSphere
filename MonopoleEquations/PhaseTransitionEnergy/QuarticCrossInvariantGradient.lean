import MonopoleEquations.PhaseTransitionEnergy.PhaseTransitionCutoffData
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentation
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
noncomputable section
namespace MonopoleEquations
namespace QuarticCrossInvariantDeriv

theorem quaternionMul_cos_sin (hV : BifundamentalDoubletSecondRepIsQuaternionicUnitary) (s : ℝ) (v : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)) :
    bifundamentalDoubletSecondRep.quaternionMul (quaternionMk (Real.cos s) (Real.sin s) 0 0) v = Real.cos s • v + Real.sin s • bifundamentalDoubletSecondRep.quaternionMul (imaginaryUnits 0) v := by
  have hp : quaternionMk (Real.cos s) (Real.sin s) 0 0 = Real.cos s • (1 : ℍ) + Real.sin s • imaginaryUnits 0 := by
    ext <;> simp [quaternionMk, imaginaryUnits] <;> first | (show _ = Real.sin s * 0; simp) | (show Real.sin s • (0:ℝ) = 0; simp) | (show Real.sin s = Real.sin s * 1; simp)
  rw [hp, map_add, map_smul, map_smul, (hV : bifundamentalDoubletSecondRep.IsQuaternionicUnitary).quaternionMul_one]
  rfl

theorem norm_quaternionMk_cos_sin (s : ℝ) : ‖quaternionMk (Real.cos s) (Real.sin s) 0 0‖ = 1 := by
  have h := Quaternion.normSq_eq_norm_mul_self (quaternionMk (Real.cos s) (Real.sin s) 0 0)
  have h2 : Quaternion.normSq (quaternionMk (Real.cos s) (Real.sin s) 0 0) = 1 := by
    rw [Quaternion.normSq_def']; simp [quaternionMk]
  rw [h2] at h
  have h0 := norm_nonneg (quaternionMk (Real.cos s) (Real.sin s) 0 0)
  nlinarith

theorem fderiv_quarticCrossInvariant_quaternionMul (hT : QuarticCrossInvariantProperties) (hV : BifundamentalDoubletSecondRepIsQuaternionicUnitary) (v : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)) :
    fderiv ℝ quarticCrossInvariant v (bifundamentalDoubletSecondRep.quaternionMul (imaginaryUnits 0) v) = 0 := by
  set w := bifundamentalDoubletSecondRep.quaternionMul (imaginaryUnits 0) v
  have hc : HasDerivAt (fun s : ℝ => Real.cos s • v + Real.sin s • w) w 0 := by
    have h1 := ((Real.hasDerivAt_cos 0).smul_const v).add ((Real.hasDerivAt_sin 0).smul_const w)
    exact h1.congr_deriv (by simp)
  have hθ : HasFDerivAt quarticCrossInvariant (fderiv ℝ quarticCrossInvariant v) (Real.cos 0 • v + Real.sin 0 • w) := by
    simpa using ((hT.1.differentiable (by simp)) v).hasFDerivAt
  have h2 := hθ.comp_hasDerivAt (0 : ℝ) hc
  have hconst : (quarticCrossInvariant ∘ fun s : ℝ => Real.cos s • v + Real.sin s • w) = fun _ => quarticCrossInvariant v := by
    funext s
    simp only [Function.comp_apply]
    rw [← quaternionMul_cos_sin hV s v]
    exact hT.2.2.2.1 _ v (norm_quaternionMk_cos_sin s) (by simp [quaternionMk]) (by simp [quaternionMk])
  rw [hconst] at h2
  exact (h2.unique (hasDerivAt_const _ _)).symm ▸ rfl

theorem fderiv_quarticCrossInvariant_infinitesimalAction (hT : QuarticCrossInvariantProperties) (hV : BifundamentalDoubletSecondRepIsQuaternionicUnitary) (ξ : InfinitesimalGaugeAlgebra 2 2) (v : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)) :
    fderiv ℝ quarticCrossInvariant v (bifundamentalDoubletSecondRep.infinitesimalAction ξ v) = 0 := by
  have h : bifundamentalDoubletSecondRep.IsQuaternionicUnitary := hV
  have hγ : HasDerivAt (fun u : ℝ => NormedSpace.exp (u • InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ))
      (NormedSpace.exp ((0 : ℝ) • InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) * InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) 0 :=
    hasDerivAt_exp_smul_const (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) 0
  have hA : HasDerivAt (fun u : ℝ => bifundamentalDoubletSecondRep.groupAction (NormedSpace.exp (u • InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ)))
      (fderiv ℝ bifundamentalDoubletSecondRep.groupAction 1 (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ)) 0 :=
    ((QuaternionicActionDerivative.hasFDerivAt_groupAction h _).comp_hasDerivAt (0 : ℝ) hγ).congr_deriv (by simp)
  have hc : HasDerivAt (fun u : ℝ => bifundamentalDoubletSecondRep.groupAction (NormedSpace.exp (u • InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ)) v)
      (bifundamentalDoubletSecondRep.infinitesimalAction ξ v) 0 := by
    have := ((ContinuousLinearMap.apply ℝ (QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)) v).hasFDerivAt).comp_hasDerivAt (0 : ℝ) hA
    exact this
  have hθ : HasFDerivAt quarticCrossInvariant (fderiv ℝ quarticCrossInvariant v) (bifundamentalDoubletSecondRep.groupAction (NormedSpace.exp ((0 : ℝ) • InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ)) v) := by
    simpa [h.groupAction_one] using ((hT.1.differentiable (by simp)) v).hasFDerivAt
  have h2 := hθ.comp_hasDerivAt (0 : ℝ) hc
  have hconst : (quarticCrossInvariant ∘ fun u : ℝ => bifundamentalDoubletSecondRep.groupAction (NormedSpace.exp (u • InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ)) v) =
      fun _ => quarticCrossInvariant v := by
    funext u
    simp only [Function.comp_apply]
    apply hT.2.2.1
    rw [← map_smul]; exact exp_toGaugeAlgebra_mem_unitary _
  rw [hconst] at h2
  exact (h2.unique (hasDerivAt_const _ _)).symm ▸ rfl

theorem covariantDeriv_quarticCrossInvariant (hT : QuarticCrossInvariantProperties) (hV : BifundamentalDoubletSecondRepIsQuaternionicUnitary) (e : Frame) (A : GaugePotential 2 2) (θ : RealFourSpace → RealFourSpace)
    (Ψ : RealFourSpace → QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)) (x : RealFourSpace) (hΨ : DifferentiableAt ℝ Ψ x) (i : Fin 4) :
    covariantDeriv e (0 : Connection ℝ) (fun y => quarticCrossInvariant (Ψ y)) x i =
      fderiv ℝ quarticCrossInvariant (Ψ x) (covariantDeriv e (bifundamentalDoubletSecondRep.twistedConnection e A θ) Ψ x i) := by
  have hd : DifferentiableAt ℝ quarticCrossInvariant (Ψ x) := (hT.1.differentiable (by simp)) _
  simp only [covariantDeriv, covariantDerivAlong, Frame.directionalDeriv, PiLp.toLp_apply, QuaternionicRepresentation.twistedConnection, Pi.zero_apply,
    ContinuousLinearMap.zero_apply, add_zero]
  rw [fderiv_fun_comp x hd hΨ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, map_add, map_add, map_smul, fderiv_quarticCrossInvariant_quaternionMul hT hV, fderiv_quarticCrossInvariant_infinitesimalAction hT hV]
  simp

theorem norm_le_of_forall_apply_eq (L : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2) →L[ℝ] ℝ) (B : CotangentTensor (QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2))) (u : RealFourSpace)
    (hu : ∀ i, u i = L (B i)) : ‖u‖ ≤ ‖L‖ * ‖B‖ := by
  have h1 : ‖u‖ ^ 2 ≤ (‖L‖ * ‖B‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hu i, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm _) 2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h1

theorem mul_imaginaryUnits_zero (p : ℍ) : p * imaginaryUnits 0 = quaternionMk (-p.imI) p.re p.imK (-p.imJ) := by
  ext
  · rw [Quaternion.re_mul]; simp [imaginaryUnits, quaternionMk]
  · rw [Quaternion.imI_mul]; simp [imaginaryUnits, quaternionMk]
  · rw [Quaternion.imJ_mul]; simp [imaginaryUnits, quaternionMk]
  · rw [Quaternion.imK_mul]; simp [imaginaryUnits, quaternionMk]

theorem conjImagISign_eq (p : ℍ) : conjImagISign p = p.re ^ 2 + p.imI ^ 2 - p.imJ ^ 2 - p.imK ^ 2 := by
  simp only [conjImagISign, conjImMatrix, imCoords, mul_imaginaryUnits_zero]
  rw [Quaternion.imI_mul]
  simp [quaternionMk]
  ring

theorem conjImagISign_eq_one_of_imJ_imK_eq_zero {p : ℍ} (hp : ‖p‖ = 1) (hJ : p.imJ = 0) (hK : p.imK = 0) : conjImagISign p = 1 := by
  have h := Quaternion.normSq_eq_norm_mul_self p
  rw [hp, Quaternion.normSq_def', hJ, hK] at h
  rw [conjImagISign_eq, hJ, hK]
  nlinarith

theorem conjImagISign_eq_neg_one_of_re_imI_eq_zero {p : ℍ} (hp : ‖p‖ = 1) (hR : p.re = 0) (hI : p.imI = 0) : conjImagISign p = -1 := by
  have h := Quaternion.normSq_eq_norm_mul_self p
  rw [hp, Quaternion.normSq_def', hR, hI] at h
  rw [conjImagISign_eq, hR, hI]
  nlinarith

theorem norm_fst_eq_one_and_snd_snd_mem_unitary {k : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) :
    ‖k.1‖ = 1 ∧ k.2.2 ∈ unitary (GaugeAmbientAlgebra 2 2) := by
  have h1 : star k * k = 1 := Unitary.star_mul_self_of_mem hk
  have h2 : k * star k = 1 := Unitary.mul_star_self_of_mem hk
  refine ⟨?_, ?_⟩
  · have e : star k.1 * k.1 = 1 := by simpa using congrArg (fun z : SpinGaugeMonoid 2 2 => z.1) h1
    rw [Quaternion.star_mul_self] at e
    have e2 : Quaternion.normSq k.1 = 1 := by simpa using congrArg (fun q : ℍ => q.re) e
    rw [Quaternion.normSq_eq_norm_mul_self] at e2
    nlinarith [norm_nonneg k.1]
  · exact ⟨by simpa using congrArg (fun z : SpinGaugeMonoid 2 2 => z.2.2) h1,
      by simpa using congrArg (fun z : SpinGaugeMonoid 2 2 => z.2.2) h2⟩

end QuarticCrossInvariantDeriv

theorem quarticCrossInvariantGradBound_holds [Fact QuarticCrossInvariantProperties] [Fact BifundamentalDoubletSecondRepIsQuaternionicUnitary] : QuarticCrossInvariantGradBound := by
  have hT : QuarticCrossInvariantProperties := Fact.out
  have hV : BifundamentalDoubletSecondRepIsQuaternionicUnitary := Fact.out
  obtain ⟨C, hC⟩ := hT.2.2.2.2.2.1
  refine ⟨max C 0, le_max_right _ _, fun e A θ Ψ x hΨ => ?_⟩
  have h1 := QuarticCrossInvariantDeriv.norm_le_of_forall_apply_eq (fderiv ℝ quarticCrossInvariant (Ψ x)) (covariantDeriv e (bifundamentalDoubletSecondRep.twistedConnection e A θ) Ψ x) _
    (fun i => QuarticCrossInvariantDeriv.covariantDeriv_quarticCrossInvariant hT hV e A θ Ψ x hΨ i)
  refine h1.trans (mul_le_mul_of_nonneg_right ((hC _).1.trans ?_) (norm_nonneg _))
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

instance instFactQuarticCrossInvariantGradBound [Fact QuarticCrossInvariantProperties] [Fact BifundamentalDoubletSecondRepIsQuaternionicUnitary] : Fact QuarticCrossInvariantGradBound :=
  ⟨quarticCrossInvariantGradBound_holds⟩

theorem exists_smoothOddTruncation : ExistsSmoothOddTruncation := by
  intro k hk
  set h : ℝ → ℝ := fun y => Real.smoothTransition (y / k) - Real.smoothTransition (-y / k) with hh
  have hs : ContDiff ℝ ∞ h := by
    have h0 : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
    exact (h0.comp (contDiff_id.div_const k)).sub (h0.comp (contDiff_id.neg.div_const k))
  have hodd : ∀ y, h (-y) = -h y := by intro y; simp only [hh, neg_neg]; ring
  have hbd : ∀ y, |h y| ≤ 1 := by
    intro y; simp only [hh]; rw [abs_le]
    constructor <;> linarith [Real.smoothTransition.nonneg (y / k), Real.smoothTransition.le_one (y / k),
      Real.smoothTransition.nonneg (-y / k), Real.smoothTransition.le_one (-y / k)]
  have hval : ∀ y, k ≤ y → h y = 1 := by
    intro y hy; simp only [hh]
    rw [Real.smoothTransition.one_of_one_le ((one_le_div hk).2 hy),
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hk.le)]
    ring
  have hval' : ∀ y, y ≤ -k → h y = -1 := by
    intro y hy; have := hval (-y) (by linarith); rw [hodd] at this; linarith
  have hd0 : ∀ y, k ≤ |y| → deriv h y = 0 := by
    intro y hy
    rcases le_abs'.1 hy with h1 | h1
    · apply IsLocalMin.deriv_eq_zero
      exact Filter.Eventually.of_forall (fun z => by rw [hval' y h1]; linarith [(abs_le.1 (hbd z)).1])
    · apply IsLocalMax.deriv_eq_zero
      exact Filter.Eventually.of_forall (fun z => by rw [hval y h1]; linarith [(abs_le.1 (hbd z)).2])
  have hcont : Continuous (deriv h) := hs.continuous_deriv (by simp)
  have hsupp : HasCompactSupport (deriv h) := by
    refine HasCompactSupport.intro (K := Set.Icc (-k) k) isCompact_Icc fun y hy => hd0 y ?_
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hy
    rcases hy with hy | hy
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  obtain ⟨K, hK⟩ := hcont.bounded_above_of_compact_support hsupp
  refine ⟨h, max K 0, le_max_right _ _, hs, hodd, hbd, fun y => ?_, fun y hy => ⟨?_, hd0 y hy⟩⟩
  · exact ((Real.norm_eq_abs _).symm ▸ hK y).trans (le_max_left _ _)
  · rcases le_abs'.1 hy with h1 | h1
    · rw [hval' y h1]; norm_num
    · rw [hval y h1]; norm_num

instance instFactExistsSmoothOddTruncation : Fact ExistsSmoothOddTruncation := ⟨exists_smoothOddTruncation⟩

theorem truncationCompIsOddFunction_holds [Fact QuarticCrossInvariantProperties] : TruncationCompIsOddFunction := by
  intro X _ _ _ _ _ 𝒜 B Ω Φ h hN hΦ hh hodd hbd
  have hT : QuarticCrossInvariantProperties := Fact.out
  refine ⟨fun a => ?_, fun a b x hx => ?_, fun a x _ => hbd _⟩
  · have hc : ContDiffOn ℝ ∞ (Φ a) (𝒜.chartTargetOver Ω a) := (hΦ.1 a).mono fun y hy => hy.1
    exact hh.comp_contDiffOn (hT.1.comp_contDiffOn hc)
  · have hsec : Φ a x = bifundamentalDoubletSecondRep.quaternionMul (B.liftedTransition a b x).1 (bifundamentalDoubletSecondRep.groupAction (B.liftedTransition a b x).2.2 (Φ b (𝒜.transition a b x))) :=
      hΦ.2 a b x hx.1
    obtain ⟨hn1, hg⟩ := QuarticCrossInvariantDeriv.norm_fst_eq_one_and_snd_snd_mem_unitary (B.liftedTransition_mem_unitary a b x hx.1)
    have hact := hT.2.2.1 _ hg (Φ b (𝒜.transition a b x))
    simp only [hsec]
    rcases hN a b x hx with ⟨hJ, hK⟩ | ⟨hR, hI⟩
    · rw [QuarticCrossInvariantDeriv.conjImagISign_eq_one_of_imJ_imK_eq_zero hn1 hJ hK, hT.2.2.2.1 _ _ hn1 hJ hK, hact, one_mul]
    · rw [QuarticCrossInvariantDeriv.conjImagISign_eq_neg_one_of_re_imI_eq_zero hn1 hR hI, hT.2.2.2.2.1 _ _ hn1 hR hI, hact, hodd, neg_one_mul]

instance instFactTruncationCompIsOddFunction [Fact QuarticCrossInvariantProperties] : Fact TruncationCompIsOddFunction := ⟨truncationCompIsOddFunction_holds⟩

end MonopoleEquations
