import MonopoleEquations.ControlledCharts.FacePunctureAvoidingAnnulus
open scoped ContDiff Topology Real RealInnerProductSpace Manifold
open Set Metric Filter FourManifoldQuotient MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.FaceOverlapCorrection
section
variable [Fact OrthogonalComplexStructureFacts] [Fact ComplexSecondDerivCalculus] [Fact HolomorphicMapCalculus]

def SecondOrderFormBound (c : ConstantChoice) (D : TubeFace) (u : ComplexTwoSpace) (Cst : ℝ) : Prop := ∀ v : RealFourSpace,
  0 ≤ ⟪complexSecondDeriv (logSumSqTwoForms ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u) v, v⟫ ∧ |⟪complexSecondDeriv (c.overlapCorrection ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u) v, v⟫| ≤
    Cst * Real.exp (-(c.depth D u / 2)) * (c.lengthOffset + c.depth D u) ^ 2 * (⟪complexSecondDeriv (logSumSqTwoForms ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u) v, v⟫ +
      ⟪complexSymmProduct (fderiv ℝ (c.depth D ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u)) (fderiv ℝ (c.depth D ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u)) v, v⟫ / (c.lengthOffset + c.depth D u) ^ 2)

def DeepPointRegularity (c : ConstantChoice) (D : TubeFace) (p : ComplexTwoSpace) : Prop := p ∈ c.deepLocus D ∧
  (c.overlapCorrection =ᶠ[𝓝 (tubeChart c.parameters D p)] fun u => c.depthCutoff D u * extendByZero c.parameters D (tubeLogDensityRatio c.parameters D) u) ∧
  IsSmoothNear (c.overlapCorrection ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace (tubeChart c.parameters D p)) ∧ IsSmoothNear (logSumSqTwoForms ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace (tubeChart c.parameters D p)) ∧
  DifferentiableAt ℝ (c.depth D ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace (tubeChart c.parameters D p)) ∧ 0 ≤ c.depth D (tubeChart c.parameters D p)

def ConstantsCompatible (c : ConstantChoice) (D : TubeFace) : Prop := 1 ≤ c.lengthOffset ∧
  (∀ p ∈ tubeDomain c.parameters D, extendByZero c.parameters D (tubeLogDensityRatio c.parameters D) (tubeChart c.parameters D p) = tubeLogDensityRatio c.parameters D p) ∧
  (∀ p ∈ c.deepLocus D, c.depth D (tubeChart c.parameters D p) = tubeLogWeight c.initialDepth D p) ∧ IsOpen (c.deepLocus D)

theorem secondOrderFormBound_mono {c : ConstantChoice} {D : TubeFace} {u : ComplexTwoSpace} {C C' : ℝ} (h : SecondOrderFormBound c D u C) (hC : C ≤ C') :
    SecondOrderFormBound c D u C' := by
  intro v
  obtain ⟨h0, h1⟩ := h v
  refine ⟨h0, h1.trans ?_⟩
  have hm := inner_complexSymmProduct_self_nonneg (fderiv ℝ (c.depth D ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u)) v
  have : 0 ≤ Real.exp (-(c.depth D u / 2)) * (c.lengthOffset + c.depth D u) ^ 2 * (⟪complexSecondDeriv (logSumSqTwoForms ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u) v, v⟫ +
      ⟪complexSymmProduct (fderiv ℝ (c.depth D ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u)) (fderiv ℝ (c.depth D ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u)) v, v⟫ / (c.lengthOffset + c.depth D u) ^ 2) := by
    positivity
  have := mul_le_mul_of_nonneg_right hC this
  linear_combination this

theorem exists_uniform_secondOrderFormBound_of_isCompact (k : Parameters) (D : TubeFace) (s1 : ℝ) (hTC : ∀ w : ℂ, w ≠ 0 → w ≠ 1 → TubeCoordChangeNormalizedAt k D w) (R : ComplexTwoSpace → ℝ)
    (hR : ∀ w : ℂ, w ≠ 0 → w ≠ 1 → IsSmoothNear R (0, w) ∧ R (0, w) = 0 ∧
      ∀ᶠ p in 𝓝 ((0, w) : ComplexTwoSpace), p.1 ≠ 0 → R p = tubeLogDensityRatio k D p) (uh : ComplexTwoSpace → ℝ)
    (hF : ∀ w : ℂ, w ≠ 0 → w ≠ 1 → IsSmoothNear uh (0, w) ∧ complexSecondDeriv (uh ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace (0, w)) ∈ posDefComplexLinearOperators ∧
      ∀ᶠ p in 𝓝 ((0, w) : ComplexTwoSpace), p.1 ≠ 0 → complexSecondDeriv (logSumSqTwoForms ∘ faceChart D ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace p) = complexSecondDeriv (uh ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace p))
    (hgam : ∀ w : ℂ, w ≠ 0 → w ≠ 1 → IsSmoothNear (rampedDepthCorrection s1 D) w) {K : Set ℂ} (hKc : IsCompact K)
    (hK : ∀ w ∈ K, w ≠ 0 ∧ w ≠ 1) :
    ∃ η > 0, ∃ Cst : ℝ, ∀ c : ConstantChoice, c.parameters = k → c.initialDepth = s1 → ConstantsCompatible c D → ∀ p, DeepPointRegularity c D p → p.2 ∈ K →
      ‖p.1‖ < η → SecondOrderFormBound c D (tubeChart c.parameters D p) Cst := by
  obtain ⟨Kb, hKb0, hKb⟩ := exists_bound_deriv_smoothStep
  have loc : ∀ w0 ∈ K, ∃ η > 0, ∃ Cst : ℝ, ∀ c : ConstantChoice, c.parameters = k → c.initialDepth = s1 → ConstantsCompatible c D → ∀ p, DeepPointRegularity c D p →
      ‖p.1‖ < η → ‖p.2 - w0‖ < η → SecondOrderFormBound c D (tubeChart c.parameters D p) Cst := by
    intro w0 hw0
    obtain ⟨Ps, ρ, g, U, δ, η, C, cp, hcd⟩ :=
      exists_faceChartData k D s1 (hK w0 hw0).1 (hK w0 hw0).2 hTC R hR uh hF hgam
    refine ⟨η, hcd.eta_pos, 20 * (1 + Kb) * (1 + C) ^ 2 * Real.exp C * (1 + cp⁻¹), ?_⟩
    intro c hk hs1 ⟨hA, hext, hlamT, hDeep⟩ p ⟨hp, hH, sH, sF, dL, hl0⟩ hp1 hp2 v
    subst hk hs1
    exact abs_inner_complexSecondDeriv_overlapCorrection_le_of_mem_deepLocus hcd hKb0 hKb hA hext hlamT hDeep hp hp1 hp2 hH sH sF dL hl0 v
  choose! η hη Cst hP using loc
  obtain ⟨t, htK, hcov⟩ := hKc.elim_nhds_subcover (fun w0 => ball w0 (η w0))
    (fun w0 hw0 => ball_mem_nhds _ (hη w0 hw0))
  by_cases ht : t.Nonempty
  · refine ⟨t.inf' ht η, (Finset.lt_inf'_iff ht).2 fun w hw => hη w (htK w hw), t.sup' ht Cst, ?_⟩
    intro c hk hs1 hc p hp hpK hp1
    obtain ⟨w0, hw0t, hpw⟩ := Set.mem_iUnion₂.1 (hcov hpK)
    have h1 : ‖p.1‖ < η w0 := lt_of_lt_of_le hp1 (Finset.inf'_le _ hw0t)
    have h2 : ‖p.2 - w0‖ < η w0 := by rw [← dist_eq_norm]; exact hpw
    exact secondOrderFormBound_mono (hP w0 (htK w0 hw0t) c hk hs1 hc p hp h1 h2) (Finset.le_sup' _ hw0t)
  · refine ⟨1, one_pos, 0, ?_⟩
    intro c hk hs1 hc p hp hpK
    have := hcov hpK; simp [Finset.not_nonempty_iff_eq_empty.1 ht] at this
end
end MonopoleEquations.FaceOverlapCorrection
