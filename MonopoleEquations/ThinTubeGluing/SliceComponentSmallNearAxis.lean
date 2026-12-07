import MonopoleEquations.ThinTubeGluing.NormalizedIntegralBounds
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions SliceEquationEstimates

theorem sliceComponentSmallNearAxis [Fact ApproxKernelMassSmallNearAxis] [Fact DeformationOperatorCalculus] [Fact DeformationOperatorDeckEquivariance] [Fact RightHandSideProperties] [Fact NormalizedIntegralProperties] [Fact CoverCoordinateDeckProperties]
    [Fact RotationLiftCubeActsTrivially] : SliceComponentSmallNearAxis := by
  intro R₁ R₂ e y δ R z hM ε K hε
  have hCA := (Fact.out : CoverCoordinateDeckProperties)
  have hPB := (Fact.out : NormalizedIntegralProperties)
  have hOp := (Fact.out : DeformationOperatorCalculus)
  obtain ⟨hwf, -, -, -, -, -, -, -, -, -, hTT, -, -, -, -, hL, -⟩ := hCA
  have hQU := (Fact.out : RightHandSideProperties)
  have hR1 : 2 ≤ R₁ := hM.radius_bounds.1
  obtain ⟨hZP, -⟩ := hQU.2.2.1 R₁ R₂ e hR1 hM.perturbation_admissible
  have hQ1 := hQU.1 R₁ R₂ (fibreCutoffPolynomial e) (by linarith) hZP
  obtain ⟨C₀, -, hC₀⟩ := hQ1.2.2.2.2.2.2.1 2
  have hsm0 := hQ1.1
  have hC00 : 0 ≤ C₀ := (norm_nonneg _).trans (hC₀ (0, 0) 0 (by norm_num))
  obtain ⟨Cq, hCq0, hCq⟩ := exists_norm_equationQuadraticPart_le
  have hη0 : 0 < ε / (|K| + 1) := div_pos hε (by positivity)
  obtain ⟨J, hJ, θ₀, hθ₀, hLL⟩ := (Fact.out : ApproxKernelMassSmallNearAxis) R₁ R₂ e (typeIsotropy y) z hR1 hM.perturbation_admissible
    ((Fact.out : RotationLiftCubeActsTrivially) y hM.type_mem_typical) hM.isEquivariantFiniteDefectSolution hM.hasTrivialEquivariantKernel (R + 6) (ε / (|K| + 1)) hη0
  have hCpos : 0 < (C₀ + 1 + Cq) ^ 2 + 1 := by positivity
  refine ⟨J, hJ, min (min 1 θ₀) (θ₀ / ((C₀ + 1 + Cq) ^ 2 + 1)),
    lt_min (lt_min one_pos hθ₀) (div_pos hθ₀ hCpos), ?_⟩
  intro L ρ N c v ξ M hρ hBg hcl hc hcX hcz hcv hvX hξ hξL hgf hvθ hM0 hv2 hp2
  have hθ1 : min (min 1 θ₀) (θ₀ / ((C₀ + 1 + Cq) ^ 2 + 1)) ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hθθ₀ : min (min 1 θ₀) (θ₀ / ((C₀ + 1 + Cq) ^ 2 + 1)) ≤ θ₀ :=
    (min_le_left _ _).trans (min_le_right _ _)
  have hθC : min (min 1 θ₀) (θ₀ / ((C₀ + 1 + Cq) ^ 2 + 1)) ≤ θ₀ / ((C₀ + 1 + Cq) ^ 2 + 1) := min_le_right _ _
  have hθ0 : 0 < min (min 1 θ₀) (θ₀ / ((C₀ + 1 + Cq) ^ 2 + 1)) :=
    lt_min (lt_min one_pos hθ₀) (div_pos hθ₀ hCpos)
  generalize min (min 1 θ₀) (θ₀ / ((C₀ + 1 + Cq) ^ 2 + 1)) = θ at hθ1 hθθ₀ hθC hθ0 hcl hvθ
  have hρ' : J < ρ := by linarith
  have hopen : IsOpen (tube ρ) := (hTT ρ).1
  have hsme : branchedCoverMetric.orthonormalFrame.IsSmoothOn (tube ρ) := ⟨hopen, hwf.contDiffOn.mono (subset_univ _), fun x _ => hwf.isInvertible x trivial⟩
  have hv : ContDiffOn ℝ ∞ v (tube ρ) := by simpa using hcv.1.sub hc.1
  obtain ⟨-, hop⟩ := hOp
  obtain ⟨-, -, -, hT, hI, -⟩ := hop branchedCoverMetric.orthonormalFrame (tube ρ) N c hsme hBg.contDiffOn_rhs hc.1 hBg.map_groupAction
  obtain ⟨hIs, -⟩ := hI ξ hξ
  have hp : ContDiffOn ℝ ∞ (v - infinitesimalGaugeAction branchedCoverMetric.orthonormalFrame c ξ) (tube ρ) := hv.sub hIs
  have hEq := (Fact.out : DeformationOperatorDeckEquivariance) L ρ branchedCoverMetric.orthonormalFrame N hBg
  have hIX := (hEq.2 (typeIsotropy y) (typeIsotropy_mem_unitary y) c hc.1 hcX).2.2.2.2.2.2.2.1 ξ hξ hξL
  have hpX : IsDeckEquivariantField L ρ (typeIsotropy y) (v - infinitesimalGaugeAction branchedCoverMetric.orthonormalFrame c ξ) := fun x hx => by
    obtain ⟨a1, a2⟩ := hvX x hx
    obtain ⟨b1, b2⟩ := hIX x hx
    refine ⟨?_, ?_⟩
    · simp only [Pi.sub_apply]; rw [a1, b1, map_sub]
    · simp only [Pi.sub_apply]; rw [a2, b2]
  have hjet : JetNormLeOn (box 4 J) 1 θ₀ (c - pullback z) := by
    intro x hx j _
    have hxT : x ∈ tube (J + 1) := by show threeHalvesRadius x < J + 1; linarith [hx.2.2]
    have hev : (c - pullback z) =ᶠ[𝓝 x] fun _ => (0 : FieldSpace) :=
      Filter.eventuallyEq_of_mem ((hTT (J + 1)).1.mem_nhds hxT) (fun w hw => by simp [hcz hw])
    rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_fun_zero]
    simpa using hθ₀.le
  have hcl2 : IsCloseToModel 2 θ₀ J (rhsFromZetaFrame (fibreCutoffPolynomial e)) L branchedCoverMetric.orthonormalFrame N :=
    ⟨hcl.mesh_le.trans hθθ₀, fun x hx j hj => (hcl.norm_iteratedFDeriv_frame_sub_le x hx j (by omega)).trans hθθ₀,
      fun x hx w j hj => (hcl.norm_iteratedFDeriv_rhs_sub_le x hx w j (by omega)).trans hθθ₀⟩
  have hpt : ∀ x ∈ L.fundamentalCell, threeHalvesRadius x < J →
      ‖deformationOperator branchedCoverMetric.orthonormalFrame N c (v - infinitesimalGaugeAction branchedCoverMetric.orthonormalFrame c ξ) x‖ ^ 2 ≤ ((C₀ + 1 + Cq) ^ 2 * θ ^ 2) * ‖v x‖ ^ 2 := by
    intro x hxc hxJ
    have hx : x ∈ tube ρ := show threeHalvesRadius x < ρ by linarith
    obtain ⟨hm1, hm3⟩ := (hL L).2.2.2.2.2.2.2.2.2 x hxc
    have hmesh : L.mesh ≤ 1 := hcl.mesh_le.trans hθ1
    have hxb : x ∈ box 4 J := ⟨by linarith, by linarith, hxJ.le⟩
    rw [sq_norm_deformationOperator_eq_sq_norm_linearizedEquations (Fact.out : DeformationOperatorCalculus) hsme hBg.contDiffOn_rhs hBg.map_groupAction hc hv hξ hx (hgf x hx)]
    have hlin := linearizedEquations_eq_remainder_sub_quadraticPart (Fact.out : DeformationOperatorCalculus) hsme hBg.contDiffOn_rhs hBg.map_groupAction hc hcv hx
    have hso : IsOpen (tube ρ ×ˢ (univ : Set MatterSpace)) := hopen.prod isOpen_univ
    have hD2 : ∀ w, ‖iteratedFDeriv ℝ 2 (fun p : RealFourSpace × MatterSpace => N p.1 p.2) (x, w)‖ ≤ C₀ + 1 := fun w => by
      have h1 : ContDiffAt ℝ 2 (fun p : RealFourSpace × MatterSpace => N p.1 p.2) (x, w) :=
        (hBg.contDiffOn_rhs.contDiffAt (hso.mem_nhds ⟨hx, trivial⟩)).of_le (WithTop.coe_le_coe.2 le_top)
      have h2 : ContDiffAt ℝ 2 (fun p : RealFourSpace × MatterSpace => rhsFromZetaFrame (fibreCutoffPolynomial e) p.1 p.2) (x, w) :=
        hsm0.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)
      have := norm_iteratedFDeriv_two_le_add_of_sub h1 h2 (hcl.norm_iteratedFDeriv_rhs_sub_le x hxb w 2 (by norm_num)) (hC₀ (x, w) 2 le_rfl)
      linarith
    have hrem := norm_sub_sub_fderiv_le_of_prod_iteratedFDeriv_le hopen hBg.contDiffOn_rhs hx hD2 (c x).snd (v x).snd
    have hsn : ‖(v x).snd‖ ≤ ‖v x‖ := WithLp.norm_snd_le _ _
    have hbd : ‖periodicLinearizedEquations branchedCoverMetric.orthonormalFrame N c v x‖ ≤ (C₀ + 1 + Cq) * ‖v x‖ ^ 2 := by
      rw [hlin]
      calc _ ≤ ‖N x ((c x).snd + (v x).snd) - N x (c x).snd - fderiv ℝ (N x) (c x).snd (v x).snd‖ +
            ‖bifundamentalDoubletFirstRep.equationQuadraticPart firstRepCouplings (v x) (v x)‖ := norm_sub_le _ _
        _ ≤ (C₀ + 1) * ‖(v x).snd‖ ^ 2 + Cq * ‖v x‖ ^ 2 := add_le_add hrem (hCq _)
        _ ≤ (C₀ + 1) * ‖v x‖ ^ 2 + Cq * ‖v x‖ ^ 2 := by gcongr
        _ = (C₀ + 1 + Cq) * ‖v x‖ ^ 2 := by ring
    have hvx : ‖v x‖ ≤ θ := hvθ x hxJ.le
    have hvx2 : ‖v x‖ ^ 2 ≤ θ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hvx 2
    calc ‖periodicLinearizedEquations branchedCoverMetric.orthonormalFrame N c v x‖ ^ 2 ≤ ((C₀ + 1 + Cq) * ‖v x‖ ^ 2) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hbd 2
      _ = (C₀ + 1 + Cq) ^ 2 * ‖v x‖ ^ 2 * ‖v x‖ ^ 2 := by ring
      _ ≤ (C₀ + 1 + Cq) ^ 2 * θ ^ 2 * ‖v x‖ ^ 2 := by gcongr
  have hI1 : L.normalizedIntegral 0 J (fun x => ‖deformationOperator branchedCoverMetric.orthonormalFrame N c (v - infinitesimalGaugeAction branchedCoverMetric.orthonormalFrame c ξ) x‖ ^ 2) ≤
      L.normalizedIntegral 0 J (fun x => ((C₀ + 1 + Cq) ^ 2 * θ ^ 2) * ‖v x‖ ^ 2) :=
    normalizedIntegral_mono_of_le_on_fundamentalCell hPB (Fact.out : CoverCoordinateDeckProperties) hρ' ((hT _ hp).1.continuousOn.norm.pow 2) (fun _ _ => by positivity)
      ((hv.continuousOn.norm.pow 2).const_smul ((C₀ + 1 + Cq) ^ 2 * θ ^ 2)) (fun _ _ => by positivity) hpt
  rw [normalizedIntegral_const_mul] at hI1
  have hvnn : 0 ≤ L.normalizedIntegral 0 J (fun x => ‖v x‖ ^ 2) :=
    (hPB L ρ (fun x => ‖v x‖ ^ 2) (hv.continuousOn.norm.pow 2) (fun _ _ => sq_nonneg _) 0 J hρ').1
  have hC2 : (C₀ + 1 + Cq) ^ 2 * θ ^ 2 ≤ θ₀ := by
    have ht2 : θ ^ 2 ≤ θ := by nlinarith
    have hc2 : (C₀ + 1 + Cq) ^ 2 * θ ≤ θ₀ := by
      have := mul_le_mul_of_nonneg_left hθC (sq_nonneg (C₀ + 1 + Cq))
      refine this.trans ?_
      rw [mul_div_assoc']
      rw [div_le_iff₀ hCpos]; nlinarith
    nlinarith [sq_nonneg (C₀ + 1 + Cq)]
  have hint : L.normalizedIntegral 0 J (fun x => ‖deformationOperator branchedCoverMetric.orthonormalFrame N c (v - infinitesimalGaugeAction branchedCoverMetric.orthonormalFrame c ξ) x‖ ^ 2) ≤ θ₀ * (K * M) :=
    hI1.trans (mul_le_mul hC2 hv2 hvnn hθ₀.le)
  have hfin := hLL L ρ N c (v - infinitesimalGaugeAction branchedCoverMetric.orthonormalFrame c ξ) (K * M) hρ' hBg hcl2 hc.1 hcX hjet hp hpX hp2 hint
  have hηK : ε / (|K| + 1) * K ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [le_abs_self K]
  refine ⟨hξ, hξL, fun x hx => hgf x (show threeHalvesRadius x < ρ by have : threeHalvesRadius x < R + 6 := hx; linarith), ?_⟩
  calc L.normalizedIntegral 0 (R + 6) (fun x => ‖v x - infinitesimalGaugeAction branchedCoverMetric.orthonormalFrame c ξ x‖ ^ 2) ≤ ε / (|K| + 1) * (K * M) := hfin
    _ = (ε / (|K| + 1) * K) * M := by ring
    _ ≤ ε * M := mul_le_mul_of_nonneg_right hηK hM0

instance instFactSliceComponentSmallNearAxis
    [Fact ApproxKernelMassSmallNearAxis] [Fact DeformationOperatorCalculus] [Fact DeformationOperatorDeckEquivariance] [Fact RightHandSideProperties] [Fact NormalizedIntegralProperties] [Fact CoverCoordinateDeckProperties] [Fact RotationLiftCubeActsTrivially] :
    Fact SliceComponentSmallNearAxis := ⟨sliceComponentSmallNearAxis⟩

end MonopoleEquations
