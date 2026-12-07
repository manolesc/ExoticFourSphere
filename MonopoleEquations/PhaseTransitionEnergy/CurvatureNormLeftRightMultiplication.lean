import MonopoleEquations.PhaseTransitionEnergy.ConnectionFormSmoothness
open scoped Quaternion RealInnerProductSpace ContDiff Topology Manifold
open Set Metric
noncomputable section
namespace MonopoleEquations
namespace QuaternionTransitionSign

theorem norm_curvatures_eq_of_isLocalIsometry_leftRightMul [Fact LocalIsometryNaturality] [Fact NaturalUnderLocalIsometry] [Fact ConnectionTransitionCovariance] [Fact TwoFormDecomposition] [Fact LeftRightMulIsDoubleCover]
    {e e' : Frame} {V U' : Set RealFourSpace} {ψ : RealFourSpace → RealFourSpace} {P Q : RealFourSpace → ℍ} {f f' : RealFourSpace → ℝ} {ε : ℝ} {y0 : RealFourSpace}
    (hI : e.IsLocalIsometry V e' U' ψ (fun y => leftRightMulCLM (star (P y)) (star (Q y))))
    (hP : ContDiffOn ℝ ∞ P V) (hQ : ContDiffOn ℝ ∞ Q V) (hPn : ∀ y ∈ V, ‖P y‖ = 1)
    (hQn : ∀ y ∈ V, ‖Q y‖ = 1)
    (hsg : (ε = 1 ∧ ∀ y ∈ V, MemSpanOneI (P y)) ∨ (ε = -1 ∧ ∀ y ∈ V, MemSpanJK (P y)))
    (hf' : ContDiffOn ℝ ∞ f' U') (hf : ∀ y ∈ V, f y = f' (ψ y)) (hy0 : y0 ∈ V) (c : ℝ) :
    ‖e.connectionFormJKPart y0‖ = ‖e'.connectionFormJKPart (ψ y0)‖ ∧ ‖e.twistSelfDualCurvature (e.scaledComplexGradient c f) y0‖ = ‖e'.twistSelfDualCurvature (e'.scaledComplexGradient c f') (ψ y0)‖ ∧
      ‖e.twistAntiSelfDualCurvature (e.scaledComplexGradient c f) y0‖ = ‖e'.twistAntiSelfDualCurvature (e'.scaledComplexGradient c f') (ψ y0)‖ := by
  have he := hI.source_smoothOn
  have hV : IsOpen V := he.isOpen
  have hsgn : ∀ y ∈ V, IsSignOfTransition ε (P y) := fun y hy => by
    rcases hsg with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2 y hy⟩
    · exact Or.inr ⟨h1, h2 y hy⟩
  let k : RealFourSpace → SpinGaugeMonoid 0 0 := fun y => (P y, Q y, 1)
  have hT : IsTransition e V e' U' ψ k :=
    { isLocalIsometry := hI
      contDiffOn := hP.prodMk (hQ.prodMk contDiffOn_const)
      mem_unitary := fun y hy => by
        rw [Unitary.mem_iff]
        simp [k, Prod.ext_iff, star_mul_self_eq_one_of_norm_eq_one (hPn y hy), mul_star_self_eq_one_of_norm_eq_one (hPn y hy),
          star_mul_self_eq_one_of_norm_eq_one (hQn y hy), mul_star_self_eq_one_of_norm_eq_one (hQn y hy)] }
  have hspin : ∀ y ∈ V, ∀ i, e.selfDualConnectionForm y i = P y * (∑ j, leftRightMulCLM (star (P y)) (star (Q y))
      (EuclideanSpace.single i 1) j • e'.selfDualConnectionForm (ψ y) j) * star (P y) - e.directionalDeriv i P y * star (P y) :=
    fun y hy i => ((Fact.out : ConnectionTransitionCovariance).connectionForm_eq_of_isTransition hT y hy i).1
  have hs_re : ∀ y i, (∑ j, leftRightMulCLM (star (P y)) (star (Q y)) (EuclideanSpace.single i 1) j •
      e'.selfDualConnectionForm (ψ y) j).re = 0 := by
    intro y i; rw [re_sum_smul]; simp [selfDualConnectionForm_re]
  have hwA : ∀ y ∈ V, ∀ i, MemSpanOneI (e.directionalDeriv i P y * star (P y)) := by
    intro y hy i
    have hPd := he.differentiableAt hP hy
    have hcomp : ∀ a : ℍ, (∀ z ∈ V, ⟪a, P z⟫ = 0) → ⟪a, e.directionalDeriv i P y⟫ = 0 := by
      intro a ha
      rw [← directionalDeriv_inner_const hPd a i,
        Frame.eqOn_directionalDeriv hV (f := fun z => ⟪a, P z⟫) (g := fun _ => (0 : ℝ)) ha i hy]
      simp
    rcases hsg with ⟨-, hA⟩ | ⟨-, hB⟩
    · have h1 := hcomp (imaginaryUnits 1) (fun z hz => by rw [← imJ_eq_inner_imaginaryUnits_one]; exact (hA z hz).1)
      have h2 := hcomp (imaginaryUnits 2) (fun z hz => by rw [← imK_eq_inner_imaginaryUnits_two]; exact (hA z hz).2)
      rw [← imJ_eq_inner_imaginaryUnits_one] at h1; rw [← imK_eq_inner_imaginaryUnits_two] at h2
      exact memSpanOneI_mul_star (Or.inl ⟨hA y hy, h1, h2⟩)
    · have h1 := hcomp 1 (fun z hz => by rw [← re_eq_inner_one]; exact (hB z hz).1)
      have h2 := hcomp (imaginaryUnits 0) (fun z hz => by rw [← imI_eq_inner_imaginaryUnits_zero]; exact (hB z hz).2)
      rw [← re_eq_inner_one] at h1; rw [← imI_eq_inner_imaginaryUnits_zero] at h2
      exact memSpanOneI_mul_star (Or.inr ⟨hB y hy, h1, h2⟩)
  have hw_re : ∀ y ∈ V, ∀ i, (e.directionalDeriv i P y * star (P y)).re = 0 := by
    intro y hy i
    have h := congrArg (fun z : ℍ => z.re) (hspin y hy i)
    simp only [Quaternion.re_sub, selfDualConnectionForm_re, re_mul_mul_star_of_norm_eq_one (hPn y hy), hs_re] at h
    linarith
  have hsig : ∀ y ∈ V, ∀ i, e.connectionFormICoeff y i = ε * (∑ j, leftRightMulCLM (star (P y)) (star (Q y))
      (EuclideanSpace.single i 1) j • e'.selfDualConnectionForm (ψ y) j).imI - (e.directionalDeriv i P y * star (P y)).imI := by
    intro y hy i
    show (e.selfDualConnectionForm y i).imI = _
    rw [hspin y hy i, Quaternion.imI_sub, imI_mul_mul_star_of_isSignOfTransition (hPn y hy) (hsgn y hy)]
  have hkap : ∀ i, e.connectionFormJKPart y0 i = P y0 * (pullbackTensorMap (leftRightMulCLM (star (P y0)) (star (Q y0))) (1 : ℍ →L[ℝ] ℍ)
      (e'.connectionFormJKPart (ψ y0)) i) * star (P y0) := by
    intro i
    have hwe := eq_imI_smul_of_memSpanOneI_of_re_eq_zero (hwA y0 hy0 i) (hw_re y0 hy0 i)
    have e2 : pullbackTensorMap (leftRightMulCLM (star (P y0)) (star (Q y0))) (1 : ℍ →L[ℝ] ℍ) (e'.connectionFormJKPart (ψ y0)) i =
        (∑ j, leftRightMulCLM (star (P y0)) (star (Q y0)) (EuclideanSpace.single i 1) j • e'.selfDualConnectionForm (ψ y0) j) -
        (∑ j, leftRightMulCLM (star (P y0)) (star (Q y0)) (EuclideanSpace.single i 1) j •
          e'.selfDualConnectionForm (ψ y0) j).imI • imaginaryUnits 0 := by
      simp only [cotangentTensorMap_apply, ContinuousLinearMap.one_apply, Frame.connectionFormJKPart, Frame.connectionFormICoeff, smul_sub,
        Finset.sum_sub_distrib, imI_sum_smul, Finset.sum_smul, smul_smul, PiLp.toLp_apply]
    rw [e2]
    show e.selfDualConnectionForm y0 i - e.connectionFormICoeff y0 i • imaginaryUnits 0 = _
    rw [hsig y0 hy0 i, hspin y0 hy0 i, mul_sub, sub_mul, mul_smul_imaginaryUnits_zero_mul_star (hPn y0 hy0) (hsgn y0 hy0), sub_smul,
      ← hwe]
    abel
  have hkapn : ‖e.connectionFormJKPart y0‖ = ‖e'.connectionFormJKPart (ψ y0)‖ := by
    have hO0 : ∀ v, ‖leftRightMulCLM (star (P y0)) (star (Q y0)) v‖ = ‖v‖ := hI.norm_frameChange_apply y0 hy0
    have hten := ((Fact.out : LocalIsometryNaturality).norm_cotangentTensorMap (W := ℍ) (W' := ℍ) (κ := (1 : ℍ →L[ℝ] ℍ)) hO0
      (fun v => by simp)).1 (e'.connectionFormJKPart (ψ y0))
    rw [← hten]
    exact norm_eq_of_forall_norm_apply_eq fun i => by rw [hkap i, norm_mul_mul_star_of_norm_eq_one (hPn y0 hy0)]
  refine ⟨hkapn, ?_⟩
  have hfV : ContDiffOn ℝ ∞ f V := (hf'.comp hI.contDiffOn hI.mapsTo).congr hf
  have hθ : ∀ y ∈ V, e.scaledComplexGradient c f y =
      ε • pullbackTensorMap (leftRightMulCLM (star (P y)) (star (Q y))) (1 : ℝ →L[ℝ] ℝ) (e'.scaledComplexGradient c f' (ψ y)) := by
    intro y hy
    have hcovf := ((Fact.out : NaturalUnderLocalIsometry).covariantDeriv_eq_of_isParallel hI isParallel_pullback_zero contDiffOn_const hf' (u := f)
      (fun z hz => by simp [hf z hz]) y hy).1
    simp only [Frame.scaledComplexGradient]
    rw [hcovf, complexStructure_cotangentTensorMap_leftRightMulCLM (hsgn y hy), map_smul, smul_comm]
  have hu : ∀ y ∈ V, e.connectionFormICoeff y + e.scaledComplexGradient c f y =
      ε • pullbackTensorMap (leftRightMulCLM (star (P y)) (star (Q y))) (1 : ℝ →L[ℝ] ℝ) (e'.connectionFormICoeff (ψ y) + e'.scaledComplexGradient c f' (ψ y)) -
        (WithLp.toLp 2 fun i => (e.directionalDeriv i P y * star (P y)).imI : RealFourSpace) := by
    intro y hy
    rw [map_add, smul_add, ← hθ y hy]
    ext i
    simp only [WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, PiLp.toLp_apply]
    rw [hsig y hy i, imI_sum_smul]
    simp [cotangentTensorMap_apply, Frame.connectionFormICoeff]
    ring
  have hu' : ContDiffOn ℝ ∞ (fun z => e'.connectionFormICoeff z + e'.scaledComplexGradient c f' z) U' :=
    (contDiffOn_connectionFormICoeff hI.target_smoothOn).add (contDiffOn_scaledComplexGradient hI.target_smoothOn hf' c)
  have huV : ContDiffOn ℝ ∞ (fun z => e.connectionFormICoeff z + e.scaledComplexGradient c f z) V :=
    (contDiffOn_connectionFormICoeff he).add (contDiffOn_scaledComplexGradient he hfV c)
  have hβS := contDiffOn_imI_directionalDeriv_mul_star he hP
  have hpar := ((Fact.out : NaturalUnderLocalIsometry).isParallel_cotangentTensorMap hI
    (isParallel_pullback_zero (e := e) (U := V) (ψ := ψ) (O := fun y => leftRightMulCLM (star (P y)) (star (Q y))))).1
  have hcov := ((Fact.out : NaturalUnderLocalIsometry).covariantDeriv_eq_of_isParallel hI hpar (contDiffOn_cotangentTensor hI.target_smoothOn contDiffOn_const) hu'
    (u := fun y => pullbackTensorMap (leftRightMulCLM (star (P y)) (star (Q y))) (1 : ℝ →L[ℝ] ℝ)
      (e'.connectionFormICoeff (ψ y) + e'.scaledComplexGradient c f' (ψ y))) (fun _ _ => rfl) y0 hy0).1
  have hg1 : (fun y => ε • pullbackTensorMap (leftRightMulCLM (star (P y)) (star (Q y))) (1 : ℝ →L[ℝ] ℝ)
      (e'.connectionFormICoeff (ψ y) + e'.scaledComplexGradient c f' (ψ y))) =ᶠ[𝓝 y0] fun y => (e.connectionFormICoeff y + e.scaledComplexGradient c f y) +
        (WithLp.toLp 2 fun i => (e.directionalDeriv i P y * star (P y)).imI : RealFourSpace) := by
    filter_upwards [hV.mem_nhds hy0] with y hy
    rw [hu y hy]; abel
  have hg1d := ((he.differentiableAt huV hy0).add (he.differentiableAt hβS hy0)).congr_of_eventuallyEq hg1
  have hcu : covariantDeriv e (Connection.cotangentTensor 0 e) (fun z => e.connectionFormICoeff z + e.scaledComplexGradient c f z) y0 =
      ε • covariantDeriv e (Connection.cotangentTensor 0 e) (fun y => pullbackTensorMap (leftRightMulCLM (star (P y)) (star (Q y))) (1 : ℝ →L[ℝ] ℝ)
        (e'.connectionFormICoeff (ψ y) + e'.scaledComplexGradient c f' (ψ y))) y0 -
      covariantDeriv e (Connection.cotangentTensor 0 e) (fun y => (WithLp.toLp 2 fun i => (e.directionalDeriv i P y * star (P y)).imI : RealFourSpace)) y0 := by
    have hev : (fun z => e.connectionFormICoeff z + e.scaledComplexGradient c f z) =ᶠ[𝓝 y0] fun y =>
        ε • pullbackTensorMap (leftRightMulCLM (star (P y)) (star (Q y))) (1 : ℝ →L[ℝ] ℝ) (e'.connectionFormICoeff (ψ y) + e'.scaledComplexGradient c f' (ψ y)) -
          (WithLp.toLp 2 fun i => (e.directionalDeriv i P y * star (P y)).imI : RealFourSpace) :=
      Filter.eventuallyEq_of_mem (hV.mem_nhds hy0) hu
    rw [(covariantDeriv_congr hev).eq_of_nhds]
    ext i : 2
    simp only [covariantDeriv_apply, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply]
    rw [covariantDerivAlong_sub hg1d (he.differentiableAt hβS hy0), covariantDerivAlong_const_smul]
    simp
  have hclosed := antisymmetrize_covariantDeriv_imI_form_eq_zero he hy0 hP (hPn y0 hy0) (fun i => ⟨hwA y0 hy0 i, hw_re y0 hy0 i⟩)
  have hskew : ∀ i j, antisymmetrize ℝ (covariantDeriv e' (Connection.cotangentTensor 0 e') (fun z => e'.connectionFormICoeff z + e'.scaledComplexGradient c f' z) (ψ y0)) j i =
      -antisymmetrize ℝ (covariantDeriv e' (Connection.cotangentTensor 0 e') (fun z => e'.connectionFormICoeff z + e'.scaledComplexGradient c f' z) (ψ y0)) i j := by
    intro i j; simp [antisymmetrize_apply]
  have hsd := norm_selfDualPart_antiSelfDualPart_map_leftRightMulCLM (hPn y0 hy0) (hQn y0 hy0) _ hskew
  have hεa : |ε| = 1 := by
    rcases hsgn y0 hy0 with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
  have halt : antisymmetrize ℝ (covariantDeriv e (Connection.cotangentTensor 0 e) (fun z => e.connectionFormICoeff z + e.scaledComplexGradient c f z) y0) =
      ε • pullbackTensorMap (leftRightMulCLM (star (P y0)) (star (Q y0))) (pullbackTensorMap (leftRightMulCLM (star (P y0)) (star (Q y0)))
        (1 : ℝ →L[ℝ] ℝ)) (antisymmetrize ℝ (covariantDeriv e' (Connection.cotangentTensor 0 e') (fun z => e'.connectionFormICoeff z + e'.scaledComplexGradient c f' z) (ψ y0))) := by
    rw [hcu, map_sub, map_smul, hclosed, sub_zero, hcov, antisymmetrize_cotangentTensorMap_cotangentTensorMap]
  constructor
  · show ‖selfDualComponents ℝ (antisymmetrize ℝ (covariantDeriv e (Connection.cotangentTensor 0 e) (fun z => e.connectionFormICoeff z + e.scaledComplexGradient c f z) y0))‖ =
      ‖selfDualComponents ℝ (antisymmetrize ℝ (covariantDeriv e' (Connection.cotangentTensor 0 e') (fun z => e'.connectionFormICoeff z + e'.scaledComplexGradient c f' z) (ψ y0)))‖
    rw [halt, map_smul, norm_smul, Real.norm_eq_abs, hεa, one_mul, hsd.1]
  · show ‖antiSelfDualComponents ℝ (antisymmetrize ℝ (covariantDeriv e (Connection.cotangentTensor 0 e) (fun z => e.connectionFormICoeff z + e.scaledComplexGradient c f z) y0))‖ =
      ‖antiSelfDualComponents ℝ (antisymmetrize ℝ (covariantDeriv e' (Connection.cotangentTensor 0 e') (fun z => e'.connectionFormICoeff z + e'.scaledComplexGradient c f' z) (ψ y0)))‖
    rw [halt, map_smul, norm_smul, Real.norm_eq_abs, hεa, one_mul, hsd.2]

end QuaternionTransitionSign
end MonopoleEquations
