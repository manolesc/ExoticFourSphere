import MonopoleEquations.APrioriEstimates.UnitaryGaugeSolution
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentation
import MonopoleEquations.GaugeRepresentations.QuaternionCoordinates
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Metric Set
noncomputable section
namespace MonopoleEquations
namespace OrbitPenaltySmoothness

def penaltyOfMomentMapNormSq (v : RepresentationSpace) : ℝ := bifundamentalDoubletFirstRep.weightedMomentMapNormSq firstRepCouplings v - ‖v‖ ^ 4 / 3 + (‖v‖ ^ 2 - 3) ^ 2 +
  (‖bifundamentalDoubletFirstRep.momentMap v 1‖ ^ 2 + ‖bifundamentalDoubletFirstRep.momentMap v 2‖ ^ 2)

theorem seedOrbitPolynomial_eq_of_momentNormSqDecomp (hD : DoubletFirstMomentNormSqDecomp) : seedOrbitPolynomial = penaltyOfMomentMapNormSq := by
  funext v
  have h := (hD 1 3 v).1
  have ht : firstRepCouplings = doubletCouplings 1 3 := rfl
  rw [seedOrbitPolynomial, penaltyOfMomentMapNormSq, ht, h]; ring

theorem contDiff_momentMap_apply {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (P : QuaternionicRepresentation r s V) (a : Fin 3) : ContDiff ℝ ∞ (fun v : V => P.momentMap v a) :=
  (P.polarizedMomentMap a).isBoundedBilinearMap.contDiff.comp (contDiff_id.prodMk contDiff_id)

theorem contDiff_firstRep_momentMap_apply (a : Fin 3) : ContDiff ℝ ∞ (fun v : RepresentationSpace => bifundamentalDoubletFirstRep.momentMap v a) := contDiff_momentMap_apply bifundamentalDoubletFirstRep a

theorem contDiff_penaltyOfMomentMapNormSq : ContDiff ℝ ∞ penaltyOfMomentMapNormSq := by
  have hco : ∀ a (α : GaugeAlgebraBasisIndex 2 2), ContDiff ℝ ∞ (fun v : RepresentationSpace => bifundamentalDoubletFirstRep.momentMap v a α) := fun a α =>
    (EuclideanSpace.proj α : InfinitesimalGaugeAlgebra 2 2 →L[ℝ] ℝ).contDiff.comp (contDiff_firstRep_momentMap_apply a)
  have hsq : ContDiff ℝ ∞ (fun v : RepresentationSpace => ‖v‖ ^ 2) := contDiff_norm_sq ℝ
  have hms : ContDiff ℝ ∞ (fun v : RepresentationSpace => bifundamentalDoubletFirstRep.weightedMomentMapNormSq firstRepCouplings v) := by
    unfold QuaternionicRepresentation.weightedMomentMapNormSq
    exact ContDiff.sum fun a _ => ContDiff.sum fun α _ => contDiff_const.mul ((hco a α).pow 2)
  have h43 : ContDiff ℝ ∞ (fun v : RepresentationSpace => ‖v‖ ^ 4 / 3) := by
    have : (fun v : RepresentationSpace => ‖v‖ ^ 4 / 3) = fun v => (‖v‖ ^ 2) ^ 2 / 3 := by funext v; ring
    rw [this]; exact (hsq.pow 2).div_const 3
  unfold penaltyOfMomentMapNormSq
  exact ((hms.sub h43).add ((hsq.sub contDiff_const).pow 2)).add
    (((contDiff_norm_sq ℝ).comp (contDiff_firstRep_momentMap_apply 1)).add ((contDiff_norm_sq ℝ).comp (contDiff_firstRep_momentMap_apply 2)))

theorem one_div_le_volumeDensity_of_frameBoundedOn {e : Frame} {S : Set RealFourSpace} {K : ℝ} (_hK : 0 < K) (he : e.IsSmoothOn S)
    (hb : FrameBoundedOn e S 0 K) {x : RealFourSpace} (hx : x ∈ S) : 1 / (24 * K ^ 4) ≤ e.volumeDensity x := by
  have hex : ‖e x‖ ≤ K := by
    have := (hb x hx).2 0 le_rfl
    simpa [norm_iteratedFDeriv_zero] using this
  have hent : ∀ i j : Fin 4, |e.basisVector i x j| ≤ K := by
    intro i j
    calc |e.basisVector i x j| = ‖e.basisVector i x j‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖e.basisVector i x‖ := PiLp.norm_apply_le _ _
      _ ≤ ‖e x‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ := (e x).le_opNorm _
      _ ≤ K := by simpa using hex
  have hdet : |(e x).det| ≤ 24 * K ^ 4 := by
    rw [FrameVectorFieldBracket.det_eq_sum_perm]
    calc |∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, e.basisVector i x (σ i)|
        ≤ ∑ σ : Equiv.Perm (Fin 4), |((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, e.basisVector i x (σ i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _σ : Equiv.Perm (Fin 4), K ^ 4 := by
          apply Finset.sum_le_sum; intro σ _
          rw [abs_mul, Finset.abs_prod]
          have hs : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
          rw [hs, one_mul]
          calc ∏ i, |e.basisVector i x (σ i)| ≤ ∏ _i : Fin 4, K :=
                Finset.prod_le_prod (fun i _ => abs_nonneg _) (fun i _ => hent i (σ i))
            _ = K ^ 4 := by simp
      _ = 24 * K ^ 4 := by simp [Finset.sum_const, Fintype.card_perm]; norm_num
  have hne : (e x).det ≠ 0 := he.det_ne_zero hx
  have hpos : 0 < |(e x).det| := abs_pos.mpr hne
  rw [Frame.volumeDensity, ← one_div]
  exact one_div_le_one_div_of_le hpos hdet

theorem contDiff_seedOrbitPolynomial (hD : DoubletFirstMomentNormSqDecomp) : ContDiff ℝ ∞ seedOrbitPolynomial := by
  rw [seedOrbitPolynomial_eq_of_momentNormSqDecomp hD]; exact contDiff_penaltyOfMomentMapNormSq

theorem fderiv_seedOrbitPolynomial_infinitesimalAction (hP : SeedOrbitPolynomialBound) (hD : DoubletFirstMomentNormSqDecomp) (hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary) (ξ : RankTwoGaugeAlgebra) (v : RepresentationSpace) :
    fderiv ℝ seedOrbitPolynomial v (bifundamentalDoubletFirstRep.infinitesimalAction ξ v) = 0 := by
  obtain ⟨-, -, -, hinv, -⟩ := hP
  have hγ : HasDerivAt (fun u : ℝ => NormedSpace.exp (u • InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ))
      (NormedSpace.exp ((0 : ℝ) • InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) * InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) 0 :=
    hasDerivAt_exp_smul_const (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) 0
  have hA : HasDerivAt (fun u : ℝ => bifundamentalDoubletFirstRep.groupAction (NormedSpace.exp (u • InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ)))
      (fderiv ℝ bifundamentalDoubletFirstRep.groupAction 1 (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ)) 0 :=
    ((QuaternionicActionDerivative.hasFDerivAt_groupAction hV _).comp_hasDerivAt (0 : ℝ) hγ).congr_deriv (by simp)
  have hAv : HasDerivAt (fun u : ℝ => bifundamentalDoubletFirstRep.groupAction (NormedSpace.exp (u • InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ)) v)
      (bifundamentalDoubletFirstRep.infinitesimalAction ξ v) 0 := by
    have := hA.clm_apply (hasDerivAt_const (0 : ℝ) v)
    simpa [QuaternionicRepresentation.infinitesimalAction] using this
  have h0 : bifundamentalDoubletFirstRep.groupAction (NormedSpace.exp ((0 : ℝ) • InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ)) v = v := by
    simp [hV.groupAction_one]
  have hpd : HasFDerivAt seedOrbitPolynomial (fderiv ℝ seedOrbitPolynomial v)
      (bifundamentalDoubletFirstRep.groupAction (NormedSpace.exp ((0 : ℝ) • InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ)) v) := by
    rw [h0]; exact ((contDiff_seedOrbitPolynomial hD).differentiable (by simp) _).hasFDerivAt
  have hc := hpd.comp_hasDerivAt (0 : ℝ) hAv
  have hc' : HasDerivAt (fun _ : ℝ => seedOrbitPolynomial v) (fderiv ℝ seedOrbitPolynomial v (bifundamentalDoubletFirstRep.infinitesimalAction ξ v)) 0 :=
    hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u =>
      (hinv _ (by rw [← map_smul]; exact exp_toGaugeAlgebra_mem_unitary _) v).symm)
  exact hc'.unique (hasDerivAt_const _ _)

theorem norm_fderiv_seedOrbitPolynomial_comp_le (hP : SeedOrbitPolynomialBound) (hD : DoubletFirstMomentNormSqDecomp) (hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary) {e : Frame} {U : Set RealFourSpace}
    {A : GaugePotential 2 2} {Φ : RealFourSpace → RepresentationSpace} (he : e.IsSmoothOn U) (hΦ : ContDiffOn ℝ ∞ Φ U) {y : RealFourSpace} (hy : y ∈ U)
    {K M T : ℝ} (hco : ‖e.coframe y‖ ≤ K) (hM : ‖fderiv ℝ seedOrbitPolynomial (Φ y)‖ ≤ M) (hM0 : 0 ≤ M)
    (hT : ∀ i, ‖covariantDerivAlong e (bifundamentalDoubletFirstRep.gaugeConnection A) i Φ y‖ ≤ T) :
    ‖fderiv ℝ (fun x => seedOrbitPolynomial (Φ x)) y‖ ≤ 4 * K * M * T := by
  have hΦd : DifferentiableAt ℝ Φ y := (hΦ.contDiffAt (he.isOpen.mem_nhds hy)).differentiableAt (by simp)
  have hpd : DifferentiableAt ℝ seedOrbitPolynomial (Φ y) := (contDiff_seedOrbitPolynomial hD).differentiable (by simp) _
  have hfd : fderiv ℝ (fun x => seedOrbitPolynomial (Φ x)) y = (fderiv ℝ seedOrbitPolynomial (Φ y)).comp (fderiv ℝ Φ y) :=
    (hpd.hasFDerivAt.comp y hΦd.hasFDerivAt).fderiv
  have key : ∀ w, fderiv ℝ (fun x => seedOrbitPolynomial (Φ x)) y w =
      ∑ i, e.coframe y w i • fderiv ℝ seedOrbitPolynomial (Φ y) (covariantDerivAlong e (bifundamentalDoubletFirstRep.gaugeConnection A) i Φ y) := by
    intro w
    rw [hfd, ContinuousLinearMap.comp_apply, Frame.IsSmoothOn.fderiv_eq_sum_directionalDeriv he hy Φ w, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
    congr 1
    have : e.directionalDeriv i Φ y = covariantDerivAlong e (bifundamentalDoubletFirstRep.gaugeConnection A) i Φ y - bifundamentalDoubletFirstRep.infinitesimalAction (A y i) (Φ y) := by
      simp [covariantDerivAlong, QuaternionicRepresentation.gaugeConnection]
    rw [this, map_sub, fderiv_seedOrbitPolynomial_infinitesimalAction hP hD hV, sub_zero]
  have hK0 : 0 ≤ K := (norm_nonneg _).trans hco
  have hT0 : 0 ≤ T := (norm_nonneg _).trans (hT 0)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  rw [key]
  calc ‖∑ i, e.coframe y w i • fderiv ℝ seedOrbitPolynomial (Φ y) (covariantDerivAlong e (bifundamentalDoubletFirstRep.gaugeConnection A) i Φ y)‖
      ≤ ∑ i : Fin 4, ‖e.coframe y w i • fderiv ℝ seedOrbitPolynomial (Φ y) (covariantDerivAlong e (bifundamentalDoubletFirstRep.gaugeConnection A) i Φ y)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _i : Fin 4, (K * ‖w‖) * (M * T) := by
      apply Finset.sum_le_sum; intro i _
      rw [norm_smul]
      apply mul_le_mul _ _ (norm_nonneg _) (by positivity)
      · calc ‖e.coframe y w i‖ ≤ ‖e.coframe y w‖ := PiLp.norm_apply_le _ _
          _ ≤ ‖e.coframe y‖ * ‖w‖ := (e.coframe y).le_opNorm w
          _ ≤ K * ‖w‖ := mul_le_mul_of_nonneg_right hco (norm_nonneg _)
      · calc _ ≤ ‖fderiv ℝ seedOrbitPolynomial (Φ y)‖ * ‖covariantDerivAlong e (bifundamentalDoubletFirstRep.gaugeConnection A) i Φ y‖ :=
            ContinuousLinearMap.le_opNorm _ _
          _ ≤ M * T := mul_le_mul hM (hT i) (norm_nonneg _) hM0
    _ = 4 * K * M * T * ‖w‖ := by simp; ring

theorem continuousOn_defectDensity_mul_volumeDensity (hW : SelfDualCurrentIdentities) (hSB : SeedAndUnitaryGaugeReduction) (hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary) (hP : Continuous seedOrbitPolynomial) {D : LocalConfiguration 2 2 RepresentationSpace}
    (hok : D.IsSmooth) {f : RealFourSpace → ℝ} (hf : ContDiffOn ℝ ∞ f D.domain) :
    ContinuousOn (fun y => defectDensity D.frame f D.potential D.spinor y * D.frame.volumeDensity y) D.domain := by
  have he := hok.frame_isSmoothOn
  have hθ : ContDiffOn ℝ ∞ (quarterComplexGradient D.frame f) D.domain := (hSB D.frame D.domain f he hf).1
  have hΓ := ((hW.twistedConnection_isMetricOn_and_curvature (P := bifundamentalDoubletFirstRep) hV he hok.potential_contDiffOn hθ).1).contDiffOn
  have hcov : ContinuousOn (twistedCovariantDeriv D.frame f D.potential D.spinor) D.domain :=
    (contDiffOn_covariantDeriv he hΓ hok.spinor_contDiffOn).continuousOn
  have hfs : ContinuousOn (fieldStrength D.frame D.potential) D.domain := by
    have hcA : ∀ q, ContDiffOn ℝ ∞ (fun y => D.potential y q) D.domain := fun q =>
      (piLpProj (InfinitesimalGaugeAlgebra 2 2) q).contDiff.comp_contDiffOn hok.potential_contDiffOn
    have h : ContDiffOn ℝ ∞ (fieldStrength D.frame D.potential) D.domain := by
      unfold fieldStrength
      exact contDiffOn_toLp fun i => contDiffOn_toLp fun j =>
      (((he.contDiffOn_directionalDeriv (hcA j) i).sub (he.contDiffOn_directionalDeriv (hcA i) j)).add
        ((InfinitesimalGaugeAlgebra.bracket.contDiff.comp_contDiffOn (hcA i)).clm_apply (hcA j))).sub
        (ContDiffOn.sum fun k _ => (he.contDiffOn_structureCoeff i j k).smul (hcA k))
    exact h.continuousOn
  have hfM : ContinuousOn (fun y => antiSelfDualFieldStrength D.frame D.potential y) D.domain :=
    (antiSelfDualComponents (InfinitesimalGaugeAlgebra 2 2)).continuous.comp_continuousOn hfs
  have hpol : ContinuousOn (fun y => seedOrbitPolynomial (D.spinor y)) D.domain := hP.comp_continuousOn hok.spinor_contDiffOn.continuousOn
  unfold defectDensity
  exact (((hcov.norm.pow 2).add hpol).add (hfM.norm.pow 2)).mul he.contDiffOn_volumeDensity.continuousOn

theorem mul_volumeReal_ball_le_setIntegral_of_le {g : RealFourSpace → ℝ} {s b : ℝ} (hint : IntegrableOn g (ball 0 s)) (hg : ∀ x ∈ ball (0 : RealFourSpace) s, b ≤ g x) :
    b * volume.real (ball (0 : RealFourSpace) s) ≤ ∫ x in ball (0 : RealFourSpace) s, g x := by
  have hc : IntegrableOn (fun _ => b) (ball (0 : RealFourSpace) s) := integrableOn_const measure_ball_lt_top.ne
  calc b * volume.real (ball (0 : RealFourSpace) s) = ∫ _ in ball (0 : RealFourSpace) s, b := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ _ := setIntegral_mono_on hc hint measurableSet_ball hg

end OrbitPenaltySmoothness
end MonopoleEquations
