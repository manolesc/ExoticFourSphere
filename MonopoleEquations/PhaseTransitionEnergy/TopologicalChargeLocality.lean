import MonopoleEquations.PhaseTransitionEnergy.DiagonalQuaternionCurvature
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace DiagonalQuaternionCurvature

theorem quaternionFieldStrength_add_smul_eq {e : Frame} {x : RealFourSpace} {p a : Fin 4 → RealFourSpace → ℍ} {ζ : RealFourSpace → ℝ}
    (hp : ∀ k, DifferentiableAt ℝ (p k) x) (ha : ∀ k, DifferentiableAt ℝ (a k) x)
    (hζ : DifferentiableAt ℝ ζ x) (i j : Fin 4) :
    quaternionFieldStrength e (fun k y => p k y + ζ y • a k y) x i j = (1 - ζ x) • quaternionFieldStrength e p x i j +
      ζ x • quaternionFieldStrength e (fun k y => p k y + a k y) x i j + (e.directionalDeriv i ζ x • a j x - e.directionalDeriv j ζ x • a i x) +
      (ζ x ^ 2 - ζ x) • (a i x * a j x - a j x * a i x) := by
  simp only [quaternionFieldStrength]
  rw [Frame.directionalDeriv_add (g := fun y => ζ y • a j y) (hp j) (hζ.smul (ha j)),
    Frame.directionalDeriv_add (g := fun y => ζ y • a i y) (hp i) (hζ.smul (ha i)),
    Frame.directionalDeriv_smul hζ (ha j), Frame.directionalDeriv_smul hζ (ha i), Frame.directionalDeriv_add (hp j) (ha j), Frame.directionalDeriv_add (hp i) (ha i)]
  have h1 : ∑ k, e.structureCoeff i j k x • (p k x + ζ x • a k x) =
      ∑ k, e.structureCoeff i j k x • p k x + ζ x • ∑ k, e.structureCoeff i j k x • a k x := by
    simp [smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_comm (e.structureCoeff i j _ x) (ζ x)]
  have h2 : ∑ k, e.structureCoeff i j k x • (p k x + a k x) = ∑ k, e.structureCoeff i j k x • p k x + ∑ k, e.structureCoeff i j k x • a k x := by
    simp [smul_add, Finset.sum_add_distrib]
  rw [h1, h2]
  generalize ∑ k, e.structureCoeff i j k x • p k x = S1
  generalize ∑ k, e.structureCoeff i j k x • a k x = S2
  generalize e.directionalDeriv i (p j) x = d1
  generalize e.directionalDeriv j (p i) x = d2
  generalize e.directionalDeriv i (a j) x = d3
  generalize e.directionalDeriv j (a i) x = d4
  generalize e.directionalDeriv i ζ x = z1
  generalize e.directionalDeriv j ζ x = z2
  generalize ζ x = z
  generalize p i x = pi
  generalize p j x = pj
  generalize a i x = ai
  generalize a j x = aj
  ext <;> simp <;> ring

theorem star_imaginaryUnits_zero : star (imaginaryUnits 0) = -imaginaryUnits 0 := by ext <;> simp [imaginaryUnits]

theorem differentiableAt_coordinate_apply {s : RealFourSpace → RealFourSpace} {x : RealFourSpace} (hs : DifferentiableAt ℝ s x) (j : Fin 4) :
    DifferentiableAt ℝ (fun y => s y j) x := (piLpProj ℝ j).differentiableAt.comp x hs

theorem quaternionFieldStrength_smul_imaginaryUnits_zero {e : Frame} {x : RealFourSpace} {s : RealFourSpace → RealFourSpace} (hs : DifferentiableAt ℝ s x) (i j : Fin 4) :
    quaternionFieldStrength e (fun k y => s y k • imaginaryUnits 0) x i j = antisymmetrize ℝ (covariantDeriv e (Connection.cotangentTensor 0 e) s x) i j • imaginaryUnits 0 := by
  have hsj : ∀ k, DifferentiableAt ℝ (fun y => s y k) x := differentiableAt_coordinate_apply hs
  simp only [quaternionFieldStrength]
  rw [Frame.directionalDeriv_smul (f := fun _ => imaginaryUnits 0) (hsj j) (differentiableAt_const _),
    Frame.directionalDeriv_smul (f := fun _ => imaginaryUnits 0) (hsj i) (differentiableAt_const _)]
  have hsum : ∑ k, e.structureCoeff i j k x • (s x k • imaginaryUnits 0) =
      (∑ k, e.connectionCoeff i j k x • s x k - ∑ k, e.connectionCoeff j i k x • s x k) • imaginaryUnits 0 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Frame.connectionCoeff_sub_swap]
    simp [smul_smul, sub_mul, sub_smul, smul_eq_mul]
  rw [hsum]
  simp only [Frame.directionalDeriv_const, smul_zero, add_zero, antisymmetrize_apply, covariantDeriv_apply, covariantDerivAlong, PiLp.add_apply,
    Connection.cotangentTensor_apply, Pi.zero_apply, ContinuousLinearMap.zero_apply, zero_sub, Frame.directionalDeriv_piLp_apply hs]
  generalize ∑ k, e.connectionCoeff i j k x • s x k = S1
  generalize ∑ k, e.connectionCoeff j i k x • s x k = S2
  generalize e.directionalDeriv i (fun y => s y j) x = d1
  generalize e.directionalDeriv j (fun y => s y i) x = d2
  ext <;> simp [imaginaryUnits] <;> ring

theorem norm_interpolated_fieldStrength_le {R Mq ai aj : ℍ} {z di dj cR cM cd B : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (hR : ‖R‖ ≤ cR)
    (hM : ‖Mq‖ ≤ cM) (hdi : |di| ≤ cd) (hdj : |dj| ≤ cd) (hai : ‖ai‖ ≤ B) (haj : ‖aj‖ ≤ B) :
    ‖(1 - z) • R + z • Mq + (di • aj - dj • ai) + (z ^ 2 - z) • (ai * aj - aj * ai)‖ ≤
      cR + cM + 2 * cd * B + 2 * B ^ 2 := by
  have hB : 0 ≤ B := (norm_nonneg _).trans hai
  have hcd : 0 ≤ cd := (abs_nonneg _).trans hdi
  have e1 : ‖(1 - z) • R‖ ≤ cR := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    nlinarith [norm_nonneg R]
  have e2 : ‖z • Mq‖ ≤ cM := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hz0]
    nlinarith [norm_nonneg Mq]
  have e3 : ‖di • aj - dj • ai‖ ≤ 2 * cd * B := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have := mul_le_mul hdi haj (norm_nonneg _) hcd
    have := mul_le_mul hdj hai (norm_nonneg _) hcd
    linarith
  have e4 : ‖(z ^ 2 - z) • (ai * aj - aj * ai)‖ ≤ 2 * B ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs]
    have h1 : |z ^ 2 - z| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith
    have h2 : ‖ai * aj - aj * ai‖ ≤ 2 * B ^ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      have := mul_le_mul hai haj (norm_nonneg _) hB
      have := mul_le_mul haj hai (norm_nonneg _) hB
      nlinarith
    calc |z ^ 2 - z| * ‖ai * aj - aj * ai‖ ≤ 1 * (2 * B ^ 2) :=
          mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      _ = 2 * B ^ 2 := one_mul _
  calc _ ≤ ‖(1 - z) • R + z • Mq + (di • aj - dj • ai)‖ + ‖(z ^ 2 - z) • (ai * aj - aj * ai)‖ :=
        norm_add_le _ _
    _ ≤ ‖(1 - z) • R + z • Mq‖ + ‖di • aj - dj • ai‖ + ‖(z ^ 2 - z) • (ai * aj - aj * ai)‖ := by
        gcongr; exact norm_add_le _ _
    _ ≤ ‖(1 - z) • R‖ + ‖z • Mq‖ + ‖di • aj - dj • ai‖ + ‖(z ^ 2 - z) • (ai * aj - aj * ai)‖ := by
        gcongr; exact norm_add_le _ _
    _ ≤ _ := by linarith

theorem contDiffOn_connectionForm_components {e : Frame} {U : Set RealFourSpace} {f : RealFourSpace → ℝ} (he : e.IsSmoothOn U) (hf : ContDiffOn ℝ ∞ f U) :
    (∀ k, ContDiffOn ℝ ∞ (fun y => e.selfDualConnectionForm y k) U) ∧ ContDiffOn ℝ ∞ e.connectionFormICoeff U ∧
    (∀ k, ContDiffOn ℝ ∞ (fun y => e.connectionFormJKPart y k) U) ∧ ContDiffOn ℝ ∞ (e.scaledComplexGradient (1 / 4) f) U := by
  have hp : ∀ k, ContDiffOn ℝ ∞ (fun y => e.selfDualConnectionForm y k) U := fun k => contDiffOn_pi.1 he.contDiffOn_selfDualConnectionForm k
  have hI : ∀ k, ContDiffOn ℝ ∞ (fun y => (e.selfDualConnectionForm y k).imI) U := fun k =>
    (contDiffOn_const.inner ℝ (hp k)).congr fun y _ => QuaternionicConnectionTensor.imCoords_eq_inner (e.selfDualConnectionForm y k) 0
  have hsig : ContDiffOn ℝ ∞ e.connectionFormICoeff U := contDiffOn_toLp hI
  refine ⟨hp, hsig, fun k => ?_, ?_⟩
  · exact ((hp k).sub ((hI k).smul contDiffOn_const)).congr fun y _ => rfl
  · have hc : ContDiffOn ℝ ∞ (covariantDeriv e (0 : Connection ℝ) f) U := contDiffOn_covariantDeriv he contDiffOn_const hf
    exact (((leftRightMulCLM (imaginaryUnits 0) 1).contDiff.comp_contDiffOn hc).const_smul (-(1 / 4 : ℝ))).congr fun y _ => rfl

theorem norm_unitSelfDualI : ‖unitSelfDualI‖ = 1 := by
  have h : ‖unitSelfDualI‖ ^ 2 = 1 := by simp [unitSelfDualI, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have := norm_nonneg unitSelfDualI
  nlinarith

end DiagonalQuaternionCurvature
open DiagonalQuaternionCurvature

theorem interpolatedPotentialLocalDensity_holds [Fact GaugeConnectionIdentities] [Fact TwoFormDecomposition] : InterpolatedPotentialLocalDensity := by
  have hG : GaugeConnectionIdentities := Fact.out
  have hFA : TwoFormDecomposition := Fact.out
  intro C
  set K1 : ℝ := ∑ k : Fin 4, ∑ l : Fin 4, ‖quaternionBasis l * star (quaternionBasis k)‖ with hK1
  set K0 : ℝ := ‖leftRightMulCLM (imaginaryUnits 0) 1‖ with hK0
  set K2 : ℝ := ‖imaginaryUnits 0‖ with hK2
  set Bd : ℝ := C / 4 * K0 * K2 + 1 with hBd
  set K : ℝ := C / 4 * K1 + 3 * K2 + 2 * C * Bd + 2 * Bd ^ 2 with hK
  refine ⟨12 * K ^ 2 + 1, by positivity, ?_⟩
  intro e U f ζ ε he hf hζ hε0 hε1 x hx hR hfC hζC hζ0 hζ1 hor
  intro F
  obtain ⟨hp, hsig, hkap, hθ⟩ := contDiffOn_connectionForm_components he hf
  have dp : ∀ k, DifferentiableAt ℝ (fun y => e.selfDualConnectionForm y k) x := fun k => he.differentiableAt (hp k) hx
  have dkap : ∀ k, DifferentiableAt ℝ (fun y => e.connectionFormJKPart y k) x := fun k => he.differentiableAt (hkap k) hx
  have dθ : DifferentiableAt ℝ (e.scaledComplexGradient (1 / 4) f) x := he.differentiableAt hθ hx
  have dζ : DifferentiableAt ℝ ζ x := he.differentiableAt hζ hx
  have ds : DifferentiableAt ℝ (fun y => e.connectionFormICoeff y + e.scaledComplexGradient (1 / 4) f y) x := (he.differentiableAt hsig hx).add dθ
  have da : ∀ k, DifferentiableAt ℝ (fun y => e.scaledComplexGradient (1 / 4) f y k • imaginaryUnits 0 - e.connectionFormJKPart y k) x := fun k =>
    ((differentiableAt_coordinate_apply dθ k).smul (differentiableAt_const _)).sub (dkap k)
  have dw : ∀ k, DifferentiableAt ℝ
      (fun y => e.selfDualConnectionForm y k + ζ y • (e.scaledComplexGradient (1 / 4) f y k • imaginaryUnits 0 - e.connectionFormJKPart y k)) x := fun k =>
    (dp k).add (dζ.smul (da k))
  have hstar : ∀ k, star (e.selfDualConnectionForm x k + ζ x • (e.scaledComplexGradient (1 / 4) f x k • imaginaryUnits 0 - e.connectionFormJKPart x k)) =
      -(e.selfDualConnectionForm x k + ζ x • (e.scaledComplexGradient (1 / 4) f x k • imaginaryUnits 0 - e.connectionFormJKPart x k)) := by
    intro k
    have h1 := Frame.star_selfDualConnectionForm e x k
    have hk : e.connectionFormJKPart x k = e.selfDualConnectionForm x k - e.connectionFormICoeff x k • imaginaryUnits 0 := rfl
    rw [hk]
    simp only [star_add, Quaternion.star_smul, star_sub, h1, star_imaginaryUnits_zero]
    module
  have hAeq : (fun y => e.selfDualConnectionPotential y + ζ y • e.reducedPotentialDifference (e.scaledComplexGradient (1 / 4) f) y) =
      fun y => WithLp.toLp 2 fun k => diagonalQuaternionEmbedding (e.selfDualConnectionForm y k + ζ y • (e.scaledComplexGradient (1 / 4) f y k • imaginaryUnits 0 - e.connectionFormJKPart y k)) := by
    funext y
    refine PiLp.ext fun k => ?_
    simp [Frame.selfDualConnectionPotential, Frame.reducedPotentialDifference, ofGaugeAlgebra_diagonal_eq_diagonalQuaternionEmbedding, map_add, map_smul]
  have hFQ : ∀ i j, F i j = diagonalQuaternionEmbedding (quaternionFieldStrength e (fun k y => e.selfDualConnectionForm y k + ζ y • (e.scaledComplexGradient (1 / 4) f y k • imaginaryUnits 0 -
      e.connectionFormJKPart y k)) x i j) := by
    intro i j
    show fieldStrength e (fun y => e.selfDualConnectionPotential y + ζ y • e.reducedPotentialDifference (e.scaledComplexGradient (1 / 4) f) y) x i j = _
    rw [hAeq]; exact fieldStrength_diagonalQuaternionEmbedding dw hstar i j
  obtain ⟨hinr, hinl⟩ := topologicalChargeDensity_diagonalQuaternionEmbedding hFQ
  have hline : (fun k y => e.selfDualConnectionForm y k + (e.scaledComplexGradient (1 / 4) f y k • imaginaryUnits 0 - e.connectionFormJKPart y k)) =
      fun k y => (e.connectionFormICoeff y + e.scaledComplexGradient (1 / 4) f y) k • imaginaryUnits 0 := by
    funext k y
    show _ = (e.connectionFormICoeff y k + e.scaledComplexGradient (1 / 4) f y k) • imaginaryUnits 0
    have hk : e.connectionFormJKPart y k = e.selfDualConnectionForm y k - e.connectionFormICoeff y k • imaginaryUnits 0 := rfl
    rw [hk, add_smul]; abel
  set M := antisymmetrize ℝ (covariantDeriv e (Connection.cotangentTensor 0 e) (fun y => e.connectionFormICoeff y + e.scaledComplexGradient (1 / 4) f y) x) with hM
  have hQ : ∀ i j, quaternionFieldStrength e (fun k y => e.selfDualConnectionForm y k + ζ y • (e.scaledComplexGradient (1 / 4) f y k • imaginaryUnits 0 - e.connectionFormJKPart y k)) x i j =
      (1 - ζ x) • e.selfDualCurvatureQuaternion x i j + ζ x • (M i j • imaginaryUnits 0) +
      (e.directionalDeriv i ζ x • (e.scaledComplexGradient (1 / 4) f x j • imaginaryUnits 0 - e.connectionFormJKPart x j) -
        e.directionalDeriv j ζ x • (e.scaledComplexGradient (1 / 4) f x i • imaginaryUnits 0 - e.connectionFormJKPart x i)) +
      (ζ x ^ 2 - ζ x) • ((e.scaledComplexGradient (1 / 4) f x i • imaginaryUnits 0 - e.connectionFormJKPart x i) * (e.scaledComplexGradient (1 / 4) f x j • imaginaryUnits 0 - e.connectionFormJKPart x j) -
        (e.scaledComplexGradient (1 / 4) f x j • imaginaryUnits 0 - e.connectionFormJKPart x j) * (e.scaledComplexGradient (1 / 4) f x i • imaginaryUnits 0 - e.connectionFormJKPart x i)) := by
    intro i j
    have h := quaternionFieldStrength_add_smul_eq (e := e) (x := x) (p := fun k y => e.selfDualConnectionForm y k)
      (a := fun k y => e.scaledComplexGradient (1 / 4) f y k • imaginaryUnits 0 - e.connectionFormJKPart y k) dp da dζ i j
    simp only [] at h
    rw [h, hline, quaternionFieldStrength_smul_imaginaryUnits_zero ds, quaternionFieldStrength_selfDualConnectionForm hG he hx]
  have hC : 0 ≤ C := (norm_nonneg _).trans hfC
  have hK0n : 0 ≤ K0 := norm_nonneg _
  have hK1n : 0 ≤ K1 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hK2n : 0 ≤ K2 := norm_nonneg _
  have hBd1 : 1 ≤ Bd := by
    have : 0 ≤ C / 4 * K0 * K2 := by positivity
    rw [hBd]; linarith
  have hRb : ∀ i j, ‖e.selfDualCurvatureQuaternion x i j‖ ≤ C / 4 * K1 := by
    intro i j
    rw [hK1, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hR i j k l) (by norm_num))
      (norm_nonneg _)
  have hKR : C / 4 * K1 ≤ K := by
    rw [hK]; have : 0 ≤ 3 * K2 + 2 * C * Bd + 2 * Bd ^ 2 := by positivity
    linarith
  have hQbd : ∀ i j, ‖quaternionFieldStrength e (fun k y => e.selfDualConnectionForm y k + ζ y • (e.scaledComplexGradient (1 / 4) f y k • imaginaryUnits 0 -
      e.connectionFormJKPart y k)) x i j‖ ≤ K := by
    rcases hor with hkv | hz
    · have hdz : ∀ i, |e.directionalDeriv i ζ x| ≤ C := fun i => by
        have := (PiLp.norm_apply_le (covariantDeriv e (0 : Connection ℝ) ζ x) i).trans hζC
        simpa [covariantDeriv_apply, covariantDerivAlong, Real.norm_eq_abs] using this
      have hθb : ‖e.scaledComplexGradient (1 / 4) f x‖ ≤ C / 4 * K0 := by
        have h1 := (leftRightMulCLM (imaginaryUnits 0) 1).le_opNorm (covariantDeriv e (0 : Connection ℝ) f x)
        have h2 : ‖e.scaledComplexGradient (1 / 4) f x‖ = 1 / 4 * ‖leftRightMulCLM (imaginaryUnits 0) 1 (covariantDeriv e (0 : Connection ℝ) f x)‖ := by
          simp [Frame.scaledComplexGradient, complexStructure, norm_smul]
        rw [h2]
        nlinarith [norm_nonneg (covariantDeriv e (0 : Connection ℝ) f x)]
      have hab : ∀ k, ‖e.scaledComplexGradient (1 / 4) f x k • imaginaryUnits 0 - e.connectionFormJKPart x k‖ ≤ Bd := by
        intro k
        have h1 : |e.scaledComplexGradient (1 / 4) f x k| ≤ C / 4 * K0 := by
          have := PiLp.norm_apply_le (e.scaledComplexGradient (1 / 4) f x) k
          rw [Real.norm_eq_abs] at this; linarith
        have h2 : ‖e.connectionFormJKPart x k‖ ≤ ε := (PiLp.norm_apply_le (e.connectionFormJKPart x) k).trans hkv.1
        refine (norm_sub_le _ _).trans ?_
        rw [norm_smul, Real.norm_eq_abs, hBd]
        have := mul_le_mul_of_nonneg_right h1 hK2n
        linarith
      have hskew : ∀ i j, M j i = -M i j := fun i j => by simp [hM, antisymmetrize_apply]
      have hsplit := (hFA.eq_selfDual_add_antiSelfDual_of_skew M hskew).2.1
      have hphi : ‖selfDualComponents ℝ M‖ ≤ 1 + ε := by
        have h := hkv.2.1
        have := norm_le_norm_add_norm_sub' (selfDualComponents ℝ M) unitSelfDualI
        rw [norm_unitSelfDualI] at this
        change ‖selfDualComponents ℝ M - unitSelfDualI‖ ≤ ε at h
        linarith
      have hphiM : ‖antiSelfDualComponents ℝ M‖ ≤ ε := hkv.2.2
      have hMn : ‖M‖ ≤ 3 := by
        have a1 := norm_nonneg (selfDualComponents ℝ M); have a2 := norm_nonneg (antiSelfDualComponents ℝ M)
        have a3 := norm_nonneg M
        nlinarith
      have hMij : ∀ i j, ‖M i j • imaginaryUnits 0‖ ≤ 3 * K2 := fun i j => by
        rw [norm_smul]
        have := ((PiLp.norm_apply_le (M i) j).trans (PiLp.norm_apply_le M i)).trans hMn
        exact mul_le_mul_of_nonneg_right this hK2n
      intro i j
      rw [hQ i j, hK]
      exact norm_interpolated_fieldStrength_le hζ0 hζ1 (hRb i j) (hMij i j) (hdz i) (hdz j) (hab i) (hab j)
    · have hz0 : ζ x = 0 := hz.self_of_nhds
      have hdz : ∀ i, e.directionalDeriv i ζ x = 0 := fun i => by
        rw [Frame.directionalDeriv_congr hz i]; exact Frame.directionalDeriv_const 0 i
      intro i j
      rw [hQ i j, hz0, hdz i, hdz j]
      simpa using (hRb i j).trans hKR
  refine ⟨hinr, by rw [hinl, hinl], fun j => ⟨?_, ?_⟩⟩
  · rw [hinl]
    have := abs_characteristicDensity_le hQbd
    linarith
  · intro h1 h2
    have hdz : ∀ i, e.directionalDeriv i ζ x = 0 := fun i => by
      have := congrArg (fun v : RealFourSpace => v i) h2
      simpa [covariantDeriv_apply, covariantDerivAlong] using this
    have hkv : e.IsApproxParallelComplexStructureAt f ε x := by
      rcases hor with h | h
      · exact h
      · have := h.self_of_nhds; simp [h1] at this
    have hQ1 : quaternionFieldStrength e (fun k y => e.selfDualConnectionForm y k + ζ y • (e.scaledComplexGradient (1 / 4) f y k • imaginaryUnits 0 -
        e.connectionFormJKPart y k)) x = fun i j => M i j • imaginaryUnits 0 := by
      funext i j; rw [hQ i j, h1, hdz i, hdz j]; simp
    rw [hinl, hQ1, characteristicDensity_smul_imaginaryUnits_zero]
    have hphi : ‖selfDualComponents ℝ M - unitSelfDualI‖ ≤ ε := hkv.2.1
    have hphiM : ‖antiSelfDualComponents ℝ M‖ ≤ ε := hkv.2.2
    have u1 := norm_le_norm_add_norm_sub' (selfDualComponents ℝ M) unitSelfDualI
    have u2 := norm_sub_norm_le unitSelfDualI (selfDualComponents ℝ M)
    rw [norm_unitSelfDualI] at u1 u2
    rw [norm_sub_rev] at u2
    have a1 := norm_nonneg (selfDualComponents ℝ M); have a2 := norm_nonneg (antiSelfDualComponents ℝ M)
    rw [abs_le]; constructor <;> nlinarith

instance instFactTopologicalChargeLocality [Fact GaugeConnectionIdentities] [Fact TwoFormDecomposition] : Fact InterpolatedPotentialLocalDensity :=
  ⟨interpolatedPotentialLocalDensity_holds⟩

end MonopoleEquations
