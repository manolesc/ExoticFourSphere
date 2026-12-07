import MonopoleEquations.ThinTubeGluing.SeedOrbitDistanceBound
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Metric Set
noncomputable section
namespace MonopoleEquations
open LocalJetEnergyBound

theorem perturbedEpsilonRegularity [Fact PerturbedEpsilonRegularity] [Fact ExistsOrbitTubularNeighborhood] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] : SmallEnergyNearBasePoint := by
  intro K δ hδ
  have hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)
  obtain ⟨δ₀, n, -, hT⟩ := (Fact.out : ExistsOrbitTubularNeighborhood) 1 one_pos
  have hinv : ∀ g ∈ unitary (GaugeAmbientAlgebra 2 2), ∀ v, distSeedOrbit (bifundamentalDoubletFirstRep.groupAction g v) = distSeedOrbit v := fun g hg v =>
    (hT.distSeedOrbit_invariant v).1 g hg
  obtain ⟨ε, C₀, hε, hPR⟩ := (Fact.out : PerturbedEpsilonRegularity) 2 2 RepresentationSpace bifundamentalDoubletFirstRep firstRepCouplings hV K
  obtain ⟨B0, hB0, hjb⟩ := jetNormSq_zero_le_of_isPerturbedSolution K
  set K1 := max K 1 with hK1
  have hK1p : 0 < K1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  set v₀ := 1 / (24 * K1 ^ 4) with hv₀
  have hv₀p : 0 < v₀ := by positivity
  set vBall := volume.real (ball (0 : RealFourSpace) 1) with hvolBall
  have hV1p : 0 ≤ vBall := measureReal_nonneg
  have hX : 0 ≤ B0 * vBall := mul_nonneg hB0 hV1p
  set ρ := min (1 / 2) (ε / (2 * (B0 * vBall + 1))) with hρ
  have hρp : 0 < ρ := lt_min (by norm_num) (by positivity)
  have hρ1 : ρ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hρh : ρ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  obtain ⟨t, ht⟩ := hPR ρ 0 hρp hρ1
  set L := 4 * K1 * t ^ 2 with hL
  have hL0 : 0 ≤ L := by positivity
  set s := min (ρ / 2) (δ / (2 * (L + 1))) with hs
  have hs0 : 0 < s := lt_min (by linarith) (by positivity)
  set I₀ := (δ / 2) ^ 2 * v₀ * volume.real (ball (0 : RealFourSpace) s) with hI₀
  have hI₀p : 0 < I₀ := by
    have : 0 < volume.real (ball (0 : RealFourSpace) s) := by
      rw [measureReal_def]
      exact ENNReal.toReal_pos (measure_ball_pos _ _ hs0).ne' measure_ball_lt_top.ne
    positivity
  refine ⟨min (ε * v₀ / 4) (I₀ / 2), lt_min (by positivity) (by linarith), ?_⟩
  intro D NF ND hU hPS hint
  have hok := hPS.isSmooth
  have hvol : ∀ y ∈ D.domain, v₀ ≤ D.frame.volumeDensity y := fun y hy =>
    one_div_le_volumeDensity hK1p hok.frame_isSmoothOn (frameBoundedOn_mono hPS.frameBoundedOn subset_rfl (Nat.zero_le _) (le_max_left _ _)) hy
  have hvol0 : ∀ y, 0 ≤ D.frame.volumeDensity y := fun y => inv_nonneg.mpr (abs_nonneg _)
  set g : RealFourSpace → ℝ := fun y => (‖covariantDeriv D.frame (bifundamentalDoubletFirstRep.positiveSpinorConnection D.frame D.potential) D.spinor y‖ ^ 2 + ‖antiSelfDualFieldStrength D.frame D.potential y‖ ^ 2 +
    distSeedOrbit (D.spinor y) ^ 2) * D.frame.volumeDensity y with hg
  have hgc : ContinuousOn g D.domain := continuousOn_energyIntegrand hok
  have hInt : ∀ r < 1, IntegrableOn g (ball 0 r) := fun r hr => by
    have hsub : closedBall (0 : RealFourSpace) r ⊆ D.domain := by rw [hU]; exact closedBall_subset_ball hr
    exact ((hgc.mono hsub).integrableOn_compact (isCompact_closedBall 0 r)).mono_set
      ball_subset_closedBall
  have hIJ : IntegrableOn (D.jetNormSq bifundamentalDoubletFirstRep 0) (ball 0 ρ) := by
    have hsub : closedBall (0 : RealFourSpace) ρ ⊆ D.domain := by rw [hU]; exact closedBall_subset_ball hρh
    exact (((continuousOn_jetNormSq_zero hok).mono hsub).integrableOn_compact (isCompact_closedBall 0 ρ)).mono_set
      ball_subset_closedBall
  have hpt : ∀ y ∈ D.domain, D.jetNormSq bifundamentalDoubletFirstRep 0 y ≤ B0 + 2 / v₀ * g y := by
    intro y hy
    have h1 := hjb D NF ND 12 (by norm_num) hPS y hy
    have hv := hvol y hy
    have hq : ‖covariantDeriv D.frame (bifundamentalDoubletFirstRep.positiveSpinorConnection D.frame D.potential) D.spinor y‖ ^ 2 + ‖antiSelfDualFieldStrength D.frame D.potential y‖ ^ 2 ≤ g y / v₀ := by
      rw [le_div_iff₀ hv₀p]
      have ha : 0 ≤ ‖covariantDeriv D.frame (bifundamentalDoubletFirstRep.positiveSpinorConnection D.frame D.potential) D.spinor y‖ ^ 2 + ‖antiSelfDualFieldStrength D.frame D.potential y‖ ^ 2 := by positivity
      calc (‖covariantDeriv D.frame (bifundamentalDoubletFirstRep.positiveSpinorConnection D.frame D.potential) D.spinor y‖ ^ 2 + ‖antiSelfDualFieldStrength D.frame D.potential y‖ ^ 2) * v₀
          ≤ (‖covariantDeriv D.frame (bifundamentalDoubletFirstRep.positiveSpinorConnection D.frame D.potential) D.spinor y‖ ^ 2 + ‖antiSelfDualFieldStrength D.frame D.potential y‖ ^ 2) * D.frame.volumeDensity y :=
            mul_le_mul_of_nonneg_left hv ha
        _ ≤ g y := by
            simp only [hg]
            exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (hvol0 y)
    have : 2 / v₀ * g y = 2 * (g y / v₀) := by ring
    linarith
  have hEn : D.energy bifundamentalDoubletFirstRep (ball 0 ρ) ≤ ε := by
    have hc1 : IntegrableOn (fun _ : RealFourSpace => B0) (ball (0 : RealFourSpace) ρ) :=
      integrableOn_const measure_ball_lt_top.ne
    have hc2 : IntegrableOn (fun y => 2 / v₀ * g y) (ball (0 : RealFourSpace) ρ) := (hInt ρ hρh).const_mul _
    have hmono : (∫ y in ball 0 ρ, D.jetNormSq bifundamentalDoubletFirstRep 0 y) ≤ ∫ y in ball 0 ρ, (B0 + 2 / v₀ * g y) :=
      setIntegral_mono_on hIJ (hc1.add hc2) measurableSet_ball
        (fun y hy => hpt y (by rw [hU]; exact ball_subset_ball hρ1 hy))
    rw [integral_add hc1 hc2, setIntegral_const, smul_eq_mul, integral_const_mul] at hmono
    have hvb : volume.real (ball (0 : RealFourSpace) ρ) = ρ ^ 4 * vBall := by
      rw [hvolBall, measureReal_def, measureReal_def, Measure.addHaar_ball volume (0 : RealFourSpace) hρp.le,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hρp.le _), finrank_euclideanSpace_fin]
    have hgi : (∫ y in ball 0 ρ, g y) ≤ ε * v₀ / 4 := (hint ρ hρh).trans (min_le_left _ _)
    have h1 : ρ ^ 4 ≤ ρ := pow_le_of_le_one hρp.le hρ1 (by norm_num)
    have h2 : ρ ≤ ε / (2 * (B0 * vBall + 1)) := min_le_right _ _
    have h3 : B0 * vBall * (ε / (2 * (B0 * vBall + 1))) ≤ ε / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have h4 : volume.real (ball (0 : RealFourSpace) ρ) * B0 ≤ ε / 2 := by
      rw [hvb]
      calc ρ ^ 4 * vBall * B0 = B0 * vBall * ρ ^ 4 := by ring
        _ ≤ B0 * vBall * ρ := mul_le_mul_of_nonneg_left h1 hX
        _ ≤ B0 * vBall * (ε / (2 * (B0 * vBall + 1))) := mul_le_mul_of_nonneg_left h2 hX
        _ ≤ ε / 2 := h3
    have h5 : 2 / v₀ * ∫ y in ball 0 ρ, g y ≤ ε / 2 := by
      calc 2 / v₀ * ∫ y in ball 0 ρ, g y ≤ 2 / v₀ * (ε * v₀ / 4) :=
            mul_le_mul_of_nonneg_left hgi (by positivity)
        _ = ε / 2 := by field_simp; ring
    show (∫ y in ball 0 ρ, D.jetNormSq bifundamentalDoubletFirstRep 0 y) ≤ ε
    linarith
  have hsubρ : ball (0 : RealFourSpace) ρ ⊆ D.domain := by rw [hU]; exact ball_subset_ball hρ1
  have hPS' := isPerturbedSolution_restrict hPS hsubρ isOpen_ball (show 0 + 3 ≤ 12 by norm_num)
  obtain ⟨-, hJ⟩ := ht (D.restrict (ball 0 ρ)) NF ND 0 rfl hPS' hIJ hEn
  have hcov : ∀ y ∈ ball (0 : RealFourSpace) (ρ / 2), ∀ i, ‖covariantDerivAlong D.frame (bifundamentalDoubletFirstRep.gaugeConnection D.potential) i D.spinor y‖ ≤ t ^ 2 := by
    intro y hy i
    have := (hJ y hy).spinor_jetLe [i] (by simp)
    simpa [iteratedCovariantDerivAlong, LocalConfiguration.restrict] using this
  have hsub : ball (0 : RealFourSpace) (ρ / 2) ⊆ D.domain := by rw [hU]; exact ball_subset_ball (by linarith)
  have hco : ∀ y ∈ ball (0 : RealFourSpace) (ρ / 2), ‖D.frame.coframe y‖ ≤ K1 := fun y hy =>
    (hPS.frameBoundedOn y (hsub hy)).1.trans (le_max_left _ _)
  have hlip := sub_le_distSeedOrbit_of_norm_covariantDerivAlong_le hV hinv hok.frame_isSmoothOn hok.spinor_contDiffOn hsub hco hcov
  by_contra hcon
  have hcon' : δ ≤ distSeedOrbit (D.spinor 0) := not_lt.mp hcon
  have hsball : ∀ x ∈ ball (0 : RealFourSpace) s, (δ / 2) ^ 2 * v₀ ≤ g x := by
    intro x hx
    have hxr : x ∈ ball (0 : RealFourSpace) (ρ / 2) := ball_subset_ball (min_le_left _ _) hx
    have hxU : x ∈ D.domain := hsub hxr
    have hnx : ‖x‖ < s := mem_ball_zero_iff.1 hx
    have hLs : L * ‖x‖ ≤ δ / 2 := by
      have h1 : L * ‖x‖ ≤ L * s := mul_le_mul_of_nonneg_left hnx.le hL0
      have h2 : L * s ≤ L * (δ / (2 * (L + 1))) := mul_le_mul_of_nonneg_left (min_le_right _ _) hL0
      have h3 : L * (δ / (2 * (L + 1))) ≤ δ / 2 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      linarith
    have hd : δ / 2 ≤ distSeedOrbit (D.spinor x) := by
      have := hlip x hxr
      have e1 : 4 * K1 * t ^ 2 * ‖x‖ = L * ‖x‖ := by rw [hL]
      linarith
    have hd2 : (δ / 2) ^ 2 ≤ distSeedOrbit (D.spinor x) ^ 2 := pow_le_pow_left₀ (by positivity) hd 2
    calc (δ / 2) ^ 2 * v₀ ≤ distSeedOrbit (D.spinor x) ^ 2 * D.frame.volumeDensity x :=
          mul_le_mul hd2 (hvol x hxU) hv₀p.le (sq_nonneg _)
      _ ≤ g x := by
          simp only [hg]
          refine mul_le_mul_of_nonneg_right ?_ (hvol0 x)
          have := sq_nonneg ‖covariantDeriv D.frame (bifundamentalDoubletFirstRep.positiveSpinorConnection D.frame D.potential) D.spinor x‖
          have := sq_nonneg ‖antiSelfDualFieldStrength D.frame D.potential x‖
          linarith
  have hs1 : s < 1 := (min_le_left _ _).trans_lt (by linarith)
  have h4 := mul_volume_ball_le_setIntegral (hInt s hs1) hsball
  have h5 : (∫ y in ball 0 s, g y) ≤ min (ε * v₀ / 4) (I₀ / 2) := hint s hs1
  have h6 : min (ε * v₀ / 4) (I₀ / 2) ≤ I₀ / 2 := min_le_right _ _
  linarith

instance instFactSmallPerturbation [Fact PerturbedEpsilonRegularity] [Fact ExistsOrbitTubularNeighborhood] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] :
    Fact SmallEnergyNearBasePoint := ⟨perturbedEpsilonRegularity⟩

end MonopoleEquations
