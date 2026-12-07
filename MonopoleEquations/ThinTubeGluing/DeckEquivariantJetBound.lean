import MonopoleEquations.ThinTubeGluing.FrameChangeAdjointExpansion
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Filter Set
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace CovariantJetEquivariance

variable {e : Frame} {U : Set RealFourSpace} {ψ : RealFourSpace → RealFourSpace} {k : SpinGaugeMonoid 2 2} {c : RealFourSpace → FieldSpace}

theorem contDiffOn_fieldStrength (he : e.IsSmoothOn U) (hcs : ContDiffOn ℝ ∞ c U) (m n : Fin 4) :
    ContDiffOn ℝ ∞ (fun y => fieldStrength e (potentialPart c) y m n) U := by
  have h := ((Fact.out : GaugeConnectionIdentities).adjointConnection_isMetricOn_and_curvature he (TubeSymmetryEquivariance.contDiffOn_potentialPart hcs)).2.1
  exact (piLpProj GaugeAlgebra n).contDiff.comp_contDiffOn ((piLpProj (CotangentTensor GaugeAlgebra) m).contDiff.comp_contDiffOn h)

theorem iteratedCovariantDeriv_fieldStrength_eq_tensorChangeOfBasis (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (htr : IsTransition e U e U ψ (fun _ => k))
    (hcs : ContDiffOn ℝ ∞ c U) (hc : ∀ x ∈ U, c x = fieldSymmetryAction k (c (ψ x))) (i j : Fin 4) :
    ∀ I : List (Fin 4), ∀ y ∈ U, iteratedCovariantDerivAlong e (adjointConnection (potentialPart c)) I (fun y => fieldStrength e (potentialPart c) y i j) y =
      tensorChangeOfBasis (frameChangeEntry k) I (fun J => ∑ a : Fin 4 × Fin 4, ((frameChangeEntry k a.1 i * frameChangeEntry k a.2 j) • InfinitesimalGaugeAlgebra.adjointAction k.2.2)
        (iteratedCovariantDerivAlong e (adjointConnection (potentialPart c)) J (fun y => fieldStrength e (potentialPart c) y a.1 a.2) (ψ y))) := by
  have hd : ∀ (J : List (Fin 4)) (a : Fin 4 × Fin 4), ∀ y ∈ U,
      DifferentiableAt ℝ (iteratedCovariantDerivAlong e (adjointConnection (potentialPart c)) J (fun y => fieldStrength e (potentialPart c) y a.1 a.2)) y :=
    fun J a y hy => differentiableAt_iteratedCovariantDerivAlong htr.isLocalIsometry.source_smoothOn (TransitionSymmetryActions.contDiffOn_adjointConnection (TubeSymmetryEquivariance.contDiffOn_potentialPart hcs))
      (contDiffOn_fieldStrength htr.isLocalIsometry.source_smoothOn hcs a.1 a.2) J hy
  have hΓ : ∀ y ∈ U, ∀ (i' : Fin 4) (a : Fin 4 × Fin 4) (w : GaugeAlgebra),
      adjointConnection (potentialPart c) y i' (((frameChangeEntry k a.1 i * frameChangeEntry k a.2 j) • InfinitesimalGaugeAlgebra.adjointAction k.2.2) w) =
        ∑ j', frameChangeEntry k j' i' • ((frameChangeEntry k a.1 i * frameChangeEntry k a.2 j) • InfinitesimalGaugeAlgebra.adjointAction k.2.2) (adjointConnection (potentialPart c) (ψ y) j' w) :=
    fun y hy i' a w => adjointConnection_smul_adjointAction_eq_sum hk hc (frameChangeEntry k a.1 i * frameChangeEntry k a.2 j) y hy i' w
  have hu := fieldStrength_eq_sum_adjointAction htr hcs hc i j
  have hfr := fderiv_apply_frame_eq_sum_of_isTransition htr
  have hψ := differentiableAt_of_isTransition htr
  have hU := htr.isLocalIsometry.source_smoothOn.isOpen
  have hm := htr.isLocalIsometry.mapsTo
  exact iteratedCovariantDerivAlong_eq_tensorChangeOfBasis (W := GaugeAlgebra) (ι := Fin 4 × Fin 4) e U ψ (frameChangeEntry k) (adjointConnection (potentialPart c)) (adjointConnection (potentialPart c))
    (fun y => fieldStrength e (potentialPart c) y i j) (fun a y => fieldStrength e (potentialPart c) y a.1 a.2)
    (fun a => (frameChangeEntry k a.1 i * frameChangeEntry k a.2 j) • InfinitesimalGaugeAlgebra.adjointAction k.2.2) hU hm hψ hfr hd hΓ hu

theorem iteratedCovariantDeriv_spinorPart_eq_tensorChangeOfBasis (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (htr : IsTransition e U e U ψ (fun _ => k))
    (hcs : ContDiffOn ℝ ∞ c U) (hc : ∀ x ∈ U, c x = fieldSymmetryAction k (c (ψ x))) :
    ∀ I : List (Fin 4), ∀ y ∈ U, iteratedCovariantDerivAlong e (bifundamentalDoubletFirstRep.gaugeConnection (potentialPart c)) I (spinorPart c) y =
      tensorChangeOfBasis (frameChangeEntry k) I (fun J => ∑ _a : Unit, bifundamentalDoubletFirstRep.positiveAction k (iteratedCovariantDerivAlong e (bifundamentalDoubletFirstRep.gaugeConnection (potentialPart c)) J (spinorPart c) (ψ y))) :=
  iteratedCovariantDerivAlong_eq_tensorChangeOfBasis e U ψ (frameChangeEntry k) (bifundamentalDoubletFirstRep.gaugeConnection (potentialPart c)) (bifundamentalDoubletFirstRep.gaugeConnection (potentialPart c)) (spinorPart c) (fun _ : Unit => spinorPart c)
    (fun _ => bifundamentalDoubletFirstRep.positiveAction k) htr.isLocalIsometry.source_smoothOn.isOpen htr.isLocalIsometry.mapsTo (differentiableAt_of_isTransition htr) (fderiv_apply_frame_eq_sum_of_isTransition htr)
    (fun J _ y hy => differentiableAt_iteratedCovariantDerivAlong htr.isLocalIsometry.source_smoothOn (contDiffOn_gaugeConnection (TubeSymmetryEquivariance.contDiffOn_potentialPart hcs))
      (TubeSymmetryEquivariance.contDiffOn_spinorPart hcs) J hy)
    (fun y hy i' _ w => gaugeConnection_positiveAction_eq_sum hk hc y hy i' w)
    (fun y hy => by simp [TubeSymmetryEquivariance.spinorPart_eq_positiveAction_of_invariant hc y hy])

theorem fieldJetBound_of_fieldJetBound_apply (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (htr : IsTransition e U e U ψ (fun _ => k))
    (hcs : ContDiffOn ℝ ∞ c U) (hc : ∀ x ∈ U, c x = fieldSymmetryAction k (c (ψ x))) :
    ∀ d t, ∀ x ∈ U, LocalConfiguration.FieldJetBound bifundamentalDoubletFirstRep ⟨U, e, potentialPart c, spinorPart c⟩ d (ψ x) t →
      LocalConfiguration.FieldJetBound bifundamentalDoubletFirstRep ⟨U, e, potentialPart c, spinorPart c⟩ d x (100 * t) := by
  intro d t x hx hJ
  have hn := (Fact.out : FieldEquationTransitionCovariance).norm_action_of_mem_unitary TubeSymmetryEquivariance.isQuaternionicUnitary_bifundamentalDoubletFirstRep hk
  have hu : k.2.2 ∈ unitary (GaugeAmbientAlgebra 2 2) := hn.2.2.2.2.2.1
  have ht : 1 ≤ d → 0 ≤ t := fun hd => by
    have h1 : ‖iteratedCovariantDerivAlong e (bifundamentalDoubletFirstRep.gaugeConnection (potentialPart c)) [] (spinorPart c) (ψ x)‖ ≤ t ^ (([] : List (Fin 4)).length + 1) :=
      hJ.spinor_jetLe [] (by simpa using hd)
    simpa using (norm_nonneg _).trans h1
  refine ⟨fun i j I hI => ?_, fun I hI => ?_⟩
  · have t0 : 0 ≤ t := ht (by omega)
    show ‖iteratedCovariantDerivAlong e (adjointConnection (potentialPart c)) I (fun y => fieldStrength e (potentialPart c) y i j) x‖ ≤ (100 * t) ^ (I.length + 2)
    rw [iteratedCovariantDeriv_fieldStrength_eq_tensorChangeOfBasis hk htr hcs hc i j I x hx]
    refine (norm_tensorChangeOfBasis_le (frameChangeEntry k) (abs_frameChangeEntry_le_one htr hx) (16 * t ^ (I.length + 2)) I _ fun J hJl => ?_).trans ?_
    · calc ‖∑ a : Fin 4 × Fin 4, ((frameChangeEntry k a.1 i * frameChangeEntry k a.2 j) • InfinitesimalGaugeAlgebra.adjointAction k.2.2)
            (iteratedCovariantDerivAlong e (adjointConnection (potentialPart c)) J (fun y => fieldStrength e (potentialPart c) y a.1 a.2) (ψ x))‖
          ≤ ∑ a : Fin 4 × Fin 4, ‖((frameChangeEntry k a.1 i * frameChangeEntry k a.2 j) • InfinitesimalGaugeAlgebra.adjointAction k.2.2)
            (iteratedCovariantDerivAlong e (adjointConnection (potentialPart c)) J (fun y => fieldStrength e (potentialPart c) y a.1 a.2) (ψ x))‖ := norm_sum_le _ _
        _ ≤ ∑ _a : Fin 4 × Fin 4, t ^ (I.length + 2) := by
          refine Finset.sum_le_sum fun a _ => ?_
          have h1 : ‖iteratedCovariantDerivAlong e (adjointConnection (potentialPart c)) J (fun y => fieldStrength e (potentialPart c) y a.1 a.2) (ψ x)‖ ≤
              t ^ (J.length + 2) := hJ.fieldStrength_jetLe a.1 a.2 J (by omega)
          rw [hJl] at h1
          rw [ContinuousLinearMap.smul_apply, norm_smul, InfinitesimalGaugeAlgebra.norm_adjointAction_of_mem_unitary hu, Real.norm_eq_abs, abs_mul]
          have h2 : |frameChangeEntry k a.1 i| * |frameChangeEntry k a.2 j| ≤ 1 :=
            mul_le_one₀ (abs_frameChangeEntry_le_one htr hx _ _) (abs_nonneg _) (abs_frameChangeEntry_le_one htr hx _ _)
          calc |frameChangeEntry k a.1 i| * |frameChangeEntry k a.2 j| *
                ‖iteratedCovariantDerivAlong e (adjointConnection (potentialPart c)) J (fun y => fieldStrength e (potentialPart c) y a.1 a.2) (ψ x)‖
              ≤ 1 * t ^ (I.length + 2) :=
                mul_le_mul h2 h1 (norm_nonneg _) zero_le_one
            _ = t ^ (I.length + 2) := one_mul _
        _ = 16 * t ^ (I.length + 2) := by simp
    · have e1 : (4 : ℝ) ^ I.length * (16 * t ^ (I.length + 2)) = (4 * t) ^ (I.length + 2) := by ring
      rw [e1]
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
  · have t0 : 0 ≤ t := ht (by omega)
    show ‖iteratedCovariantDerivAlong e (bifundamentalDoubletFirstRep.gaugeConnection (potentialPart c)) I (spinorPart c) x‖ ≤ (100 * t) ^ (I.length + 1)
    rw [iteratedCovariantDeriv_spinorPart_eq_tensorChangeOfBasis hk htr hcs hc I x hx]
    refine (norm_tensorChangeOfBasis_le (frameChangeEntry k) (abs_frameChangeEntry_le_one htr hx) (t ^ (I.length + 1)) I _ fun J hJl => ?_).trans ?_
    · have h1 : ‖iteratedCovariantDerivAlong e (bifundamentalDoubletFirstRep.gaugeConnection (potentialPart c)) J (spinorPart c) (ψ x)‖ ≤ t ^ (J.length + 1) := hJ.spinor_jetLe J (by omega)
      rw [hJl] at h1
      simpa [hn.1] using h1
    · calc (4 : ℝ) ^ I.length * t ^ (I.length + 1) ≤ 4 ^ (I.length + 1) * t ^ (I.length + 1) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (pow_nonneg t0 _)
        _ = (4 * t) ^ (I.length + 1) := by ring
        _ ≤ (100 * t) ^ (I.length + 1) := pow_le_pow_left₀ (by positivity) (by linarith) _

end CovariantJetEquivariance

theorem deckEquivariantJetBound_holds [Fact FrameChangeActionProperties] [Fact FieldEquationTransitionCovariance] : DeckEquivariantJetBound := by
  intro L ρ e N hB h hh c hcs hc d t x hx hJ
  have hA := (Fact.out : FrameChangeActionProperties)
  rcases hJ with hJ | hJ
  · have hk : rotationLift thirdTurnAngle h ∈ unitary (SpinGaugeMonoid 2 2) := hA.2.2.2.2.1 thirdTurnAngle h hh
    have htr : IsTransition e (tube ρ) e (tube ρ) L.screwMotion (fun _ => rotationLift thirdTurnAngle h) := ⟨hB.isTransition_screw.isLocalIsometry, contDiffOn_const, fun _ _ => hk⟩
    exact CovariantJetEquivariance.fieldJetBound_of_fieldJetBound_apply hk htr hcs (fun y hy => (hc y hy).1) d t x hx hJ
  · have hk : (1 : SpinGaugeMonoid 2 2) ∈ unitary (SpinGaugeMonoid 2 2) := one_mem _
    exact CovariantJetEquivariance.fieldJetBound_of_fieldJetBound_apply hk hB.isTransition_translation hcs (fun y hy => by rw [hA.2.1]; exact (hc y hy).2) d t x hx hJ

instance instFactEquivariantJets [Fact FrameChangeActionProperties] [Fact FieldEquationTransitionCovariance] : Fact DeckEquivariantJetBound := ⟨deckEquivariantJetBound_holds⟩

end MonopoleEquations
