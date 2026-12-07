import MonopoleEquations.ThinTubeGluing.GaugeSymmetryActionIdentities
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Set
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace FieldGaugeInvariance
open DeformationOperatorStructure

theorem differentiableAt_of_contDiffOn_of_isOpen {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {U : Set RealFourSpace} {f : RealFourSpace → W} {x : RealFourSpace}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hx : x ∈ U) : DifferentiableAt ℝ f x :=
  ((hf.differentiableOn (by simp)) x hx).differentiableAt (hU.mem_nhds hx)

variable {e : Frame} {U : Set RealFourSpace} {c : RealFourSpace → FieldSpace} {g : RealFourSpace → GaugeAmbientAlgebra 2 2}

theorem contDiffOn_fieldGaugeTransform [Fact CurvatureGaugeCovariant] [Fact FrameChangeActionProperties] (he : e.IsSmoothOn U) (hc : ContDiffOn ℝ ∞ c U)
    (hg : IsSmoothUnitaryOn g U) : ContDiffOn ℝ ∞ (fieldGaugeTransform e g c) U := by
  have h1 : ContDiffOn ℝ ∞ (gaugeTransform e g (potentialPart c)) U :=
    ((Fact.out : CurvatureGaugeCovariant) 2 2 e U (potentialPart c) g he (contDiffOn_withLp_fst hc) hg).1
  have h2 := contDiffOn_withLp_snd (contDiffOn_fieldSymmetryAction_gauge hg hc)
  simp only [fieldSymmetryAction_one_one_snd] at h2
  exact contDiffOn_toLp_prod h1 h2

theorem fieldGaugeTransform_const {γ : GaugeAmbientAlgebra 2 2} (hAd : InfinitesimalGaugeAlgebra.adjointAction γ = 1) (hact : bifundamentalDoubletFirstRep.groupAction γ = 1) (d : RealFourSpace → FieldSpace) :
    fieldGaugeTransform e (fun _ => γ) d = d := by
  funext x
  apply fieldSpace_ext
  · show gaugeTransform e (fun _ => γ) (potentialPart d) x = (d x).fst
    rw [gaugeTransform_const hAd]; rfl
  · show bifundamentalDoubletFirstRep.groupAction γ (d x).snd = (d x).snd
    rw [hact]; rfl

theorem fieldGaugeTransform_comp [Fact CurvatureGaugeCovariant] [Fact FrameChangeActionProperties] (he : e.IsSmoothOn U) (hc : ContDiffOn ℝ ∞ c U)
    (hg : IsSmoothUnitaryOn g U) {g' : RealFourSpace → GaugeAmbientAlgebra 2 2} (hg' : IsSmoothUnitaryOn g' U) :
    EqOn (fieldGaugeTransform e g' (fieldGaugeTransform e g c)) (fieldGaugeTransform e (fun x => g' x * g x) c) U := by
  intro x hx
  apply fieldSpace_ext
  · show gaugeTransform e g' (gaugeTransform e g (potentialPart c)) x = gaugeTransform e (fun x => g' x * g x) (potentialPart c) x
    exact ((Fact.out : CurvatureGaugeCovariant) 2 2 e U (potentialPart c) g he (contDiffOn_withLp_fst hc) hg).2.2.2.1 g' hg' hx
  · show bifundamentalDoubletFirstRep.groupAction (g' x) (bifundamentalDoubletFirstRep.groupAction (g x) (c x).snd) = bifundamentalDoubletFirstRep.groupAction (g' x * g x) (c x).snd
    exact groupAction_groupAction_eq_mul (hg'.mem_unitary x hx) (hg.mem_unitary x hx) _

theorem norm_covariantDeriv_fieldGaugeTransform [Fact ConnectionTransitionCovariance] [Fact FieldEquationTransitionCovariance] (he : e.IsSmoothOn U) (hc : ContDiffOn ℝ ∞ c U)
    (hg : IsSmoothUnitaryOn g U) {x : RealFourSpace} (hx : x ∈ U) :
    ‖covariantDeriv e (bifundamentalDoubletFirstRep.positiveSpinorConnection e (potentialPart (fieldGaugeTransform e g c))) (spinorPart (fieldGaugeTransform e g c)) x‖ =
      ‖covariantDeriv e (bifundamentalDoubletFirstRep.positiveSpinorConnection e (potentialPart c)) (spinorPart c) x‖ := by
  have hT := (Fact.out : ConnectionTransitionCovariance).gaugeTransform_isTransition he hg.contDiffOn hg.mem_unitary
  have hp := ((Fact.out : ConnectionTransitionCovariance).isParallel_pullback_spinor_adjoint (P := bifundamentalDoubletFirstRep) (A := gaugeTransform e g (potentialPart c)) (A' := potentialPart c) bifundamentalDoubletFirstRep_isQuaternionicUnitary hT.1
    (fun y _ => (congrFun (hT.2 (potentialPart c)) y).symm)).1
  rw [pullback_frameChange_one_one] at hp
  have hU := he.isOpen
  have hκ : DifferentiableAt ℝ (fun y => bifundamentalDoubletFirstRep.positiveAction ((1 : ℍ), (1 : ℍ), g y)) x := differentiableAt_of_contDiffOn_of_isOpen hU hp.contDiffOn hx
  have hΦ : DifferentiableAt ℝ (spinorPart c) x := differentiableAt_of_contDiffOn_of_isOpen hU (contDiffOn_withLp_snd hc) hx
  have hfΦ : spinorPart (fieldGaugeTransform e g c) = fun y => bifundamentalDoubletFirstRep.positiveAction ((1 : ℍ), (1 : ℍ), g y) (spinorPart c y) := by
    funext y; rw [positiveAction_one_one]; rfl
  rw [hfΦ, show potentialPart (fieldGaugeTransform e g c) = gaugeTransform e g (potentialPart c) from rfl, covariantDeriv_apply_of_isParallel hp hx hκ hΦ]
  exact norm_cotangentTensor_map (fun v => ((Fact.out : FieldEquationTransitionCovariance).norm_action_of_mem_unitary bifundamentalDoubletFirstRep_isQuaternionicUnitary (mk_one_one_mem_unitary (hg.mem_unitary x hx))).1 v) _

theorem norm_antiSelfDualFieldStrength_fieldGaugeTransform [Fact ConnectionTransitionCovariance] [Fact FieldEquationTransitionCovariance] (he : e.IsSmoothOn U) (hc : ContDiffOn ℝ ∞ c U)
    (hg : IsSmoothUnitaryOn g U) {x : RealFourSpace} (hx : x ∈ U) : ‖antiSelfDualFieldStrength e (potentialPart (fieldGaugeTransform e g c)) x‖ = ‖antiSelfDualFieldStrength e (potentialPart c) x‖ := by
  have hT := (Fact.out : ConnectionTransitionCovariance).gaugeTransform_isTransition he hg.contDiffOn hg.mem_unitary
  exact ((Fact.out : FieldEquationTransitionCovariance).fieldStrength_transition (A := gaugeTransform e g (potentialPart c)) hT.1 (contDiffOn_withLp_fst hc)
    (fun y _ => (congrFun (hT.2 (potentialPart c)) y).symm) x hx).2.2.2.2.2.1

theorem defectDensity_fieldGaugeTransform [Fact ConnectionTransitionCovariance] [Fact FieldEquationTransitionCovariance] [Fact FrameChangeActionProperties] (he : e.IsSmoothOn U)
    (hc : ContDiffOn ℝ ∞ c U) (hg : IsSmoothUnitaryOn g U) {x : RealFourSpace} (hx : x ∈ U) :
    frameDefectDensity e (fieldGaugeTransform e g c) x = frameDefectDensity e c x := by
  have hk := mk_one_one_mem_unitary (hg.mem_unitary x hx)
  have h3 : (fieldGaugeTransform e g c x).snd = bifundamentalDoubletFirstRep.positiveAction ((1 : ℍ), (1 : ℍ), g x) (c x).snd := by rw [positiveAction_one_one]; rfl
  unfold frameDefectDensity
  rw [norm_covariantDeriv_fieldGaugeTransform he hc hg hx, norm_antiSelfDualFieldStrength_fieldGaugeTransform he hc hg hx, h3, doubletFirstDefect_positiveAction hk, ((Fact.out : FieldEquationTransitionCovariance).norm_action_of_mem_unitary bifundamentalDoubletFirstRep_isQuaternionicUnitary hk).1]

end FieldGaugeInvariance
open FieldGaugeInvariance DeformationOperatorStructure

theorem gaugeTransformProperties_holds [Fact OperatorsGaugeEquivariant] [Fact CurvatureGaugeCovariant] [Fact ConnectionTransitionCovariance] [Fact FieldEquationTransitionCovariance] [Fact CoverCoordinateDeckProperties]
    [Fact FrameChangeActionProperties] : GaugeTransformProperties := by
  intro e U N c he hN hc hq g hg
  have hGI := fun (v : RealFourSpace → FieldSpace) (hv : ContDiffOn ℝ ∞ v U) (x : RealFourSpace) (hx : x ∈ U) =>
    (Fact.out : OperatorsGaugeEquivariant) e U N c v (fun _ => (0 : GaugeAlgebra)) g he hN hq hc hv contDiffOn_const hg x hx
  refine ⟨contDiffOn_fieldGaugeTransform he hc hg, ?_, ?_, ?_, ?_, ?_⟩
  · intro hs
    refine ⟨contDiffOn_fieldGaugeTransform he hc hg, fun x hx => ?_⟩
    rw [(hGI 0 contDiffOn_const x hx).2.2.2, hs.2 x hx]
    exact (hq x hx (g x) (hg.mem_unitary x hx) _).symm
  · intro x hx
    refine ⟨defectDensity_fieldGaugeTransform he hc hg hx, norm_antiSelfDualFieldStrength_fieldGaugeTransform he hc hg hx, fun c' => ?_⟩
    apply fieldSpace_ext
    · show gaugeTransform e g (potentialPart c') x - gaugeTransform e g (potentialPart c) x = (fieldSymmetryAction _ (c' x - c x)).fst
      rw [gaugeTransform_sub]
      ext i
      rw [fieldSymmetryAction_one_one_fst_eq_ad]
      rfl
    · show bifundamentalDoubletFirstRep.groupAction (g x) (c' x).snd - bifundamentalDoubletFirstRep.groupAction (g x) (c x).snd = (fieldSymmetryAction _ (c' x - c x)).snd
      rw [fieldSymmetryAction_one_one_snd, ← map_sub]
      rfl
  · intro g' hg'
    exact fieldGaugeTransform_comp he hc hg hg'
  · intro γ hγ
    have hG := (Fact.out : CoverCoordinateDeckProperties).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 γ hγ
    have hAd : InfinitesimalGaugeAlgebra.adjointAction γ = 1 := hG.2.2.1
    have hγ' : γ ∈ unitary (GaugeAmbientAlgebra 2 2) ∧ bifundamentalDoubletFirstRep.groupAction γ = 1 := hγ
    have hγu : IsSmoothUnitaryOn (fun _ : RealFourSpace => γ) U := ⟨contDiffOn_const, fun _ _ => hγ'.1⟩
    refine ⟨fun x hx => (fieldGaugeTransform_comp he hc hg hγu hx).symm.trans (by rw [fieldGaugeTransform_const hAd hγ'.2]),
      fun x _ => by rw [fieldGaugeTransform_const hAd hγ'.2]⟩
  · intro v hv x hx
    have h := hGI v hv x hx
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [sq_norm_deformationOperator, sq_norm_deformationOperator, h.2.1, h.2.2.1, norm_equationSymmetryAction (mk_one_one_mem_unitary (hg.mem_unitary x hx)),
      ((Fact.out : CurvatureGaugeCovariant) 2 2 e U (potentialPart c) g he (contDiffOn_withLp_fst hc) hg).2.2.2.2.2.1 x hx]

instance instFactGaugeTransformProperties
    [Fact OperatorsGaugeEquivariant] [Fact CurvatureGaugeCovariant] [Fact ConnectionTransitionCovariance] [Fact FieldEquationTransitionCovariance] [Fact CoverCoordinateDeckProperties] [Fact FrameChangeActionProperties] :
    Fact GaugeTransformProperties := ⟨gaugeTransformProperties_holds⟩

end MonopoleEquations
