import MonopoleEquations.APrioriEstimates.SymbolInvarianceUnderPositiveAction
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Metric Set
noncomputable section
namespace MonopoleEquations
namespace DiagonalTransitionInvariance

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem isTransition_restrict {e e' : Frame} {U U' U₁ U₁' : Set RealFourSpace} {ψ : RealFourSpace → RealFourSpace} {k : RealFourSpace → SpinGaugeMonoid r s}
    (h : IsTransition e U e' U' ψ k) (hU₁ : IsOpen U₁) (hs : U₁ ⊆ U) (hU₁' : IsOpen U₁') (hs' : U₁' ⊆ U')
    (hm : MapsTo ψ U₁ U₁') : IsTransition e U₁ e' U₁' ψ k :=
  ⟨⟨⟨hU₁, h.isLocalIsometry.source_smoothOn.contDiffOn.mono hs, fun x hx => h.isLocalIsometry.source_smoothOn.isInvertible x (hs hx)⟩,
    ⟨hU₁', h.isLocalIsometry.target_smoothOn.contDiffOn.mono hs', fun x hx => h.isLocalIsometry.target_smoothOn.isInvertible x (hs' hx)⟩,
    h.isLocalIsometry.contDiffOn.mono hs, hm, fun x hx => h.isLocalIsometry.norm_frameChange_apply x (hs hx), fun x hx => h.isLocalIsometry.fderiv_comp_frame_eq x (hs hx)⟩,
    h.contDiffOn.mono hs, fun x hx => h.mem_unitary x (hs hx)⟩

theorem covariantDeriv_const (e : Frame) (Γ : Connection V) (v : V) (x : RealFourSpace) (i : Fin 4) :
    covariantDeriv e Γ (fun _ => v) x i = Γ x i v := by
  simp [covariantDeriv, covariantDerivAlong, Frame.directionalDeriv]

theorem contDiff_imI : ContDiff ℝ ∞ (fun p : ℍ => p.imI) := by
  have : (fun p : ℍ => p.imI) = fun p => ⟪imaginaryUnits 0, p⟫ := funext fun p => by
    rw [← QuaternionicConnectionTensor.imCoords_eq_inner]; rfl
  rw [this]; exact contDiff_const.inner ℝ contDiff_id

theorem contDiffOn_sig_apply {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) (i : Fin 4) :
    ContDiffOn ℝ ∞ (fun x => e.connectionFormICoeff x i) U := by
  have : ContDiffOn ℝ ∞ e.connectionFormICoeff U := by
    unfold Frame.connectionFormICoeff
    exact contDiffOn_toLp fun i => contDiff_imI.comp_contDiffOn (contDiffOn_pi.1 he.contDiffOn_selfDualConnectionForm i)
  exact (piLpProj ℝ i).contDiff.comp_contDiffOn this

theorem contDiffOn_twistedConnection (P : QuaternionicRepresentation r s V) {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) {A : GaugePotential r s}
    {θ : RealFourSpace → RealFourSpace} (hA : ContDiffOn ℝ ∞ A U) (hθ : ContDiffOn ℝ ∞ θ U) :
    ContDiffOn ℝ ∞ (P.twistedConnection e A θ) U := by
  unfold QuaternionicRepresentation.twistedConnection
  refine contDiffOn_pi.2 fun i => ?_
  exact (((contDiffOn_sig_apply he i).add ((piLpProj ℝ i).contDiff.comp_contDiffOn hθ)).smul contDiffOn_const).add
    (P.infinitesimalAction.contDiff.comp_contDiffOn ((piLpProj (InfinitesimalGaugeAlgebra r s) i).contDiff.comp_contDiffOn hA))

theorem eq_zero_of_infinitesimalAction_basePoint_eq_zero (hX : FirstRepBasePointOrbitMapBijective) {ξ : RankTwoGaugeAlgebra} (h : bifundamentalDoubletFirstRep.infinitesimalAction ξ firstRepBasePointAtOne = 0) : ξ = 0 := by
  have h1 : bifundamentalDoubletFirstRep.quaternionicOrbitMap firstRepBasePointAtOne (Pi.single 0 ξ) = bifundamentalDoubletFirstRep.quaternionicOrbitMap firstRepBasePointAtOne 0 := by
    rw [map_zero]
    simp [QuaternionicRepresentation.quaternionicOrbitMap, ContinuousLinearMap.sum_apply, Fin.sum_univ_four, Pi.single_apply, h]
  have := congrFun ((hX 1 (Or.inl rfl)).1 h1) 0
  simpa using this

variable {δ₀ : ℝ} {n : RepresentationSpace → RankTwoGaugeAlgebra}

theorem seedPotential_eq_transitionPotential (hW : TwistedConnectionCovariance) (hSB : SeedAndUnitaryGaugeReduction) (hE : FieldEquationTransitionCovariance) (hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary)
    (hX : FirstRepBasePointOrbitMapBijective) (hT : OrbitTubularNeighborhood δ₀ n) {e e' : Frame} {U U' : Set RealFourSpace} {ψ : RealFourSpace → RealFourSpace}
    {k : RealFourSpace → SpinGaugeMonoid 2 2} {f f' : RealFourSpace → ℝ} (htr : IsTransition e U e' U' ψ k) (hd : ∀ x ∈ U, IsDiagonalUnitaryTransition (k x))
    (hf : ContDiffOn ℝ ∞ f U) (hf' : ContDiffOn ℝ ∞ f' U') (hff : ∀ x ∈ U, f x = f' (ψ x)) :
    ∀ x ∈ U, seedPotential e f x = transitionPotential e ψ k (seedPotential e' f') x := by
  intro x hx
  have hSB' := hSB e' U' f' htr.isLocalIsometry.target_smoothOn hf'
  have hSBa := hSB e U f htr.isLocalIsometry.source_smoothOn hf
  have wc := (hW (P := bifundamentalDoubletFirstRep) (A := transitionPotential e ψ k (seedPotential e' f')) (A' := seedPotential e' f')
    (Ψ := fun _ => firstRepBasePointAtOne) (Ψ' := fun _ => firstRepBasePointAtOne) (1 / 4) hV htr (fun y hy => (hd y hy).normalizesImagI)
    hSB'.2.2.2.1 hf' contDiffOn_const (fun _ _ => rfl) hff
    (fun y hy => (positiveAction_firstRepBasePointAtOne hE hV hT (hd y hy)).symm)).2 x hx
  have hB' : covariantDeriv e' (bifundamentalDoubletFirstRep.twistedConnection e' (seedPotential e' f') (e'.scaledComplexGradient (1 / 4) f')) (fun _ => firstRepBasePointAtOne) (ψ x) = 0 :=
    ((hSB'.2.2.2.2.1 (ψ x) (htr.isLocalIsometry.mapsTo hx)).2.1)
  have hB : covariantDeriv e (bifundamentalDoubletFirstRep.twistedConnection e (transitionPotential e ψ k (seedPotential e' f')) (e.scaledComplexGradient (1 / 4) f)) (fun _ => firstRepBasePointAtOne) x = 0 := by
    rw [wc.1, hB', map_zero]
  have h0 : covariantDeriv e (bifundamentalDoubletFirstRep.twistedConnection e (seedPotential e f) (e.scaledComplexGradient (1 / 4) f)) (fun _ => firstRepBasePointAtOne) x = 0 :=
    (hSBa.2.2.2.2.1 x hx).2.1
  refine (PiLp.ext fun i => ?_).symm
  have e1 := congrArg (fun w : CotangentTensor RepresentationSpace => w i) hB
  have e2 := congrArg (fun w : CotangentTensor RepresentationSpace => w i) h0
  simp only [covariantDeriv_const, QuaternionicRepresentation.twistedConnection, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    PiLp.zero_apply] at e1 e2
  have e3 : bifundamentalDoubletFirstRep.infinitesimalAction (transitionPotential e ψ k (seedPotential e' f') x i - seedPotential e f x i) firstRepBasePointAtOne = 0 := by
    rw [map_sub, ContinuousLinearMap.sub_apply]
    have := e1.trans e2.symm
    simp only [add_right_inj] at this
    rw [this, sub_self]
  exact sub_eq_zero.1 (eq_zero_of_infinitesimalAction_basePoint_eq_zero hX e3)

end DiagonalTransitionInvariance
end MonopoleEquations
