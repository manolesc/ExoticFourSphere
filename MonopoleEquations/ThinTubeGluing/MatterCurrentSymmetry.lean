import MonopoleEquations.ThinTubeGluing.NormalizedModelSolutions
import MonopoleEquations.ConnectionsAndCurvature.GeometricHypothesisInstances
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentations
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Filter Set
noncomputable section
namespace MonopoleEquations
namespace LocalizedCurrentCoercivity
open PlanarFieldEquations DeckPeriodicTubeSolutions

theorem bifundamentalDoubletFirstRep_isValid : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)

theorem inner_map_map_of_norm_eq {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (L : W →L[ℝ] W)
    (hL : ∀ v, ‖L v‖ = ‖v‖) (v w : W) : ⟪L v, L w⟫ = ⟪v, w⟫ :=
  (⟨L.toLinearMap, hL⟩ : W →ₗᵢ[ℝ] W).inner_map_map v w

theorem cotangentTensorMap_apply {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] (O : RealFourSpace →L[ℝ] RealFourSpace) (κ : W →L[ℝ] W') (u : CotangentTensor W) (i : Fin 4) :
    pullbackTensorMap O κ u i = ∑ j, O (EuclideanSpace.single i 1) j • κ (u j) := by
  simp [pullbackTensorMap]

theorem principalSymbol_apply {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] (γ : Fin 4 → (W →L[ℝ] W')) (u : CotangentTensor W) :
    principalSymbol γ u = ∑ i, γ i (u i) := by
  simp [principalSymbol]

theorem fieldSymmetryAction_apply (k : SpinGaugeMonoid 2 2) (u : FieldSpace) : fieldSymmetryAction k u =
    WithLp.toLp 2 (pullbackTensorMap (leftRightMulCLM (star k.1) (star k.2.1)) (InfinitesimalGaugeAlgebra.adjointAction k.2.2) u.fst, bifundamentalDoubletFirstRep.positiveAction k u.snd) := rfl

theorem sum_symbol_fieldSymmetryAction_eq_negativeAction (k : SpinGaugeMonoid 2 2) (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (Ψ : MatterSpace) (u : FieldSpace) :
    ∑ j, bifundamentalDoubletFirstRep.symbol j (bifundamentalDoubletFirstRep.infinitesimalAction ((fieldSymmetryAction k u).fst j) (bifundamentalDoubletFirstRep.positiveAction k Ψ)) =
      bifundamentalDoubletFirstRep.negativeAction k (∑ j, bifundamentalDoubletFirstRep.symbol j (bifundamentalDoubletFirstRep.infinitesimalAction (u.fst j) Ψ)) := by
  have hz := (Fact.out : PrincipalSymbolEquivariance).zerothOrderDeformation_equivariant firstRepCouplings Ψ u.fst u.snd bifundamentalDoubletFirstRep_isValid hk
  have := congrArg (fun w => w.snd) hz
  simpa [QuaternionicRepresentation.zerothOrderDeformation, fieldSymmetryAction_apply] using this

theorem sum_leftRightMulCLM_smul_symbol_positiveAction (k : SpinGaugeMonoid 2 2) (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (l : Fin 4) (φ : MatterSpace) :
    ∑ i, leftRightMulCLM (star k.1) (star k.2.1) (EuclideanSpace.single i 1) l • bifundamentalDoubletFirstRep.symbol i (bifundamentalDoubletFirstRep.positiveAction k φ) =
      bifundamentalDoubletFirstRep.negativeAction k (bifundamentalDoubletFirstRep.symbol l φ) := by
  have hspin := ((Fact.out : PrincipalSymbolEquivariance).symbol_equivariant bifundamentalDoubletFirstRep_isValid hk).1
  have := congrArg (fun L => L (WithLp.toLp 2 (Pi.single l φ) : CotangentTensor MatterSpace)) hspin
  simp only [ContinuousLinearMap.comp_apply, principalSymbol_apply, cotangentTensorMap_apply] at this
  have h1 : ∀ i : Fin 4, ∑ x_1, (leftRightMulCLM (star k.1) (star k.2.1) (EuclideanSpace.single i 1)).ofLp x_1 •
      bifundamentalDoubletFirstRep.positiveAction k (Pi.single (M := fun _ : Fin 4 => MatterSpace) l φ x_1) =
      (leftRightMulCLM (star k.1) (star k.2.1) (EuclideanSpace.single i 1)).ofLp l • bifundamentalDoubletFirstRep.positiveAction k φ := by
    intro i
    rw [Finset.sum_eq_single l]
    · simp
    · intro b _ hb; simp [Pi.single_apply, hb]
    · simp
  have h2 : ∑ x, bifundamentalDoubletFirstRep.symbol x (Pi.single (M := fun _ : Fin 4 => MatterSpace) l φ x) = bifundamentalDoubletFirstRep.symbol l φ := by
    rw [Finset.sum_eq_single l]
    · simp
    · intro b _ hb; simp [Pi.single_apply, hb]
    · simp
  simp only [h1, h2, map_smul] at this
  exact this

theorem matterCurrent_fieldSymmetryAction (k : SpinGaugeMonoid 2 2) (hk : k ∈ unitary (SpinGaugeMonoid 2 2))
    (hO : ∀ w, ‖leftRightMulCLM (star k.1) (star k.2.1) w‖ = ‖w‖) (Ψ : MatterSpace) (u : FieldSpace) :
    matterCurrent (bifundamentalDoubletFirstRep.positiveAction k Ψ) (fieldSymmetryAction k u) = pullbackTensorMap (leftRightMulCLM (star k.1) (star k.2.1)) 1 (matterCurrent Ψ u) := by
  have hM : ∀ w, ‖bifundamentalDoubletFirstRep.negativeAction k w‖ = ‖w‖ := ((Fact.out : FieldEquationTransitionCovariance).norm_action_of_mem_unitary bifundamentalDoubletFirstRep_isValid hk).2.1
  have hY : ∀ i, matterCurrent (bifundamentalDoubletFirstRep.positiveAction k Ψ) (fieldSymmetryAction k u) i =
      ⟪bifundamentalDoubletFirstRep.symbol i (bifundamentalDoubletFirstRep.positiveAction k u.snd), bifundamentalDoubletFirstRep.negativeAction k (∑ j, bifundamentalDoubletFirstRep.symbol j (bifundamentalDoubletFirstRep.infinitesimalAction (u.fst j) Ψ))⟫ := by
    intro i
    rw [← sum_symbol_fieldSymmetryAction_eq_negativeAction k hk]
    simp [matterCurrent, fieldSymmetryAction_apply]
  have hc : ∀ l, matterCurrent Ψ u l = ⟪bifundamentalDoubletFirstRep.symbol l u.snd, ∑ j, bifundamentalDoubletFirstRep.symbol j (bifundamentalDoubletFirstRep.infinitesimalAction (u.fst j) Ψ)⟫ := by
    intro l; simp [matterCurrent]
  have hOY : leftRightMulCLM (star k.1) (star k.2.1) (matterCurrent (bifundamentalDoubletFirstRep.positiveAction k Ψ) (fieldSymmetryAction k u)) = matterCurrent Ψ u := by
    set Y := matterCurrent (bifundamentalDoubletFirstRep.positiveAction k Ψ) (fieldSymmetryAction k u) with hYdef
    have hexp : Y = ∑ i, Y i • EuclideanSpace.single i (1 : ℝ) := by
      ext j; simp [Pi.single_apply]
    ext l
    rw [hexp, map_sum]
    simp only [map_smul, PiLp.add_apply]
    rw [hc l, ← inner_map_map_of_norm_eq _ hM, ← sum_leftRightMulCLM_smul_symbol_positiveAction k hk l u.snd, sum_inner]
    simp only [inner_smul_left]
    simp [hY, mul_comm]
  ext i
  rw [cotangentTensorMap_apply, ← hOY]
  have h := inner_map_map_of_norm_eq _ hO (EuclideanSpace.single i 1) (matterCurrent (bifundamentalDoubletFirstRep.positiveAction k Ψ) (fieldSymmetryAction k u))
  rw [EuclideanSpace.inner_single_left] at h
  simp only [map_one, one_mul] at h
  rw [← h, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [RCLike.inner_apply]
  ring

theorem perturbation_apply_of_cutoff_eq_one (n : RepresentationSpace → RankTwoGaugeAlgebra) (e : Frame) (f ρ lam : RealFourSpace → ℝ) (x : RealFourSpace) (hx : ρ x = 1) :
    equationRhs n e f ρ lam x = equationRhs n e f (fun _ => 1) lam x := by
  funext w
  simp [equationRhs, curvatureEquationRhs, chiralEquationRhs, hx]

theorem divergence_congr_of_eventuallyEq {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (e : Frame) (Γ : Connection W)
    {w w' : RealFourSpace → CotangentTensor W} {x : RealFourSpace} (h : w =ᶠ[𝓝 x] w') : divergence e Γ w x = divergence e Γ w' x := by
  simp only [divergence, covariantDeriv, covariantDerivAlong, Frame.directionalDeriv, h.fderiv_eq, h.eq_of_nhds]

theorem contDiffOn_smul_of_eq_zero_on_open {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {U V Z : Set RealFourSpace}
    (hV : IsOpen V) (hZ : IsOpen Z) (hU : U ⊆ V ∪ Z) {g : RealFourSpace → ℝ} {h : RealFourSpace → W}
    (hg : ContDiffOn ℝ ∞ g U) (hg0 : ∀ x ∈ Z, g x = 0) (hh : ContDiffOn ℝ ∞ h V) :
    ContDiffOn ℝ ∞ (fun x => g x • h x) U := by
  refine contDiffOn_of_locally_contDiffOn fun x hx => ?_
  rcases hU hx with hxV | hxZ
  · exact ⟨V, hV, hxV, (hg.mono inter_subset_left).smul (hh.mono inter_subset_right)⟩
  · refine ⟨Z, hZ, hxZ, (contDiffOn_const (c := (0 : W))).congr fun y hy => ?_⟩
    simp [hg0 y hy.2]

theorem continuousOn_smul_of_eq_zero_on_open {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {U V Z : Set RealFourSpace}
    (hV : IsOpen V) (hZ : IsOpen Z) (hU : U ⊆ V ∪ Z) {g : RealFourSpace → ℝ} {h : RealFourSpace → W}
    (hg : ContinuousOn g U) (hg0 : ∀ x ∈ Z, g x = 0) (hh : ContinuousOn h V) :
    ContinuousOn (fun x => g x • h x) U := by
  refine continuousOn_of_locally_continuousOn fun x hx => ?_
  rcases hU hx with hxV | hxZ
  · exact ⟨V, hV, hxV, (hg.mono inter_subset_left).smul (hh.mono inter_subset_right)⟩
  · refine ⟨Z, hZ, hxZ, (continuousOn_const (c := (0 : W))).congr fun y hy => ?_⟩
    simp [hg0 y hy.2]

theorem contDiffOn_toLp_prod {U : Set RealFourSpace} {A : RealFourSpace → CotangentTensor GaugeAlgebra} {Φ : RealFourSpace → MatterSpace} (hA : ContDiffOn ℝ ∞ A U)
    (hΦ : ContDiffOn ℝ ∞ Φ U) : ContDiffOn ℝ ∞ (fun x => (WithLp.toLp 2 (A x, Φ x) : FieldSpace)) U :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (CotangentTensor GaugeAlgebra) MatterSpace).symm.contDiff.comp_contDiffOn (hA.prodMk hΦ)

theorem equationSymmetryAction_gauge_apply (g : GaugeAmbientAlgebra 2 2) (y : EquationSpace) :
    equationSymmetryAction (1, 1, g) y = WithLp.toLp 2 (selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction g) y.fst, bifundamentalDoubletFirstRep.groupAction g y.snd) := by
  simp [equationSymmetryAction, orthogonalSumProd, QuaternionicRepresentation.negativeAction, bifundamentalDoubletFirstRep_isValid.quaternionMul_one]

end LocalizedCurrentCoercivity
end MonopoleEquations
