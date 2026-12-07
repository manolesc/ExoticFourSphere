import MonopoleEquations.ConnectionsAndCurvature.AssociatedBundleStructure
import MonopoleEquations.ConnectionsAndCurvature.TransitionCovarianceAndDeformation
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
import MonopoleEquations.ConnectionsAndCurvature.FrameDirectionalDerivative
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
noncomputable section
namespace MonopoleEquations
namespace AssociatedBundleCocycles
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {r s : ℕ} {V : Type}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem adjointAction_eq_one_and_sign_of_isIneffectiveCentral [Fact TransitionGroupoidLaws] (h : P.IsQuaternionicUnitary) {z : SpinGaugeMonoid r s} (hz : P.IsIneffectiveCentral z) :
    InfinitesimalGaugeAlgebra.adjointAction z.2.2 = 1 ∧ (z.1 = 1 ∨ z.1 = -1) ∧ (z.2.1 = 1 ∨ z.2.1 = -1) := by
  obtain ⟨-, -, -, -, hAd, h1, h2⟩ := (Fact.out : TransitionGroupoidLaws).transition_eq_of_isIneffectiveCentral (e := Frame.flat) (ψ := id) (ψ' := id)
    (k := fun _ => (1 : SpinGaugeMonoid r s)) (k' := fun _ => z) (x := 0) h hz
    (Filter.Eventually.of_forall fun _ => (mul_one z).symm) rfl
  refine ⟨?_, ?_, ?_⟩
  · simpa [SpinGaugeMonoid.gaugePart, InfinitesimalGaugeAlgebra.adjointAction_one] using hAd
  · simpa using h1
  · simpa using h2

theorem liftedTransition_cocycle_up_to_kernel [Fact TransitionGroupoidLaws] (h : P.IsQuaternionicUnitary) (B : LiftedPrincipalBundle P 𝒜) (a b c : Fin 𝒜.numCharts) (x : RealFourSpace)
    (hx : x ∈ 𝒜.overlap a b ∩ 𝒜.overlap a c) :
    P.positiveAction (B.liftedTransition a b x * B.liftedTransition b c (𝒜.transition a b x)) = P.positiveAction (B.liftedTransition a c x) ∧
    P.negativeAction (B.liftedTransition a b x * B.liftedTransition b c (𝒜.transition a b x)) = P.negativeAction (B.liftedTransition a c x) ∧
    InfinitesimalGaugeAlgebra.adjointAction ((B.liftedTransition a b x * B.liftedTransition b c (𝒜.transition a b x)).2.2) = InfinitesimalGaugeAlgebra.adjointAction (B.liftedTransition a c x).2.2 ∧
    ((B.liftedTransition a b x * B.liftedTransition b c (𝒜.transition a b x)).1 = (B.liftedTransition a c x).1 ∨
      (B.liftedTransition a b x * B.liftedTransition b c (𝒜.transition a b x)).1 = -(B.liftedTransition a c x).1) ∧
    ((B.liftedTransition a b x * B.liftedTransition b c (𝒜.transition a b x)).2.1 = (B.liftedTransition a c x).2.1 ∨
      (B.liftedTransition a b x * B.liftedTransition b c (𝒜.transition a b x)).2.1 = -(B.liftedTransition a c x).2.1) := by
  obtain ⟨z, hz, hev⟩ := B.exists_isIneffectiveCentral_mul_eq a b c x hx
  obtain ⟨-, hP, hM, -, hAd, h1, h2⟩ := (Fact.out : TransitionGroupoidLaws).transition_eq_of_isIneffectiveCentral (e := Frame.flat) (ψ := id) (ψ' := id)
    (k := B.liftedTransition a c) (k' := fun y => B.liftedTransition a b y * B.liftedTransition b c (𝒜.transition a b y)) (x := x) h hz hev rfl
  exact ⟨hP, hM, hAd, h1, h2⟩

theorem exists_isIneffectiveCentral_liftedTransition_self_eventuallyEq [Fact AtlasPropertiesHold] [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X]
    (B : LiftedPrincipalBundle P 𝒜) (a : Fin 𝒜.numCharts) (x : RealFourSpace) (hx : x ∈ 𝒜.chartTarget a) :
    ∃ z, P.IsIneffectiveCentral z ∧ ∀ᶠ y in 𝓝 x, B.liftedTransition a a y = z := by
  have hA : 𝒜.IsAdmissible := (Fact.out (p := AtlasPropertiesHold)) 𝒜
  have hx' : x ∈ 𝒜.overlap a a := by rw [hA.overlap_self]; exact hx
  obtain ⟨z, hz, hev⟩ := B.exists_isIneffectiveCentral_mul_eq a a a x ⟨hx', hx'⟩
  refine ⟨z, hz, ?_⟩
  filter_upwards [hev, (hA.isOpen_chartTarget a).mem_nhds hx] with y hy hyU
  have hyo : y ∈ 𝒜.overlap a a := by rw [hA.overlap_self]; exact hyU
  rw [hA.transition_self a y hyU] at hy
  have hu := B.liftedTransition_mem_unitary a a y hyo
  have := congrArg (· * star (B.liftedTransition a a y)) hy
  simpa [mul_assoc, Unitary.mul_star_self_of_mem hu] using this

theorem contDiffOn_actions_of_contDiffOn (h : P.IsQuaternionicUnitary) {U : Set RealFourSpace} {k : RealFourSpace → SpinGaugeMonoid r s} (hk : ContDiffOn ℝ ∞ k U) :
    ContDiffOn ℝ ∞ (fun x => P.positiveAction (k x)) U ∧ ContDiffOn ℝ ∞ (fun x => P.negativeAction (k x)) U ∧
    ContDiffOn ℝ ∞ (fun x => InfinitesimalGaugeAlgebra.adjointAction (k x).2.2) U := by
  have h1 : ContDiffOn ℝ ∞ (fun x => (k x).1) U := contDiff_fst.comp_contDiffOn hk
  have h2 : ContDiffOn ℝ ∞ (fun x => (k x).2.1) U :=
    contDiff_fst.comp_contDiffOn (contDiff_snd.comp_contDiffOn hk)
  have h3' : ContDiffOn ℝ ∞ (fun x => (k x).2.2) U :=
    contDiff_snd.comp_contDiffOn (contDiff_snd.comp_contDiffOn hk)
  have h3 : ContDiffOn ℝ ∞ (fun x => P.groupAction (k x).2.2) U := h.contDiff_groupAction.comp_contDiffOn h3'
  refine ⟨?_, ?_, InfinitesimalGaugeAlgebra.contDiff_adjointAction.comp_contDiffOn h3'⟩
  · exact ((P.quaternionMul.contDiff.comp_contDiffOn h1).clm_comp h3 :
      ContDiffOn ℝ ∞ (fun x => (P.quaternionMul (k x).1).comp (P.groupAction (k x).2.2)) U)
  · exact ((P.quaternionMul.contDiff.comp_contDiffOn h2).clm_comp h3 :
      ContDiffOn ℝ ∞ (fun x => (P.quaternionMul (k x).2.1).comp (P.groupAction (k x).2.2)) U)

theorem imCoords_eq_inner (p : ℍ) (a : Fin 3) : imCoords p a = ⟪imaginaryUnits a, p⟫ := by
  fin_cases a <;> simp [imCoords, imaginaryUnits, Quaternion.inner_def]

def quaternionStarCLM : ℍ →L[ℝ] ℍ := LinearMap.toContinuousLinearMap
  { toFun := star
    map_add' := star_add
    map_smul' := fun c p => by ext <;> simp }

theorem contDiffOn_selfDualTensorMap {U : Set RealFourSpace} {p : RealFourSpace → ℍ} {κ : RealFourSpace → (W →L[ℝ] W)}
    (hp : ContDiffOn ℝ ∞ p U) (hκ : ContDiffOn ℝ ∞ κ U) :
    ContDiffOn ℝ ∞ (fun x => selfDualTensorMap (p x) (κ x)) U := by
  unfold selfDualTensorMap
  apply contDiffOn_piLpCLM
  intro a
  apply ContDiffOn.sum
  intro b _
  have hs : ContDiffOn ℝ ∞ (fun x => star (p x)) U :=
    quaternionStarCLM.contDiff.comp_contDiffOn hp
  have : ContDiffOn ℝ ∞ (fun x => p x * imaginaryUnits b * star (p x)) U :=
    (hp.mul contDiffOn_const).mul hs
  have ha : ContDiffOn ℝ ∞ (fun x => conjImMatrix (p x) a b) U := by
    simp only [conjImMatrix, imCoords_eq_inner]
    exact contDiffOn_const.inner ℝ this
  exact ha.smul (hκ.clm_comp contDiffOn_const)

variable [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X]

theorem isOrthogonalCocycle_positiveActionCocycle [Fact AtlasPropertiesHold] [Fact TransitionGroupoidLaws] [Fact FieldEquationTransitionCovariance] (h : P.IsQuaternionicUnitary) (B : LiftedPrincipalBundle P 𝒜) :
    B.positiveActionCocycle.IsOrthogonalCocycle where
  contDiffOn a b := (contDiffOn_actions_of_contDiffOn h (B.contDiffOn_liftedTransition a b)).1
  norm_apply_eq a b x hx v := ((Fact.out (p := FieldEquationTransitionCovariance)).norm_action_of_mem_unitary h (B.liftedTransition_mem_unitary a b x hx)).1 v
  apply_self_eq_one a x hx := by
    obtain ⟨z, hz, hev⟩ := exists_isIneffectiveCentral_liftedTransition_self_eventuallyEq B a x hx
    show P.positiveAction (B.liftedTransition a a x) = 1
    rw [hev.self_of_nhds]; exact hz.2.2.2.1
  mul_comp_eq a b c x hx := by
    show P.positiveAction (B.liftedTransition a b x) * P.positiveAction (B.liftedTransition b c (𝒜.transition a b x)) = P.positiveAction (B.liftedTransition a c x)
    rw [← (((Fact.out (p := TransitionGroupoidLaws)).action_mul h).2.2 _ _).1]
    exact (liftedTransition_cocycle_up_to_kernel h B a b c x hx).1

theorem isOrthogonalCocycle_negativeActionCocycle [Fact AtlasPropertiesHold] [Fact TransitionGroupoidLaws] [Fact FieldEquationTransitionCovariance] (h : P.IsQuaternionicUnitary) (B : LiftedPrincipalBundle P 𝒜) :
    B.negativeActionCocycle.IsOrthogonalCocycle where
  contDiffOn a b := (contDiffOn_actions_of_contDiffOn h (B.contDiffOn_liftedTransition a b)).2.1
  norm_apply_eq a b x hx v := ((Fact.out (p := FieldEquationTransitionCovariance)).norm_action_of_mem_unitary h (B.liftedTransition_mem_unitary a b x hx)).2.1 v
  apply_self_eq_one a x hx := by
    obtain ⟨z, hz, hev⟩ := exists_isIneffectiveCentral_liftedTransition_self_eventuallyEq B a x hx
    show P.negativeAction (B.liftedTransition a a x) = 1
    rw [hev.self_of_nhds]; exact hz.2.2.2.2
  mul_comp_eq a b c x hx := by
    show P.negativeAction (B.liftedTransition a b x) * P.negativeAction (B.liftedTransition b c (𝒜.transition a b x)) = P.negativeAction (B.liftedTransition a c x)
    rw [← (((Fact.out (p := TransitionGroupoidLaws)).action_mul h).2.2 _ _).2]
    exact (liftedTransition_cocycle_up_to_kernel h B a b c x hx).2.1

theorem isOrthogonalCocycle_adjointCocycle [Fact AtlasPropertiesHold] [Fact TransitionGroupoidLaws] [Fact FieldEquationTransitionCovariance] (h : P.IsQuaternionicUnitary) (B : LiftedPrincipalBundle P 𝒜) :
    B.adjointCocycle.IsOrthogonalCocycle where
  contDiffOn a b := (contDiffOn_actions_of_contDiffOn h (B.contDiffOn_liftedTransition a b)).2.2
  norm_apply_eq a b x hx v := ((Fact.out (p := FieldEquationTransitionCovariance)).norm_action_of_mem_unitary h (B.liftedTransition_mem_unitary a b x hx)).2.2.1 v
  apply_self_eq_one a x hx := by
    obtain ⟨z, hz, hev⟩ := exists_isIneffectiveCentral_liftedTransition_self_eventuallyEq B a x hx
    show InfinitesimalGaugeAlgebra.adjointAction (B.liftedTransition a a x).2.2 = 1
    rw [hev.self_of_nhds]; exact (adjointAction_eq_one_and_sign_of_isIneffectiveCentral h hz).1
  mul_comp_eq a b c x hx := by
    show InfinitesimalGaugeAlgebra.adjointAction (B.liftedTransition a b x).2.2 * InfinitesimalGaugeAlgebra.adjointAction (B.liftedTransition b c (𝒜.transition a b x)).2.2 = InfinitesimalGaugeAlgebra.adjointAction (B.liftedTransition a c x).2.2
    rw [← InfinitesimalGaugeAlgebra.adjointAction_mul]
    exact (liftedTransition_cocycle_up_to_kernel h B a b c x hx).2.2.1

theorem isOrthogonalCocycle_selfDualTensorMap [Fact AtlasPropertiesHold] [Fact TransitionGroupoidLaws] [Fact FieldEquationTransitionCovariance] (h : P.IsQuaternionicUnitary) (B : LiftedPrincipalBundle P 𝒜)
    {κ : TransitionCocycle 𝒜 W} (hκ : κ.IsOrthogonalCocycle) (π : SpinGaugeMonoid r s → ℍ) (hπ : π = Prod.fst ∨ π = fun k => k.2.1) :
    TransitionCocycle.IsOrthogonalCocycle (fun a b x => selfDualTensorMap (π (B.liftedTransition a b x)) (κ a b x)) where
  contDiffOn a b := by
    refine contDiffOn_selfDualTensorMap ?_ (hκ.contDiffOn a b)
    rcases hπ with rfl | rfl
    · exact contDiff_fst.comp_contDiffOn (B.contDiffOn_liftedTransition a b)
    · exact contDiff_fst.comp_contDiffOn (contDiff_snd.comp_contDiffOn (B.contDiffOn_liftedTransition a b))
  norm_apply_eq a b x hx v := by
    have hn := (Fact.out (p := FieldEquationTransitionCovariance)).norm_action_of_mem_unitary h (B.liftedTransition_mem_unitary a b x hx) (P := P)
    have hp : ‖π (B.liftedTransition a b x)‖ = 1 := by rcases hπ with rfl | rfl; exacts [hn.2.2.2.1, hn.2.2.2.2.1]
    exact ((Fact.out (p := FieldEquationTransitionCovariance)).selfDualTensorMap_comp (π (B.liftedTransition a b x)) 1 (κ a b x) (1 : W →L[ℝ] W)).2.2.2 hp
      (hκ.norm_apply_eq a b x hx) v
  apply_self_eq_one a x hx := by
    have hE := (Fact.out (p := FieldEquationTransitionCovariance)).selfDualTensorMap_comp (1 : ℍ) 1 (1 : W →L[ℝ] W) (1 : W →L[ℝ] W)
    obtain ⟨z, hz, hev⟩ := exists_isIneffectiveCentral_liftedTransition_self_eventuallyEq B a x hx
    show selfDualTensorMap (π (B.liftedTransition a a x)) (κ a a x) = 1
    rw [hev.self_of_nhds, hκ.apply_self_eq_one a x hx]
    have hz1 : π z = 1 ∨ π z = -1 := by
      rcases hπ with rfl | rfl; exacts [(adjointAction_eq_one_and_sign_of_isIneffectiveCentral h hz).2.1, (adjointAction_eq_one_and_sign_of_isIneffectiveCentral h hz).2.2]
    rcases hz1 with e | e <;> rw [e]
    · exact hE.2.1
    · rw [hE.2.2.1]; exact hE.2.1
  mul_comp_eq a b c x hx := by
    have hE := (Fact.out (p := FieldEquationTransitionCovariance)).selfDualTensorMap_comp (π (B.liftedTransition a b x)) (π (B.liftedTransition b c (𝒜.transition a b x)))
      (κ a b x) (κ b c (𝒜.transition a b x))
    show selfDualTensorMap (π (B.liftedTransition a b x)) (κ a b x) * selfDualTensorMap (π (B.liftedTransition b c (𝒜.transition a b x))) (κ b c (𝒜.transition a b x)) =
      selfDualTensorMap (π (B.liftedTransition a c x)) (κ a c x)
    rw [ContinuousLinearMap.mul_def, hE.1, ← ContinuousLinearMap.mul_def, hκ.mul_comp_eq a b c x hx]
    have hc := liftedTransition_cocycle_up_to_kernel h B a b c x hx
    have h1 : π (B.liftedTransition a b x) * π (B.liftedTransition b c (𝒜.transition a b x)) = π (B.liftedTransition a c x) ∨
        π (B.liftedTransition a b x) * π (B.liftedTransition b c (𝒜.transition a b x)) = -π (B.liftedTransition a c x) := by
      rcases hπ with rfl | rfl; exacts [hc.2.2.2.1, hc.2.2.2.2]
    rcases h1 with e | e <;> rw [e]
    exact ((Fact.out (p := FieldEquationTransitionCovariance)).selfDualTensorMap_comp (π (B.liftedTransition a c x)) 1 (κ a c x) (1 : W →L[ℝ] W)).2.2.1

end AssociatedBundleCocycles

theorem hasAssociatedBundleCocycles_of_atlas_transitions [Fact AtlasPropertiesHold] [Fact TransitionGroupoidLaws] [Fact FieldEquationTransitionCovariance] : HasAssociatedBundleCocycles := by
  intro X _ _ _ _ _ r s V _ _ _ P 𝒜 B W _ _ _ κ h
  exact ⟨fun a x hx => AssociatedBundleCocycles.exists_isIneffectiveCentral_liftedTransition_self_eventuallyEq B a x hx, AssociatedBundleCocycles.isOrthogonalCocycle_positiveActionCocycle h B, AssociatedBundleCocycles.isOrthogonalCocycle_negativeActionCocycle h B,
    AssociatedBundleCocycles.isOrthogonalCocycle_adjointCocycle h B, fun hκ => AssociatedBundleCocycles.isOrthogonalCocycle_selfDualTensorMap h B hκ Prod.fst (Or.inl rfl),
    fun hκ => AssociatedBundleCocycles.isOrthogonalCocycle_selfDualTensorMap h B hκ (fun k => k.2.1) (Or.inr rfl)⟩

instance instFactHasAssociatedBundleCocycles [Fact AtlasPropertiesHold] [Fact TransitionGroupoidLaws]
    [Fact FieldEquationTransitionCovariance] : Fact HasAssociatedBundleCocycles := ⟨hasAssociatedBundleCocycles_of_atlas_transitions⟩

end MonopoleEquations
