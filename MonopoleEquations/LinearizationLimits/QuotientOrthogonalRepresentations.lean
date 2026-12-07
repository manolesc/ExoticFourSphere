import MonopoleEquations.LinearizationLimits.QuaternionAdjointAction
open scoped Quaternion RealInnerProductSpace ContDiff Topology Manifold
noncomputable section
namespace MonopoleEquations
namespace QuotientOrthogonalRepresentation
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}

theorem adjoint_trivial_and_sign_of_mem_kernel (hP : P.IsQuaternionicUnitary) (hC : TransitionGroupoidLaws) {z : SpinGaugeMonoid r s} (hz : P.IsIneffectiveCentral z) :
    InfinitesimalGaugeAlgebra.adjointAction z.2.2 = 1 ∧ (z.1 = 1 ∨ z.1 = -1) ∧ leftRightMulCLM (star z.1) (star z.2.1) = leftRightMulCLM 1 1 := by
  have h := hC.transition_eq_of_isIneffectiveCentral (e := Frame.flat) (ψ := id) (ψ' := id) (k := fun _ => (1 : SpinGaugeMonoid r s))
    (k' := fun _ => z) (x := 0) hP hz (Filter.Eventually.of_forall fun _ => (mul_one z).symm) rfl
  refine ⟨?_, ?_, ?_⟩
  · have h5 := h.2.2.2.2.1
    simp only [SpinGaugeMonoid.gaugePart, Prod.snd_one] at h5
    rw [h5]; exact adjointAction_one
  · simpa using h.2.2.2.2.2.1
  · have h4 := h.2.2.2.1
    simpa [SpinGaugeMonoid.frameChange] using h4

theorem isQuotientOrthogonalRep_positiveAction (hP : P.IsQuaternionicUnitary) (hT : FieldEquationTransitionCovariance) (hC : TransitionGroupoidLaws) : IsQuotientOrthogonalRep P P.positiveAction where
  contDiff := by
    show ContDiff ℝ ∞ (fun k : SpinGaugeMonoid r s => P.quaternionMul k.1 * P.groupAction k.2.2)
    exact (P.quaternionMul.contDiff.comp contDiff_fst).mul (hP.contDiff_groupAction.comp (contDiff_snd.comp contDiff_snd))
  map_one := (hC.action_mul hP).1
  map_mul k _ k' _ := ((hC.action_mul hP).2.2 k k').1
  norm_map k hk := (hT.norm_action_of_mem_unitary hP hk).1
  eq_one_of_isIneffectiveCentral _ hz := hz.2.2.2.1

theorem isQuotientOrthogonalRep_negativeAction (hP : P.IsQuaternionicUnitary) (hT : FieldEquationTransitionCovariance) (hC : TransitionGroupoidLaws) : IsQuotientOrthogonalRep P P.negativeAction where
  contDiff := by
    show ContDiff ℝ ∞ (fun k : SpinGaugeMonoid r s => P.quaternionMul k.2.1 * P.groupAction k.2.2)
    exact (P.quaternionMul.contDiff.comp (contDiff_fst.comp contDiff_snd)).mul
      (hP.contDiff_groupAction.comp (contDiff_snd.comp contDiff_snd))
  map_one := (hC.action_mul hP).2.1
  map_mul k _ k' _ := ((hC.action_mul hP).2.2 k k').2
  norm_map k hk := (hT.norm_action_of_mem_unitary hP hk).2.1
  eq_one_of_isIneffectiveCentral _ hz := hz.2.2.2.2

theorem isQuotientOrthogonalRep_gaugeAdjointAction (hP : P.IsQuaternionicUnitary) (hT : FieldEquationTransitionCovariance) (hC : TransitionGroupoidLaws) : IsQuotientOrthogonalRep P (gaugeAdjointAction (r := r) (s := s)) where
  contDiff := contDiff_adjointAction.comp (contDiff_snd.comp contDiff_snd)
  map_one := adjointAction_one
  map_mul k _ k' _ := adjointAction_mul k.2.2 k'.2.2
  norm_map k hk := (hT.norm_action_of_mem_unitary hP hk).2.2.1
  eq_one_of_isIneffectiveCentral _ hz := (adjoint_trivial_and_sign_of_mem_kernel hP hC hz).1

theorem isQuotientOrthogonalRep_selfDualTensorAction (hP : P.IsQuaternionicUnitary) (hT : FieldEquationTransitionCovariance) (hC : TransitionGroupoidLaws) : IsQuotientOrthogonalRep P (selfDualTensorAction (r := r) (s := s)) where
  contDiff := contDiff_selfDualTensorMap contDiff_fst (contDiff_adjointAction.comp (contDiff_snd.comp contDiff_snd))
  map_one := by
    show selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction 1) = 1
    rw [adjointAction_one]; exact (hT.selfDualTensorMap_comp (W := InfinitesimalGaugeAlgebra r s) (W' := InfinitesimalGaugeAlgebra r s) (W'' := InfinitesimalGaugeAlgebra r s) 1 1 1 1).2.1
  map_mul k _ k' _ := by
    show selfDualTensorMap (k.1 * k'.1) (InfinitesimalGaugeAlgebra.adjointAction (k.2.2 * k'.2.2)) =
      selfDualTensorMap k.1 (InfinitesimalGaugeAlgebra.adjointAction k.2.2) ∘L selfDualTensorMap k'.1 (InfinitesimalGaugeAlgebra.adjointAction k'.2.2)
    rw [(hT.selfDualTensorMap_comp k.1 k'.1 (InfinitesimalGaugeAlgebra.adjointAction k.2.2) (InfinitesimalGaugeAlgebra.adjointAction k'.2.2)).1, adjointAction_mul]; rfl
  norm_map k hk w := by
    have hn := hT.norm_action_of_mem_unitary hP hk
    exact (hT.selfDualTensorMap_comp (W := InfinitesimalGaugeAlgebra r s) k.1 1 (InfinitesimalGaugeAlgebra.adjointAction k.2.2) 1).2.2.2 hn.2.2.2.1 hn.2.2.1 w
  eq_one_of_isIneffectiveCentral z hz := by
    obtain ⟨h1, h2, -⟩ := adjoint_trivial_and_sign_of_mem_kernel hP hC hz
    show selfDualTensorMap z.1 (InfinitesimalGaugeAlgebra.adjointAction z.2.2) = 1
    have e := hT.selfDualTensorMap_comp (W := InfinitesimalGaugeAlgebra r s) (W' := InfinitesimalGaugeAlgebra r s) (W'' := InfinitesimalGaugeAlgebra r s) 1 1 (1 : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s) 1
    rw [h1]; rcases h2 with h2 | h2 <;> rw [h2]
    · exact e.2.1
    · rw [e.2.2.1]; exact e.2.1

theorem isQuotientOrthogonalRep_cotangentTensorAction (hP : P.IsQuaternionicUnitary) (hT : FieldEquationTransitionCovariance) (hC : TransitionGroupoidLaws) (hA : LeftRightMulIsDoubleCover) (hI : LocalIsometryNaturality) :
    IsQuotientOrthogonalRep P (cotangentTensorAction (r := r) (s := s)) where
  contDiff := by
    have h1 : ContDiff ℝ ∞ (fun k : SpinGaugeMonoid r s => star k.1) := quaternionStarCLM.contDiff.comp contDiff_fst
    have h2 : ContDiff ℝ ∞ (fun k : SpinGaugeMonoid r s => star k.2.1) :=
      quaternionStarCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)
    exact contDiff_cotangentTensorMap (contDiff_leftRightMulCLM h1 h2) (contDiff_adjointAction.comp (contDiff_snd.comp contDiff_snd))
  map_one := by
    show pullbackTensorMap (leftRightMulCLM (star 1) (star 1)) (InfinitesimalGaugeAlgebra.adjointAction 1) = 1
    rw [star_one, hA.2.1, adjointAction_one]; exact cotangentTensorMap_one_one
  map_mul k _ k' _ := by
    show pullbackTensorMap (leftRightMulCLM (star (k.1 * k'.1)) (star (k.2.1 * k'.2.1))) (InfinitesimalGaugeAlgebra.adjointAction (k.2.2 * k'.2.2)) =
      pullbackTensorMap (leftRightMulCLM (star k.1) (star k.2.1)) (InfinitesimalGaugeAlgebra.adjointAction k.2.2) ∘L
        pullbackTensorMap (leftRightMulCLM (star k'.1) (star k'.2.1)) (InfinitesimalGaugeAlgebra.adjointAction k'.2.2)
    rw [(hI.cotangentTensorMap_comp _ _ _ _).1, star_mul, star_mul, hA.1, adjointAction_mul]; rfl
  norm_map k hk w := by
    have hn := hT.norm_action_of_mem_unitary hP hk
    have hO := (hA.2.2.1 (star k.1) (star k.2.1) (by rw [norm_star]; exact hn.2.2.2.1)
      (by rw [norm_star]; exact hn.2.2.2.2.1)).1
    exact (hI.norm_cotangentTensorMap hO hn.2.2.1).1 w
  eq_one_of_isIneffectiveCentral z hz := by
    obtain ⟨h1, -, h3⟩ := adjoint_trivial_and_sign_of_mem_kernel hP hC hz
    show pullbackTensorMap (leftRightMulCLM (star z.1) (star z.2.1)) (InfinitesimalGaugeAlgebra.adjointAction z.2.2) = 1
    rw [h3, hA.2.1, h1]; exact cotangentTensorMap_one_one

theorem isQuotientOrthogonalRep_directSum {W₁ W₂ : Type} [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁] [NormedAddCommGroup W₂]
    [InnerProductSpace ℝ W₂] {ρ₁ : SpinGaugeMonoid r s → W₁ →L[ℝ] W₁} {ρ₂ : SpinGaugeMonoid r s → W₂ →L[ℝ] W₂}
    (h₁ : IsQuotientOrthogonalRep P ρ₁) (h₂ : IsQuotientOrthogonalRep P ρ₂) : IsQuotientOrthogonalRep P (fun k => blockDiagonal (ρ₁ k) (ρ₂ k)) where
  contDiff := contDiff_blockDiagonal h₁.contDiff h₂.contDiff
  map_one := by simp only [h₁.map_one, h₂.map_one, blockDiagonal_one]
  map_mul k hk k' hk' := by simp only [h₁.map_mul k hk k' hk', h₂.map_mul k hk k' hk', blockDiagonal_mul]
  norm_map k hk w := norm_blockDiagonal_apply (h₁.norm_map k hk) (h₂.norm_map k hk) w
  eq_one_of_isIneffectiveCentral z hz := by simp only [h₁.eq_one_of_isIneffectiveCentral z hz, h₂.eq_one_of_isIneffectiveCentral z hz, blockDiagonal_one]

theorem isQuotientOrthogonalRep_standard (hP : P.IsQuaternionicUnitary) (hT : FieldEquationTransitionCovariance) (hC : TransitionGroupoidLaws) (hA : LeftRightMulIsDoubleCover) (hI : LocalIsometryNaturality) :
    IsQuotientOrthogonalRep P (gaugeAdjointAction (r := r) (s := s)) ∧ IsQuotientOrthogonalRep P (selfDualTensorAction (r := r) (s := s)) ∧
    IsQuotientOrthogonalRep P (cotangentTensorAction (r := r) (s := s)) ∧ IsQuotientOrthogonalRep P P.positiveAction ∧ IsQuotientOrthogonalRep P P.negativeAction ∧ IsQuotientOrthogonalRep P P.domainFiberTangentAction ∧
    IsQuotientOrthogonalRep P P.targetFiberTangentAction ∧ IsQuotientOrthogonalRep P P.configurationFibreAction ∧ IsQuotientOrthogonalRep P P.equationFibreAction ∧ IsQuotientOrthogonalRep P P.gaugeSumNegativeAction := by
  have a := isQuotientOrthogonalRep_gaugeAdjointAction hP hT hC
  have d := isQuotientOrthogonalRep_selfDualTensorAction hP hT hC
  have t := isQuotientOrthogonalRep_cotangentTensorAction hP hT hC hA hI
  have p := isQuotientOrthogonalRep_positiveAction hP hT hC
  have m := isQuotientOrthogonalRep_negativeAction hP hT hC
  exact ⟨a, d, t, p, m, isQuotientOrthogonalRep_directSum p (isQuotientOrthogonalRep_directSum a d), isQuotientOrthogonalRep_directSum m t, isQuotientOrthogonalRep_directSum t p, isQuotientOrthogonalRep_directSum d m, isQuotientOrthogonalRep_directSum (isQuotientOrthogonalRep_directSum a d) m⟩

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
  [IsManifold (𝓡 4) ∞ X] {𝒜 : FiniteAtlas X}

theorem actionCocycle_isValid [FiniteDimensional ℝ V] (hP : P.IsQuaternionicUnitary) (hB : HasAssociatedBundleCocycles) (hAt : AtlasPropertiesHold) (B : LiftedPrincipalBundle P 𝒜)
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {ρ : SpinGaugeMonoid r s → W →L[ℝ] W}
    (hρ : IsQuotientOrthogonalRep P ρ) : (B.associatedCocycle ρ).IsOrthogonalCocycle where
  contDiffOn a b := hρ.contDiff.comp_contDiffOn (B.contDiffOn_liftedTransition a b)
  norm_apply_eq a b x hx v := hρ.norm_map _ (B.liftedTransition_mem_unitary a b x hx) v
  apply_self_eq_one a x hx := by
    obtain ⟨z, hz, hev⟩ := (hB (B := B) (TransitionCocycle.trivial 𝒜 ℝ) hP).exists_isIneffectiveCentral_liftedTransition_self a x hx
    show ρ (B.liftedTransition a a x) = 1
    rw [hev.self_of_nhds]; exact hρ.eq_one_of_isIneffectiveCentral z hz
  mul_comp_eq a b c x hx := by
    obtain ⟨z, hz, hev⟩ := B.exists_isIneffectiveCentral_mul_eq a b c x hx
    have hψ := (hAt 𝒜).transition_mem_overlap_of_mem_inter a b c x hx
    show ρ (B.liftedTransition a b x) * ρ (B.liftedTransition b c (𝒜.transition a b x)) = ρ (B.liftedTransition a c x)
    rw [← hρ.map_mul _ (B.liftedTransition_mem_unitary a b x hx.1) _ (B.liftedTransition_mem_unitary b c _ hψ), hev.self_of_nhds,
      hρ.map_mul _ hz.1 _ (B.liftedTransition_mem_unitary a c x hx.2), hρ.eq_one_of_isIneffectiveCentral z hz, one_mul]
end

end QuotientOrthogonalRepresentation

open QuotientOrthogonalRepresentation in
theorem standardRepresentationsCompatible_holds [Fact FieldEquationTransitionCovariance] [Fact TransitionGroupoidLaws] [Fact LeftRightMulIsDoubleCover] [Fact HasAssociatedBundleCocycles] [Fact AtlasPropertiesHold]
    [Fact LocalIsometryNaturality] : StandardRepresentationsCompatible := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ P 𝒜 B M hP
  have hT : FieldEquationTransitionCovariance := Fact.out
  have hC : TransitionGroupoidLaws := Fact.out
  have hAT : LeftRightMulIsDoubleCover := Fact.out
  have hB := @Fact.out HasAssociatedBundleCocycles _
  have hAt := @Fact.out AtlasPropertiesHold _
  have hI : LocalIsometryNaturality := Fact.out
  have hq1 : ∀ g : GaugeAmbientAlgebra r s, P.positiveAction (1, 1, g) = P.groupAction g := fun g => by
    show P.quaternionMul 1 * P.groupAction g = P.groupAction g; rw [hP.quaternionMul_one, one_mul]
  have hm1 : ∀ g : GaugeAmbientAlgebra r s, P.negativeAction (1, 1, g) = P.groupAction g := fun g => by
    show P.quaternionMul 1 * P.groupAction g = P.groupAction g; rw [hP.quaternionMul_one, one_mul]
  have hO1 : ∀ g : GaugeAmbientAlgebra r s, cotangentTensorAction (1, 1, g) = pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction g) := fun g => by
    show pullbackTensorMap (leftRightMulCLM (star 1) (star 1)) (InfinitesimalGaugeAlgebra.adjointAction g) = _; rw [star_one, hAT.2.1]
  refine ⟨isQuotientOrthogonalRep_standard hP hT hC hAT hI, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_,
    fun W _ _ _ ρ hρ => actionCocycle_isValid hP hB hAt B hρ⟩
  refine ⟨?_, ?_, ?_, ?_, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · funext g u
    refine orthogonalSum_ext ?_ (orthogonalSum_ext rfl rfl)
    show P.positiveAction (1, 1, g) u.fst = P.groupAction g u.fst; rw [hq1]
  · funext g u
    refine orthogonalSum_ext ?_ ?_
    · show P.negativeAction (1, 1, g) u.fst = P.groupAction g u.fst; rw [hm1]
    · show cotangentTensorAction (1, 1, g) u.snd = pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction g) u.snd; rw [hO1]
  · funext g v; show P.positiveAction (1, 1, g) v = P.groupAction g v; rw [hq1]
  · funext g v; show P.negativeAction (1, 1, g) v = P.groupAction g v; rw [hm1]
  · funext g w; show cotangentTensorAction (1, 1, g) w = pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction g) w; rw [hO1]
  · funext g u
    refine orthogonalSum_ext ?_ ?_
    · show cotangentTensorAction (1, 1, g) u.fst = pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction g) u.fst; rw [hO1]
    · show P.positiveAction (1, 1, g) u.snd = P.groupAction g u.snd; rw [hq1]
  · funext g u
    refine orthogonalSum_ext rfl ?_
    show P.negativeAction (1, 1, g) u.snd = P.groupAction g u.snd; rw [hm1]
  · funext g u
    refine orthogonalSum_ext (orthogonalSum_ext rfl rfl) ?_
    show P.negativeAction (1, 1, g) u.snd = P.groupAction g u.snd; rw [hm1]

instance instFactTransitionRepresentativeExists
    [Fact FieldEquationTransitionCovariance] [Fact TransitionGroupoidLaws] [Fact LeftRightMulIsDoubleCover] [Fact HasAssociatedBundleCocycles] [Fact AtlasPropertiesHold] [Fact LocalIsometryNaturality] :
    Fact StandardRepresentationsCompatible := ⟨standardRepresentationsCompatible_holds⟩

end MonopoleEquations
