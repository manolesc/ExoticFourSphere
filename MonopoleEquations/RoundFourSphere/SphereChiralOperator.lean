import MonopoleEquations.RoundFourSphere.SphereChiralOperatorElliptic
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace SphereChiralOperator

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}

theorem quaternionMul_mul_groupAction_apply_star (hP : P.IsQuaternionicUnitary) {h : ℍ} {g : GaugeAmbientAlgebra r s} (hh : h * star h = 1) (hg : g * star g = 1)
    (w : V) : (P.quaternionMul h * P.groupAction g) ((P.quaternionMul (star h) * P.groupAction (star g)) w) = w := by
  have e1 := congrArg (fun L : V →L[ℝ] V => L (P.groupAction (star g) w)) (hP.groupAction_commute_quaternionMul g (star h))
  simp only [ContinuousLinearMap.mul_apply] at e1 ⊢
  rw [e1, ← ContinuousLinearMap.mul_apply (P.groupAction g), ← hP.groupAction_mul, hg, hP.groupAction_one,
    ← ContinuousLinearMap.mul_apply (P.quaternionMul h), ← hP.quaternionMul_mul, hh, hP.quaternionMul_one]
  rfl

theorem norm_quaternionMul_mul_groupAction_apply (hP : P.IsQuaternionicUnitary) {h : ℍ} {g : GaugeAmbientAlgebra r s} (hh : star h * h = 1) (hg : star g * g = 1)
    (w : V) : ‖(P.quaternionMul h * P.groupAction g) w‖ = ‖w‖ := by
  have h1 : ∀ y : V, ⟪P.quaternionMul h y, P.quaternionMul h y⟫ = ⟪y, y⟫ := fun y => by
    rw [hP.inner_quaternionMul_left, ← ContinuousLinearMap.mul_apply, ← hP.quaternionMul_mul, hh, hP.quaternionMul_one]; rfl
  have h2 : ⟪P.groupAction g w, P.groupAction g w⟫ = ⟪w, w⟫ := by
    rw [hP.inner_groupAction_left, ← ContinuousLinearMap.mul_apply, ← hP.groupAction_mul, hg, hP.groupAction_one]; rfl
  have h3 : ⟪(P.quaternionMul h * P.groupAction g) w, (P.quaternionMul h * P.groupAction g) w⟫ = ⟪w, w⟫ := by
    rw [ContinuousLinearMap.mul_apply, h1, h2]
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h3
  nlinarith [norm_nonneg ((P.quaternionMul h * P.groupAction g) w), norm_nonneg w]

theorem unitary_components {k : SpinGaugeMonoid r s} (hk : k ∈ unitary (SpinGaugeMonoid r s)) :
    star k.1 * k.1 = 1 ∧ k.1 * star k.1 = 1 ∧ star k.2.1 * k.2.1 = 1 ∧ k.2.1 * star k.2.1 = 1 ∧
      star k.2.2 * k.2.2 = 1 ∧ k.2.2 * star k.2.2 = 1 := by
  have a : star k * k = 1 := hk.1
  have b : k * star k = 1 := hk.2
  exact ⟨congrArg (fun p : SpinGaugeMonoid r s => p.1) a, congrArg (fun p : SpinGaugeMonoid r s => p.1) b,
    congrArg (fun p : SpinGaugeMonoid r s => p.2.1) a, congrArg (fun p : SpinGaugeMonoid r s => p.2.1) b,
    congrArg (fun p : SpinGaugeMonoid r s => p.2.2) a, congrArg (fun p : SpinGaugeMonoid r s => p.2.2) b⟩

theorem negativeAction_unitary_of_mem_unitary (hP : P.IsQuaternionicUnitary) {k : SpinGaugeMonoid r s} (hk : k ∈ unitary (SpinGaugeMonoid r s)) :
    (∀ w, ‖P.negativeAction k w‖ = ‖w‖) ∧ ∀ w, P.negativeAction k (P.negativeAction (star k) w) = w := by
  obtain ⟨-, -, h1, h2, h3, h4⟩ := unitary_components hk
  exact ⟨fun w => norm_quaternionMul_mul_groupAction_apply hP h1 h3 w, fun w => quaternionMul_mul_groupAction_apply_star hP h2 h4 w⟩

theorem positiveAction_unitary_of_mem_unitary (hP : P.IsQuaternionicUnitary) {k : SpinGaugeMonoid r s} (hk : k ∈ unitary (SpinGaugeMonoid r s)) :
    (∀ w, ‖P.positiveAction k w‖ = ‖w‖) ∧ ∀ w, P.positiveAction k (P.positiveAction (star k) w) = w := by
  obtain ⟨h1, h2, -, -, h3, h4⟩ := unitary_components hk
  exact ⟨fun w => norm_quaternionMul_mul_groupAction_apply hP h1 h3 w, fun w => quaternionMul_mul_groupAction_apply_star hP h2 h4 w⟩

def quaternionStarCLM : ℍ →L[ℝ] ℍ := LinearMap.toContinuousLinearMap
  { toFun := star, map_add' := star_add, map_smul' := fun c p => by ext <;> simp }

def ambientAlgebraStarCLM (r s : ℕ) : GaugeAmbientAlgebra r s →L[ℝ] GaugeAmbientAlgebra r s := LinearMap.toContinuousLinearMap
  { toFun := star, map_add' := star_add
    map_smul' := fun c g => Prod.ext (funext fun i => by ext <;> simp) (funext fun j => by
      apply Complex.ext <;> simp) }

theorem contDiffOn_negativeAction_star (hP : P.IsQuaternionicUnitary) {k : RealFourSpace → SpinGaugeMonoid r s} (hk : ContDiffOn ℝ ∞ k {0}ᶜ) :
    ContDiffOn ℝ ∞ (fun y => P.negativeAction (star (k y))) {0}ᶜ := by
  have h1 : ContDiffOn ℝ ∞ (fun y => (P.quaternionMul ∘L quaternionStarCLM) (k y).2.1) {0}ᶜ :=
    (P.quaternionMul ∘L quaternionStarCLM).contDiff.comp_contDiffOn
      (contDiff_fst.comp_contDiffOn (contDiff_snd.comp_contDiffOn hk))
  have h2 : ContDiffOn ℝ ∞ (fun y => P.groupAction (ambientAlgebraStarCLM r s (k y).2.2)) {0}ᶜ :=
    hP.contDiff_groupAction.comp_contDiffOn ((ambientAlgebraStarCLM r s).contDiff.comp_contDiffOn
      (contDiff_snd.comp_contDiffOn (contDiff_snd.comp_contDiffOn hk)))
  exact h1.clm_comp h2

theorem contDiffOn_positiveAction_star (hP : P.IsQuaternionicUnitary) {k : RealFourSpace → SpinGaugeMonoid r s} (hk : ContDiffOn ℝ ∞ k {0}ᶜ) :
    ContDiffOn ℝ ∞ (fun y => P.positiveAction (star (k y))) {0}ᶜ := by
  have h1 : ContDiffOn ℝ ∞ (fun y => (P.quaternionMul ∘L quaternionStarCLM) (k y).1) {0}ᶜ :=
    (P.quaternionMul ∘L quaternionStarCLM).contDiff.comp_contDiffOn (contDiff_fst.comp_contDiffOn hk)
  have h2 : ContDiffOn ℝ ∞ (fun y => P.groupAction (ambientAlgebraStarCLM r s (k y).2.2)) {0}ᶜ :=
    hP.contDiff_groupAction.comp_contDiffOn ((ambientAlgebraStarCLM r s).contDiff.comp_contDiffOn
      (contDiff_snd.comp_contDiffOn (contDiff_snd.comp_contDiffOn hk)))
  exact h1.clm_comp h2

section
variable [FiniteDimensional ℝ V] (ρ ρ' : RealFourSpace → V →L[ℝ] V)

theorem isWeightedSection_zero_rpow_smul (hW : WeightedSectionCalculus) (h1 : ContDiffOn ℝ ∞ ρ' {0}ᶜ)
    (h2 : ∀ y, y ≠ 0 → (∀ w, ‖ρ y w‖ = ‖w‖) ∧ ∀ w, ρ y (ρ' y w) = w) (n : ℕ) (q : ℝ)
    (hq : (n : ℝ) / 2 = q) {u u1 : RealFourSpace → V} (h : IsWeightedSection n ρ u u1) :
    IsWeightedSection 0 ρ (fun y => roundConformalFactor y ^ q • u y) (fun w => roundConformalFactor w ^ q • u1 w) := by
  have := ((hW V ρ ρ' n h1 h2).1 u u1 h).2.2.2.1
  rwa [hq] at this

theorem isWeightedSection_rpow_neg_smul (hW : WeightedSectionCalculus) (h1 : ContDiffOn ℝ ∞ ρ' {0}ᶜ)
    (h2 : ∀ y, y ≠ 0 → (∀ w, ‖ρ y w‖ = ‖w‖) ∧ ∀ w, ρ y (ρ' y w) = w) (n : ℕ) (q : ℝ)
    (hq : (n : ℝ) / 2 = q) {u u1 : RealFourSpace → V} (h : IsWeightedSection 0 ρ u u1) :
    IsWeightedSection n ρ (fun y => roundConformalFactor y ^ (-q) • u y) (fun w => roundConformalFactor w ^ (-q) • u1 w) := by
  have := (hW V ρ ρ' n h1 h2).2.1 u u1 h
  rwa [hq] at this

end

theorem roundConformalFactor_pos (y : RealFourSpace) : 0 < roundConformalFactor y := by unfold roundConformalFactor; positivity

theorem rpow_smul_rpow_neg_smul (G : RealFourSpace → V) (q : ℝ) :
    (fun y => roundConformalFactor y ^ q • (roundConformalFactor y ^ (-q) • G y)) = G := by
  funext y
  rw [smul_smul, ← Real.rpow_add (roundConformalFactor_pos y), add_neg_cancel, Real.rpow_zero, one_smul]

theorem rpow_neg_smul_rpow_smul (G : RealFourSpace → V) (q : ℝ) :
    (fun y => roundConformalFactor y ^ (-q) • (roundConformalFactor y ^ q • G y)) = G := by
  funext y
  rw [smul_smul, ← Real.rpow_add (roundConformalFactor_pos y), neg_add_cancel, Real.rpow_zero, one_smul]

theorem isContinuous_inner_smoothSections {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {W : Type}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] {κ : TransitionCocycle 𝒜 W} (hκ : κ.IsOrthogonalCocycle) (u w : κ.smoothSections) :
    𝒜.IsContinuous fun a x => ⟪u.1 a x, w.1 a x⟫ := by
  have hu : κ.IsSmoothSection u.1 := u.2.1
  have hw : κ.IsSmoothSection w.1 := w.2.1
  refine ⟨fun a b x hx => ?_, fun a => ?_⟩
  · show ⟪u.1 a x, w.1 a x⟫ = ⟪u.1 b (𝒜.transition a b x), w.1 b (𝒜.transition a b x)⟫
    rw [hu.2 a b x hx, hw.2 a b x hx]
    let L : W →ₗᵢ[ℝ] W := { toLinearMap := (κ a b x : W →ₗ[ℝ] W), norm_map' := hκ.norm_apply_eq a b x hx }
    exact L.inner_map_map _ _
  · exact (hu.1 a).continuousOn.inner (hw.1 a).continuousOn

theorem flat_smoothOn_univ : Frame.flat.IsSmoothOn univ :=
  ⟨isOpen_univ, contDiffOn_const, fun _ _ => ⟨ContinuousLinearEquiv.refl ℝ RealFourSpace, rfl⟩⟩

theorem contDiffOn_roundConformalFactor : ContDiffOn ℝ ∞ roundConformalFactor univ :=
  ((contDiff_const.add (contDiff_norm_sq ℝ)).div_const 2).contDiffOn

end SphereChiralOperator

open SphereChiralOperator in
theorem chiralOperator_range_isCompl_ker_on_sphere [Fact ExistsCompactInversionChartManifold] [Fact ClutchedBundleFlatCorrespondence] [Fact WeightedSectionCalculus] [Fact ChiralOperatorConformalCovariance] [Fact GaugeConformalChange]
    [Fact LocalOperatorsExist] [Fact ExistsCoordinateScale] [Fact FirstOrderSymmetricIsElliptic] [Fact EllipticRangeKernelDecomposition] [Fact IntegrationByPartsIdentities] [Fact HasSmoothOperations] [Fact HasEquivariantBundleMaps]
    [Fact HasAssociatedBundleCocycles] [Fact GaugeConnectionIdentities] : ChiralOperatorSolvableOrthogonalToKernel := by
  intro r s V _ _ _ P τ hP v hv
  obtain ⟨X, _, _, _, _, _, _, _, ⟨T⟩⟩ := @Fact.out ExistsCompactInversionChartManifold _
  obtain ⟨⟨S⟩, -, hU, hS⟩ := (@Fact.out ClutchedBundleFlatCorrespondence _) r s V P τ hP X T v hv
  obtain ⟨hpot, hM, hPs, -, -, hint, -⟩ := hS S
  have hBA := (@Fact.out HasAssociatedBundleCocycles _) (B := S.bundle) S.bundle.negativeActionCocycle hP
  have hκM : S.bundle.negativeActionCocycle.IsOrthogonalCocycle := hBA.negativeActionCocycle_isOrthogonalCocycle
  have hκP : S.bundle.positiveActionCocycle.IsOrthogonalCocycle := hBA.positiveActionCocycle_isOrthogonalCocycle
  obtain ⟨D, Dadj, σ, σ', hDf, hDsf, -, hσL2, -, hσ'L2, -, -, hadj, -, -, -, -, -, -, hfin', hcompl, -⟩ :=
    exists_chiralOperator_elliptic_decomposition hP S.metric (hpot v hv rfl)
  have hWC := (@Fact.out ChiralOperatorConformalCovariance _) r s V P τ hP v hv
  have hW := (@Fact.out WeightedSectionCalculus _)
  have hCG := (@Fact.out GaugeConformalChange _)
  have hρM1 := contDiffOn_negativeAction_star hP hWC.1.1
  have hρnegNorm : ∀ y, y ≠ 0 → (∀ w, ‖P.negativeAction (clutchingTransition v.clutchingMap y) w‖ = ‖w‖) ∧
      ∀ w, P.negativeAction (clutchingTransition v.clutchingMap y) (P.negativeAction (star (clutchingTransition v.clutchingMap y)) w) = w := fun y hy => negativeAction_unitary_of_mem_unitary hP (hWC.1.2 y hy)
  have hρP1 := contDiffOn_positiveAction_star hP hWC.1.1
  have hρposNorm : ∀ y, y ≠ 0 → (∀ w, ‖P.positiveAction (clutchingTransition v.clutchingMap y) w‖ = ‖w‖) ∧
      ∀ w, P.positiveAction (clutchingTransition v.clutchingMap y) (P.positiveAction (star (clutchingTransition v.clutchingMap y)) w) = w := fun y hy => positiveAction_unitary_of_mem_unitary hP (hWC.1.2 y hy)
  have hD0 : ∀ u y, (D u).1 T.originChartIndex y = P.chiralOperator Frame.stereographicSphere (v.roundPotentials 0) (u.1 T.originChartIndex) y := fun u y => by
    rw [hDf u T.originChartIndex y (by rw [hU]; trivial), S.frame_eq_stereographicSphere]
  have hDadj : ∀ u y, (Dadj u).1 T.originChartIndex y = P.chiralOperatorAdjoint Frame.stereographicSphere (v.roundPotentials 0) (u.1 T.originChartIndex) y := fun u y => by
    rw [hDsf u T.originChartIndex y (by rw [hU]; trivial), S.frame_eq_stereographicSphere]
  have hconf : ∀ (G : RealFourSpace → V) y, DifferentiableAt ℝ G y →
      P.chiralOperator Frame.stereographicSphere (v.roundPotentials 0) (fun y => roundConformalFactor y ^ (3 / 2 : ℝ) • G y) y =
        roundConformalFactor y ^ (5 / 2 : ℝ) • P.chiralOperator Frame.flat v.potential G y ∧
      P.chiralOperatorAdjoint Frame.stereographicSphere (v.roundPotentials 0) (fun y => roundConformalFactor y ^ (3 / 2 : ℝ) • G y) y =
        roundConformalFactor y ^ (5 / 2 : ℝ) • P.chiralOperatorAdjoint Frame.flat v.potential G y := fun G y hG =>
    hCG.chiralOperator_conformalRescale (e := Frame.flat) (U := univ) (φ := roundConformalFactor) (A := v.potential) (Φ := G) hP flat_smoothOn_univ contDiffOn_roundConformalFactor
      (fun x _ => roundConformalFactor_pos x) y (mem_univ y) hG
  have hzero : ∀ w : S.bundle.positiveActionCocycle.smoothSections, (∀ y, w.1 T.originChartIndex y = 0) → w = 0 := fun w hw0 => by
    apply σ.eq_zero_of_inner_self_eq_zero
    rw [hσL2, (hint _ (isContinuous_inner_smoothSections hκP w w)).2]
    simp [hw0]
  have hkerZ : ∀ z : S.bundle.negativeActionCocycle.smoothSections, Dadj z = 0 →
      (fun y => roundConformalFactor y ^ (-(3 / 2 : ℝ)) • z.1 T.originChartIndex y) ∈ v.chiralAdjointKernel P := by
    intro z hz
    have hw := isWeightedSection_rpow_neg_smul _ _ hW hρM1 hρnegNorm 3 (3 / 2) (by norm_num) ((hM z.1).1 z.2)
    refine ⟨⟨_, hw⟩, fun y => ?_⟩
    have h1 := (hconf _ y ((hw.contDiff.differentiable (by simp)) y)).2
    beta_reduce at h1
    rw [rpow_smul_rpow_neg_smul (z.1 T.originChartIndex) (3 / 2), ← hDadj, hz] at h1
    have h2 : roundConformalFactor y ^ (5 / 2 : ℝ) • P.chiralOperatorAdjoint Frame.flat v.potential (fun y => roundConformalFactor y ^ (-(3 / 2 : ℝ)) • z.1 T.originChartIndex y) y
        = 0 := by rw [← h1]; rfl
    exact (smul_eq_zero.1 h2).resolve_left (Real.rpow_pos_of_pos (roundConformalFactor_pos y) _).ne'
  refine ⟨?_, ?_⟩
  · have := hfin'
    let L : LinearMap.ker Dadj →ₗ[ℝ] (RealFourSpace → V) :=
      { toFun := fun z y => roundConformalFactor y ^ (-(3 / 2 : ℝ)) • z.1.1 T.originChartIndex y
        map_add' := fun z w => by
          funext y
          show roundConformalFactor y ^ (-(3 / 2 : ℝ)) • (z.1.1 T.originChartIndex y + w.1.1 T.originChartIndex y) =
            roundConformalFactor y ^ (-(3 / 2 : ℝ)) • z.1.1 T.originChartIndex y + roundConformalFactor y ^ (-(3 / 2 : ℝ)) • w.1.1 T.originChartIndex y
          exact smul_add _ _ _
        map_smul' := fun c z => by
          funext y
          show roundConformalFactor y ^ (-(3 / 2 : ℝ)) • (c • z.1.1 T.originChartIndex y) = c • (roundConformalFactor y ^ (-(3 / 2 : ℝ)) • z.1.1 T.originChartIndex y)
          exact smul_comm _ _ _ }
    have hle : Submodule.span ℝ (v.chiralAdjointKernel P) ≤ LinearMap.range L := by
      rw [Submodule.span_le]
      rintro ψ ⟨⟨ψ1, hψ⟩, hz⟩
      have hu := isWeightedSection_zero_rpow_smul _ _ hW hρM1 hρnegNorm 3 (3 / 2) (by norm_num) hψ
      let u : S.bundle.negativeActionCocycle.smoothSections := ⟨![fun y => roundConformalFactor y ^ (3 / 2 : ℝ) • ψ y, fun w => roundConformalFactor w ^ (3 / 2 : ℝ) • ψ1 w],
        (hM _).2 hu⟩
      have hDu : Dadj u = 0 := hzero _ fun y => by
        rw [hDadj]
        exact (hconf ψ y ((hψ.contDiff.differentiable (by simp)) y)).2.trans (by rw [hz y, smul_zero])
      refine ⟨⟨u, hDu⟩, ?_⟩
      show (fun y => roundConformalFactor y ^ (-(3 / 2 : ℝ)) • (roundConformalFactor y ^ (3 / 2 : ℝ) • ψ y)) = ψ
      exact rpow_neg_smul_rpow_smul ψ (3 / 2)
    exact Submodule.finiteDimensional_of_le hle
  · rintro f ⟨f1, hf⟩ horth
    have hF := isWeightedSection_zero_rpow_smul _ _ hW hρM1 hρnegNorm 5 (5 / 2) (by norm_num) hf
    let F : S.bundle.negativeActionCocycle.smoothSections := ⟨![fun y => roundConformalFactor y ^ (5 / 2 : ℝ) • f y, fun w => roundConformalFactor w ^ (5 / 2 : ℝ) • f1 w],
      (hM _).2 hF⟩
    have hmem : F ∈ LinearMap.range D ⊔ LinearMap.ker Dadj := by rw [hcompl.sup_eq_top]; trivial
    obtain ⟨y', ⟨χ, rfl⟩, z, hz, hsum⟩ := Submodule.mem_sup.1 hmem
    rw [LinearMap.mem_ker] at hz
    have key : ∀ y, roundConformalFactor y ^ (-(3 / 2 : ℝ)) = roundConformalFactor y ^ (5 / 2 : ℝ) * (roundConformalFactor y ^ 4)⁻¹ := fun y => by
      rw [show (-(3 / 2 : ℝ)) = 5 / 2 - ((4 : ℕ) : ℝ) by norm_num, Real.rpow_sub (roundConformalFactor_pos y),
        Real.rpow_natCast, div_eq_mul_inv]
    have hz0 : z = 0 := by
      apply σ'.eq_zero_of_inner_self_eq_zero
      have e1 : z = F - D χ := eq_sub_of_add_eq' hsum
      have e2 : σ'.innerForm 0 (D χ) z = 0 := by rw [hadj, hz, map_zero]
      have e3 : σ'.innerForm 0 F z = 0 := by
        rw [hσ'L2, (hint _ (isContinuous_inner_smoothSections hκM F z)).2]
        refine Eq.trans ?_ (horth _ (hkerZ z hz))
        congr 1
        funext y
        show ⟪roundConformalFactor y ^ (5 / 2 : ℝ) • f y, z.1 T.originChartIndex y⟫ * (roundConformalFactor y ^ 4)⁻¹ =
          ⟪f y, roundConformalFactor y ^ (-(3 / 2 : ℝ)) • z.1 T.originChartIndex y⟫
        rw [real_inner_smul_left, real_inner_smul_right, key y]
        ring
      calc σ'.innerForm 0 z z = σ'.innerForm 0 (F - D χ) z := by rw [← e1]
        _ = 0 := by rw [LinearMap.map_sub₂, e2, e3, sub_zero]
    rw [hz0, add_zero] at hsum
    have hχ := isWeightedSection_rpow_neg_smul _ _ hW hρP1 hρposNorm 3 (3 / 2) (by norm_num) ((hPs χ.1).1 χ.2)
    refine ⟨_, ⟨_, hχ⟩, fun y => ?_⟩
    have h1 := (hconf _ y ((hχ.contDiff.differentiable (by simp)) y)).1
    beta_reduce at h1
    rw [rpow_smul_rpow_neg_smul (χ.1 T.originChartIndex) (3 / 2), ← hD0, hsum] at h1
    have h2 : roundConformalFactor y ^ (5 / 2 : ℝ) • P.chiralOperator Frame.flat v.potential
        (fun y => roundConformalFactor y ^ (-(3 / 2 : ℝ)) • χ.1 T.originChartIndex y) y = roundConformalFactor y ^ (5 / 2 : ℝ) • f y := h1.symm
    exact smul_right_injective V (Real.rpow_pos_of_pos (roundConformalFactor_pos y) _).ne' h2

instance instFactChiralOperatorSolvableOrthogonalToKernel
    [Fact ExistsCompactInversionChartManifold] [Fact ClutchedBundleFlatCorrespondence] [Fact WeightedSectionCalculus] [Fact ChiralOperatorConformalCovariance] [Fact GaugeConformalChange]
    [Fact LocalOperatorsExist] [Fact ExistsCoordinateScale] [Fact FirstOrderSymmetricIsElliptic] [Fact EllipticRangeKernelDecomposition] [Fact IntegrationByPartsIdentities] [Fact HasSmoothOperations] [Fact HasEquivariantBundleMaps]
    [Fact HasAssociatedBundleCocycles] [Fact GaugeConnectionIdentities] : Fact ChiralOperatorSolvableOrthogonalToKernel := ⟨chiralOperator_range_isCompl_ker_on_sphere⟩

end MonopoleEquations
