import MonopoleEquations.RoundFourSphere.WeightedSectionStatements
import MonopoleEquations.ConnectionsAndCurvature.GeometricHypothesisInstances
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace UnitaryClutchingAction

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}

local instance instStarModuleRealQuaternion : StarModule ℝ ℍ := ⟨fun c a => by ext <;> simp⟩

theorem exists_orthonormal_span_eq_top_of_posDef {M : Type} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M] (B : M → M → ℝ)
    (hadd : ∀ a b c, B (a + b) c = B a c + B b c) (hsmul : ∀ (t : ℝ) a b, B (t • a) b = t * B a b)
    (hsymm : ∀ a b, B a b = B b a) (hpos : ∀ a, a ≠ 0 → 0 < B a a) :
    ∃ (m : ℕ) (o : Fin m → M), (∀ i j, B (o i) (o j) = if i = j then 1 else 0) ∧
      Submodule.span ℝ (range o) = ⊤ := by
  have h0 : B 0 0 = 0 := by simpa using hsmul 0 0 0
  let c : InnerProductSpace.Core ℝ M :=
    { inner := fun a b => B b a
      conj_inner_symm := fun a b => by simpa using hsymm a b
      re_inner_nonneg := fun a => by
        by_cases h : a = 0
        · subst h; simp [h0]
        · simpa using (hpos a h).le
      add_left := fun a b c => by
        show B c (a + b) = B c a + B c b
        rw [hsymm c, hsymm c, hsymm c, hadd]
      smul_left := fun a b t => by
        show B b (t • a) = _
        rw [hsymm, hsmul, hsymm a]; simp
      definite := fun a h => by
        by_contra hne
        exact (hpos a hne).ne' h }
  letI : NormedAddCommGroup M := c.toNormedAddCommGroup
  letI : InnerProductSpace ℝ M := InnerProductSpace.ofCore c.toCore
  let b := stdOrthonormalBasis ℝ M
  refine ⟨_, fun i => b i, fun i j => ?_, ?_⟩
  · have := orthonormal_iff_ite.1 b.orthonormal j i
    have e : ⟪b j, b i⟫ = B (b i) (b j) := rfl
    rw [← e, this]
    simp only [eq_comm]
  · have := b.toBasis.span_eq
    simpa using this

theorem norm_toQuaternion (y : RealFourSpace) : ‖toQuaternion y‖ = ‖y‖ := (Fact.out : ConstantCurvatureModels).toQuaternion_ofQuaternion.2.2.1 y

theorem contDiff_toQuaternion : ContDiff ℝ ∞ toQuaternion := (Fact.out : ConstantCurvatureModels).toQuaternion_ofQuaternion.2.2.2.2.1

theorem star_mul_self_and_mul_star_eq_one_of_norm_eq_one {p : ℍ} (h : ‖p‖ = 1) : star p * p = 1 ∧ p * star p = 1 := by
  have e : Quaternion.normSq p = 1 := by rw [Quaternion.normSq_eq_norm_mul_self, h]; simp
  constructor
  · rw [Quaternion.star_mul_self, e]; simp
  · rw [Quaternion.self_mul_star, e]; simp

theorem clutchingTransition_mem_unitary {g : RealFourSpace → GaugeAmbientAlgebra r s} (hg : IsClutchingMap g) {y : RealFourSpace} (hy : y ≠ 0) :
    clutchingTransition g y ∈ unitary (SpinGaugeMonoid r s) := by
  have n0 : ‖y‖⁻¹ * ‖y‖ = 1 := inv_mul_cancel₀ (norm_ne_zero_iff.2 hy)
  have n1 : ‖‖y‖⁻¹ • toQuaternion y‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, norm_toQuaternion, n0]
  have n2 : ‖‖y‖⁻¹ • star (toQuaternion y)‖ = 1 := by
    rw [norm_smul, norm_star, norm_inv, norm_norm, norm_toQuaternion, n0]
  have h1 := star_mul_self_and_mul_star_eq_one_of_norm_eq_one n1
  have h2 := star_mul_self_and_mul_star_eq_one_of_norm_eq_one n2
  have h3 := hg.2 y hy
  refine Unitary.mem_iff.2 ⟨?_, ?_⟩
  · exact Prod.ext h1.1 (Prod.ext h2.1 (Unitary.star_mul_self_of_mem h3))
  · exact Prod.ext h1.2 (Prod.ext h2.2 (Unitary.mul_star_self_of_mem h3))

theorem contDiffOn_clutchingTransition {g : RealFourSpace → GaugeAmbientAlgebra r s} (hg : IsClutchingMap g) : ContDiffOn ℝ ∞ (clutchingTransition g) {0}ᶜ := by
  have hn : ContDiffOn ℝ ∞ (fun y : RealFourSpace => ‖y‖⁻¹) {0}ᶜ := fun y hy =>
    ((contDiffAt_norm ℝ hy).inv (norm_ne_zero_iff.2 hy)).contDiffWithinAt
  have hq : ContDiffOn ℝ ∞ toQuaternion ({0}ᶜ : Set RealFourSpace) := contDiff_toQuaternion.contDiffOn
  have hs : ContDiffOn ℝ ∞ (fun y : RealFourSpace => star (toQuaternion y)) {0}ᶜ :=
    (starL' ℝ : ℍ ≃L[ℝ] ℍ).contDiff.comp_contDiffOn hq
  exact (hn.smul hq).prodMk ((hn.smul hs).prodMk hg.1)

theorem quaternionMul_groupAction_mul_star_apply (hP : P.IsQuaternionicUnitary) {h : ℍ} {g : GaugeAmbientAlgebra r s} (hh : h * star h = 1) (hg : g * star g = 1)
    (w : V) : (P.quaternionMul h * P.groupAction g) ((P.quaternionMul (star h) * P.groupAction (star g)) w) = w := by
  have e1 := congrArg (fun L : V →L[ℝ] V => L (P.groupAction (star g) w)) (hP.groupAction_commute_quaternionMul g (star h))
  simp only [ContinuousLinearMap.mul_apply] at e1 ⊢
  rw [e1, ← ContinuousLinearMap.mul_apply (P.groupAction g), ← hP.groupAction_mul, hg, hP.groupAction_one,
    ← ContinuousLinearMap.mul_apply (P.quaternionMul h), ← hP.quaternionMul_mul, hh, hP.quaternionMul_one]
  rfl

theorem norm_quaternionMul_groupAction_apply (hP : P.IsQuaternionicUnitary) {h : ℍ} {g : GaugeAmbientAlgebra r s} (hh : star h * h = 1) (hg : star g * g = 1)
    (w : V) : ‖(P.quaternionMul h * P.groupAction g) w‖ = ‖w‖ := by
  have h1 : ∀ y : V, ⟪P.quaternionMul h y, P.quaternionMul h y⟫ = ⟪y, y⟫ := fun y => by
    rw [hP.inner_quaternionMul_left, ← ContinuousLinearMap.mul_apply, ← hP.quaternionMul_mul, hh, hP.quaternionMul_one]; rfl
  have h2 : ⟪P.groupAction g w, P.groupAction g w⟫ = ⟪w, w⟫ := by
    rw [hP.inner_groupAction_left, ← ContinuousLinearMap.mul_apply, ← hP.groupAction_mul, hg, hP.groupAction_one]; rfl
  have h3 : ⟪(P.quaternionMul h * P.groupAction g) w, (P.quaternionMul h * P.groupAction g) w⟫ = ⟪w, w⟫ := by
    rw [ContinuousLinearMap.mul_apply, h1, h2]
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h3
  nlinarith [norm_nonneg ((P.quaternionMul h * P.groupAction g) w), norm_nonneg w]

theorem negativeAction_norm_and_star_apply_of_mem_unitary (hP : P.IsQuaternionicUnitary) {k : SpinGaugeMonoid r s} (hk : k ∈ unitary (SpinGaugeMonoid r s)) :
    (∀ w, ‖P.negativeAction k w‖ = ‖w‖) ∧ ∀ w, P.negativeAction k (P.negativeAction (star k) w) = w := by
  have a := Unitary.star_mul_self_of_mem hk
  have b := Unitary.mul_star_self_of_mem hk
  exact ⟨fun w => norm_quaternionMul_groupAction_apply hP (congrArg (fun p : SpinGaugeMonoid r s => p.2.1) a)
      (congrArg (fun p : SpinGaugeMonoid r s => p.2.2) a) w,
    fun w => quaternionMul_groupAction_mul_star_apply hP (congrArg (fun p : SpinGaugeMonoid r s => p.2.1) b)
      (congrArg (fun p : SpinGaugeMonoid r s => p.2.2) b) w⟩

theorem contDiffOn_negativeAction_star (hP : P.IsQuaternionicUnitary) {k : RealFourSpace → SpinGaugeMonoid r s} (hk : ContDiffOn ℝ ∞ k {0}ᶜ) :
    ContDiffOn ℝ ∞ (fun y => P.negativeAction (star (k y))) {0}ᶜ := by
  have hs : ContDiffOn ℝ ∞ (fun y => star (k y)) {0}ᶜ :=
    (starL' ℝ : SpinGaugeMonoid r s ≃L[ℝ] SpinGaugeMonoid r s).contDiff.comp_contDiffOn hk
  have h1 : ContDiffOn ℝ ∞ (fun y => P.quaternionMul (star (k y)).2.1) {0}ᶜ :=
    P.quaternionMul.contDiff.comp_contDiffOn (contDiff_fst.comp_contDiffOn (contDiff_snd.comp_contDiffOn hs))
  have h2 : ContDiffOn ℝ ∞ (fun y => P.groupAction (star (k y)).2.2) {0}ᶜ :=
    hP.contDiff_groupAction.comp_contDiffOn (contDiff_snd.comp_contDiffOn (contDiff_snd.comp_contDiffOn hs))
  exact h1.clm_comp h2

theorem chiralOperatorAdjoint_add (e : Frame) (A : GaugePotential r s) {u w : RealFourSpace → V} {x : RealFourSpace}
    (hu : DifferentiableAt ℝ u x) (hw : DifferentiableAt ℝ w x) :
    P.chiralOperatorAdjoint e A (u + w) x = P.chiralOperatorAdjoint e A u x + P.chiralOperatorAdjoint e A w x := by
  simp only [QuaternionicRepresentation.chiralOperatorAdjoint, Pi.neg_apply, covariantFirstOrderOperator, covariantDerivAlong, Frame.directionalDeriv, fderiv_add hu hw,
    ContinuousLinearMap.add_apply, Pi.add_apply, map_add, ← Finset.sum_add_distrib, ← neg_add]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  abel

theorem chiralOperatorAdjoint_smul (e : Frame) (A : GaugePotential r s) (c : ℝ) {u : RealFourSpace → V} {x : RealFourSpace}
    (hu : DifferentiableAt ℝ u x) : P.chiralOperatorAdjoint e A (c • u) x = c • P.chiralOperatorAdjoint e A u x := by
  simp only [QuaternionicRepresentation.chiralOperatorAdjoint, Pi.neg_apply, covariantFirstOrderOperator, covariantDerivAlong, Frame.directionalDeriv, fderiv_const_smul hu,
    ContinuousLinearMap.smul_apply, Pi.smul_apply, map_smul, Finset.smul_sum, smul_neg]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← smul_add, map_smul]

section
variable [FiniteDimensional ℝ V]

theorem isWeightedSection_decay_and_add_smul (hW : WeightedSectionCalculus) (hP : P.IsQuaternionicUnitary) {v : TwoChartConnection r s} (hv : v.IsSmoothAntiSelfDual) {u u1 : RealFourSpace → V}
    (h : IsWeightedSection 3 (fun y => P.negativeAction (clutchingTransition v.clutchingMap y)) u u1) :
    (∃ C, ∀ y, ‖u y‖ ^ 2 ≤ C * (1 + ‖y‖ ^ 2)⁻¹ ^ 3) ∧
      ∀ (c : ℝ) u' u1', IsWeightedSection 3 (fun y => P.negativeAction (clutchingTransition v.clutchingMap y)) u' u1' →
        IsWeightedSection 3 (fun y => P.negativeAction (clutchingTransition v.clutchingMap y)) (u + c • u') (u1 + c • u1') := by
  have := (hW V (fun y => P.negativeAction (clutchingTransition v.clutchingMap y)) (fun y => P.negativeAction (star (clutchingTransition v.clutchingMap y))) 3
    (contDiffOn_negativeAction_star hP (contDiffOn_clutchingTransition hv.isClutchingMap))
    (fun y hy => negativeAction_norm_and_star_apply_of_mem_unitary hP (clutchingTransition_mem_unitary hv.isClutchingMap hy))).1 u u1 h
  exact ⟨this.1, this.2.2.2.2⟩

theorem isWeightedSection_zero (ρ : RealFourSpace → V →L[ℝ] V) : IsWeightedSection 3 ρ (0 : RealFourSpace → V) 0 :=
  ⟨contDiff_const, contDiff_const, fun y _ => by simp⟩

def chiralAdjointKernelSubmodule (hW : WeightedSectionCalculus) (hP : P.IsQuaternionicUnitary) {v : TwoChartConnection r s} (hv : v.IsSmoothAntiSelfDual) : Submodule ℝ (RealFourSpace → V) where
  carrier := v.chiralAdjointKernel P
  add_mem' := by
    rintro a b ⟨⟨a1, ha⟩, ha0⟩ ⟨⟨b1, hb⟩, hb0⟩
    refine ⟨⟨a1 + b1, ?_⟩, fun y => ?_⟩
    · simpa using (isWeightedSection_decay_and_add_smul hW hP hv ha).2 1 b b1 hb
    · rw [chiralOperatorAdjoint_add _ _ (ha.contDiff.differentiable (by simp) y) (hb.contDiff.differentiable (by simp) y),
        ha0, hb0, add_zero]
  zero_mem' := by
    refine ⟨⟨0, isWeightedSection_zero _⟩, fun y => ?_⟩
    have := chiralOperatorAdjoint_smul (P := P) Frame.flat v.potential 0 (u := (0 : RealFourSpace → V)) (x := y)
      (differentiableAt_const _)
    simpa using this
  smul_mem' := by
    rintro c a ⟨⟨a1, ha⟩, ha0⟩
    refine ⟨⟨c • a1, ?_⟩, fun y => ?_⟩
    · simpa using (isWeightedSection_decay_and_add_smul hW hP hv (isWeightedSection_zero _)).2 c a a1 ha
    · rw [chiralOperatorAdjoint_smul _ _ _ (ha.contDiff.differentiable (by simp) y), ha0, smul_zero]

end

theorem integrable_inner_of_sq_integrable {u w : RealFourSpace → V} (hu : Continuous u) (hw : Continuous w)
    (iu : Integrable fun y => ‖u y‖ ^ 2) (iw : Integrable fun y => ‖w y‖ ^ 2) :
    Integrable fun y => ⟪u y, w y⟫ := by
  refine (iu.add iw).mono' (hu.inner hw).aestronglyMeasurable (ae_of_all _ fun y => ?_)
  have h := abs_real_inner_le_norm (u y) (w y)
  simp only [Pi.add_apply, Real.norm_eq_abs]
  nlinarith [sq_nonneg (‖u y‖ - ‖w y‖), norm_nonneg (u y), norm_nonneg (w y)]

theorem integral_inner_self_pos_of_ne_zero {u : RealFourSpace → V} (hu : Continuous u) (iu : Integrable fun y => ‖u y‖ ^ 2)
    (h : u ≠ 0) : 0 < ∫ y, ⟪u y, u y⟫ := by
  have e : (fun y => ⟪u y, u y⟫) = fun y => ‖u y‖ ^ 2 := by
    funext y; exact real_inner_self_eq_norm_sq _
  rw [e]
  have hn : (0 : RealFourSpace → ℝ) ≤ fun y => ‖u y‖ ^ 2 := fun y => by positivity
  refine lt_of_le_of_ne (integral_nonneg hn) fun h0 => h ?_
  have h1 := (integral_eq_zero_iff_of_nonneg hn iu).1 h0.symm
  have hc : Continuous fun y => ‖u y‖ ^ 2 := (hu.norm).pow 2
  have h2 := (hc.ae_eq_iff_eq volume continuous_zero).1 h1
  funext y
  simpa using congrFun h2 y

end UnitaryClutchingAction

open UnitaryClutchingAction in
theorem twoChartConnectionProperties_holds [Fact EnergyDensityProperties] [Fact FramingAtInfinityProperties] [Fact PositiveEnergyExistsRationalRotationDeriv] [Fact ChiralAdjointL2KernelEqKernel] [Fact ChiralOperatorSolvableOrthogonalToKernel]
    [Fact WeightedSectionCalculus] [Fact CotangentAdjointRepresentationProperties] : TwoChartConnectionProperties := by
  intro r s V _ _ _ P τ hP v hv
  have hW : WeightedSectionCalculus := Fact.out
  obtain ⟨hdec, hsm, -, -, -, -, -, -, -, -, -, -, hIso⟩ := (Fact.out : EnergyDensityProperties) r s V P τ hP v hv
  obtain ⟨hI1, hI2, -, hI4⟩ := (Fact.out : FramingAtInfinityProperties) r s v hv
  have hOZ : v.chiralAdjointL2Kernel P = v.chiralAdjointKernel P := (Fact.out : ChiralAdjointL2KernelEqKernel) r s V P τ hP v hv
  have hfd : FiniteDimensional ℝ (Submodule.span ℝ (v.chiralAdjointKernel P)) :=
    ((Fact.out : ChiralOperatorSolvableOrthogonalToKernel) r s V P τ hP v hv).1
  have hne : ∀ θ : RealFourSpace, ‖θ‖ = 1 → θ ≠ 0 := fun θ h h0 => by simp [h0] at h
  refine ⟨hdec, hsm.continuous, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨hPad, -, -, -, -, hK⟩ := (Fact.out : CotangentAdjointRepresentationProperties) r s
    have e : v.codiffSelfDualL2Kernel = v.chiralAdjointKernel (cotangentAdjointRepresentation r s) := by
      rw [hK v]; exact (Fact.out : ChiralAdjointL2KernelEqKernel) r s _ (cotangentAdjointRepresentation r s) (fun _ => 0) hPad v hv
    unfold Submodule.span at *
    rw [e]
    exact ((Fact.out : ChiralOperatorSolvableOrthogonalToKernel) r s _ (cotangentAdjointRepresentation r s) (fun _ => 0) hPad v hv).1
  · let Z := chiralAdjointKernelSubmodule hW hP hv
    have hspan : Submodule.span ℝ (v.chiralAdjointKernel P) = Z := Submodule.span_eq Z
    haveI : FiniteDimensional ℝ Z := hspan ▸ hfd
    have hmem : ∀ a : Z, a.1 ∈ v.chiralAdjointL2Kernel P := fun a => hOZ ▸ a.2
    have hc : ∀ a : Z, Continuous a.1 := fun a => (hmem a).1.continuous
    have hi : ∀ a : Z, Integrable fun y => ‖a.1 y‖ ^ 2 := fun a => (hmem a).2.2
    have hii : ∀ a b : Z, Integrable fun y => ⟪a.1 y, b.1 y⟫ := fun a b =>
      integrable_inner_of_sq_integrable (hc a) (hc b) (hi a) (hi b)
    obtain ⟨m, o, h1, h2⟩ := exists_orthonormal_span_eq_top_of_posDef (M := Z) (fun a b => ∫ y, ⟪a.1 y, b.1 y⟫)
      (fun a b c => by
        simp only [Submodule.coe_add, Pi.add_apply, inner_add_left]
        exact integral_add (hii a c) (hii b c))
      (fun t a b => by
        simp only [Submodule.coe_smul, Pi.smul_apply, real_inner_smul_left]
        exact integral_const_mul _ _)
      (fun a b => by simp only [real_inner_comm])
      (fun a ha => integral_inner_self_pos_of_ne_zero (hc a) (hi a) fun h => ha (Subtype.ext h))
    refine ⟨m, fun i => (o i).1, ⟨fun i => hmem _, h1, fun ψ hψ => ?_⟩⟩
    have hz : ψ ∈ Z := by show ψ ∈ v.chiralAdjointKernel P; rwa [← hOZ]
    have h3 : (⟨ψ, hz⟩ : Z) ∈ Submodule.span ℝ (range o) := by rw [h2]; trivial
    have h4 := Submodule.mem_map_of_mem (f := Z.subtype) h3
    rw [Submodule.map_span, ← range_comp] at h4
    exact h4
  · intro ψ hψ
    rw [hOZ] at hψ
    obtain ⟨⟨u1, h⟩, -⟩ := hψ
    exact (isWeightedSection_decay_and_add_smul hW hP hv h).1
  · refine hI2.continuousOn.mono fun w hw => ⟨mem_univ _, ?_⟩
    exact hne _ (by simpa using hw.2)
  · intro Y θ h
    exact ⟨(hI1 Y θ (hne θ h)).1, (hI1 Y θ (hne θ h)).2.1⟩
  · intro v' h0 h1 hiso hv'
    obtain ⟨a, b, c⟩ := hIso v' h0 h1 hiso
    exact ⟨fun Y θ h => hI4 v' h0 h1 hiso hv' Y θ (hne θ h), a, b, c⟩
  · exact (Fact.out : PositiveEnergyExistsRationalRotationDeriv) r s v hv

instance instFactTwoChartConnectionBasics
    [Fact EnergyDensityProperties] [Fact FramingAtInfinityProperties] [Fact PositiveEnergyExistsRationalRotationDeriv] [Fact ChiralAdjointL2KernelEqKernel] [Fact ChiralOperatorSolvableOrthogonalToKernel] [Fact WeightedSectionCalculus]
    [Fact CotangentAdjointRepresentationProperties] : Fact TwoChartConnectionProperties := ⟨twoChartConnectionProperties_holds⟩

end MonopoleEquations
