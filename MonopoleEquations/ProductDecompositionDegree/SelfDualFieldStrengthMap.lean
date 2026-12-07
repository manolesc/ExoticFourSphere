import MonopoleEquations.ProductDecompositionDegree.NonlinearSplittingConditions
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations.SplitFieldEquation
open MonopoleEquations

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W']

theorem adjointMatrix_one (a b : Fin 3) : conjImMatrix 1 a b = if a = b then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> simp [conjImMatrix, imCoords, imaginaryUnits]

theorem selfDualTensorMap_one_apply (κ : W →L[ℝ] W') (u : SelfDualTensor W) (a : Fin 3) : selfDualTensorMap 1 κ u a = κ (u a) := by
  simp [selfDualTensorMap, adjointMatrix_one, ite_smul]

theorem cotangentTensorMap_one_apply (κ : W →L[ℝ] W') (u : CotangentTensor W) (i : Fin 4) : pullbackTensorMap 1 κ u i = κ (u i) := by
  simp [pullbackTensorMap, ite_smul]

theorem piLp_ext {ι : Type} [Fintype ι] {u w : PiLp 2 (fun _ : ι => W)} (h : ∀ i, u i = w i) :
    u = w := (WithLp.ext_iff 2).2 (funext h)

theorem selfDualProjection_apply (F : CotangentTensor (CotangentTensor W)) (a : Fin 3) : selfDualComponents W F a =
    ![F 0 1 + F 2 3, F 0 2 + F 3 1, F 0 3 + F 1 2] a := by
  fin_cases a <;> rfl

theorem selfDualProjection_map (κ : W →L[ℝ] W') (F : CotangentTensor (CotangentTensor W)) (F' : CotangentTensor (CotangentTensor W')) (h : ∀ i j, F' i j = κ (F i j)) :
    selfDualComponents W' F' = selfDualTensorMap 1 κ (selfDualComponents W F) := by
  refine piLp_ext fun a => ?_
  rw [selfDualTensorMap_one_apply, selfDualProjection_apply, selfDualProjection_apply]
  fin_cases a <;> simp [h]
end

section
variable {r s s' : ℕ}

theorem differentiableAt_piLp_apply {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {ι : Type} [Fintype ι]
    {f : RealFourSpace → PiLp 2 (fun _ : ι => W)} {x : RealFourSpace} (hf : DifferentiableAt ℝ f x) (k : ι) :
    DifferentiableAt ℝ (fun y => f y k) x := (piLpProj W k).differentiableAt.comp x hf

theorem frameDeriv_oneFormMap {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] (L : W →L[ℝ] W') (e : Frame) (A : RealFourSpace → CotangentTensor W)
    (x : RealFourSpace) (hA : DifferentiableAt ℝ A x) (i j : Fin 4) :
    e.directionalDeriv i (fun y => oneFormMap L (A y) j) x = L (e.directionalDeriv i (fun y => A y j) x) := by
  have h : (fun y => oneFormMap L (A y) j) = fun y => L (A y j) := funext fun y => cotangentTensorMap_one_apply L (A y) j
  rw [h, Frame.directionalDeriv_continuousLinearMap L (differentiableAt_piLp_apply hA j)]

theorem fieldStrength_oneFormMap (L : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s') (hL : ∀ ξ η, L (InfinitesimalGaugeAlgebra.bracket ξ η) = InfinitesimalGaugeAlgebra.bracket (L ξ) (L η))
    (e : Frame) (A : GaugePotential r s) (x : RealFourSpace) (hA : DifferentiableAt ℝ A x) (i j : Fin 4) :
    fieldStrength e (fun y => oneFormMap L (A y)) x i j = L (fieldStrength e A x i j) := by
  simp only [fieldStrength, PiLp.toLp_apply, frameDeriv_oneFormMap L e A x hA]
  simp only [oneFormMap, cotangentTensorMap_one_apply, hL, map_sub, map_add, map_sum, map_smul]

theorem selfDualFieldStrength_oneFormMap (L : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s') (hL : ∀ ξ η, L (InfinitesimalGaugeAlgebra.bracket ξ η) = InfinitesimalGaugeAlgebra.bracket (L ξ) (L η))
    (e : Frame) (A : GaugePotential r s) (x : RealFourSpace) (hA : DifferentiableAt ℝ A x) :
    selfDualFieldStrength e (fun y => oneFormMap L (A y)) x = selfDualTensorMap 1 L (selfDualFieldStrength e A x) :=
  selfDualProjection_map L _ _ fun i j => fieldStrength_oneFormMap L hL e A x hA i j

theorem selfDualFieldStrength_map_eq_codiffSelfDual_snd (hDD : CodiffSelfDualIdentities) (L : InfinitesimalGaugeAlgebra r s →L[ℝ] ℝ) (hL : ∀ ξ η, L (InfinitesimalGaugeAlgebra.bracket ξ η) = 0)
    (e : Frame) (A : GaugePotential r s) (x : RealFourSpace) (hA : DifferentiableAt ℝ A x) :
    selfDualTensorMap 1 L (selfDualFieldStrength e A x) = (codiffSelfDualOperator e (0 : Connection ℝ) (fun y => oneFormMap L (A y)) x).snd := by
  rw [(hDD.firstOrderOperator_eq_divergence_antisymmetrize e (0 : Connection ℝ) _ x).2.1]
  refine (selfDualProjection_map L _ _ fun i j => ?_).symm
  have hb : DifferentiableAt ℝ (fun y => oneFormMap L (A y)) x := (oneFormMap L).differentiableAt.comp x hA
  have h1 : ∀ i j, covariantDeriv e ((0 : Connection ℝ).cotangentTensor e) (fun y => oneFormMap L (A y)) x i j =
      L (e.directionalDeriv i (fun y => A y j) x) - ∑ k, e.connectionCoeff i j k x • L (A x k) := by
    intro i j
    show covariantDerivAlong e ((0 : Connection ℝ).cotangentTensor e) i (fun y => oneFormMap L (A y)) x j = _
    rw [covariantDerivAlong_cotangentTensor_apply hb]
    simp only [covariantDerivAlong, Pi.zero_apply, ContinuousLinearMap.zero_apply, add_zero]
    rw [frameDeriv_oneFormMap L e A x hA]
    simp only [oneFormMap, cotangentTensorMap_one_apply]
  simp only [antisymmetrize, piLpCLM_apply, cotangentTensorEntry, ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
    piLpProj_apply, h1, fieldStrength, PiLp.toLp_apply, map_sub, map_add, map_sum, map_smul, hL, add_zero]
  simp only [Fin.sum_univ_four, ← Frame.connectionCoeff_sub_swap e i j _ x, smul_eq_mul]
  ring

theorem map_chiralOperator {V V₁ : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] (P : QuaternionicRepresentation r s V) (P₁ : QuaternionicRepresentation r s' V₁)
    (L : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s') (ρ : V →L[ℝ] V₁)
    (hq : ∀ a v, ρ (P.quaternionMul a v) = P₁.quaternionMul a (ρ v)) (hr : ∀ ξ v, ρ (P.infinitesimalAction ξ v) = P₁.infinitesimalAction (L ξ) (ρ v))
    (e : Frame) (A : GaugePotential r s) (Φ : RealFourSpace → V) (x : RealFourSpace) (hΦ : DifferentiableAt ℝ Φ x) :
    ρ (P.chiralOperator e A Φ x) = P₁.chiralOperator e (fun y => oneFormMap L (A y)) (fun y => ρ (Φ y)) x := by
  simp only [QuaternionicRepresentation.chiralOperator, covariantFirstOrderOperator, covariantDerivAlong, map_sum, map_add, QuaternionicRepresentation.symbol, QuaternionicRepresentation.positiveSpinorConnection, hq,
    ContinuousLinearMap.add_apply, hr, Frame.directionalDeriv_continuousLinearMap ρ hΦ, oneFormMap, cotangentTensorMap_one_apply]

theorem chiralOperator_add_potential {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (P : QuaternionicRepresentation r s V)
    (e : Frame) (A a : GaugePotential r s) (Φ : RealFourSpace → V) (x : RealFourSpace) :
    P.chiralOperator e (fun y => A y + a y) Φ x = P.chiralOperator e A Φ x + ∑ i, P.symbol i (P.infinitesimalAction (a x i) (Φ x)) := by
  simp only [QuaternionicRepresentation.chiralOperator, covariantFirstOrderOperator, covariantDerivAlong, QuaternionicRepresentation.positiveSpinorConnection, ← Finset.sum_add_distrib, ← map_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  simp only [PiLp.add_apply, map_add, ContinuousLinearMap.add_apply]
  abel

theorem selfDualFieldStrength_congr {e e' : Frame} {A A' : GaugePotential r s} {x : RealFourSpace} (he : e =ᶠ[𝓝 x] e') (hA : A =ᶠ[𝓝 x] A') :
    selfDualFieldStrength e A x = selfDualFieldStrength e' A' x := by
  have h1 : ∀ i j, e.directionalDeriv i (fun y => A y j) x = e'.directionalDeriv i (fun y => A' y j) x := fun i j =>
    CovariantDerivCongr.directionalDeriv_congr_of_eventuallyEq he.eq_of_nhds (hA.mono fun y hy => by rw [hy]) i
  have h2 : ∀ i j k, e.structureCoeff i j k x = e'.structureCoeff i j k x := fun i j k => (Frame.structureCoeff_eventuallyEq he i j k).eq_of_nhds
  simp only [selfDualFieldStrength, fieldStrength, h1, h2, hA.eq_of_nhds]

theorem chiralOperator_congr {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (P : QuaternionicRepresentation r s V)
    {e e' : Frame} {A A' : GaugePotential r s} {Φ Φ' : RealFourSpace → V} {x : RealFourSpace} (he : e =ᶠ[𝓝 x] e') (hA : A x = A' x)
    (hΦ : Φ =ᶠ[𝓝 x] Φ') : P.chiralOperator e A Φ x = P.chiralOperator e' A' Φ' x := by
  have h1 : ∀ i, e.directionalDeriv i Φ x = e'.directionalDeriv i Φ' x := fun i => CovariantDerivCongr.directionalDeriv_congr_of_eventuallyEq he.eq_of_nhds hΦ i
  have h2 : ∀ i j k, e.connectionCoeff i j k x = e'.connectionCoeff i j k x := fun i j k => (Frame.connectionCoeff_eventuallyEq he i j k).eq_of_nhds
  simp only [QuaternionicRepresentation.chiralOperator, covariantFirstOrderOperator, covariantDerivAlong, QuaternionicRepresentation.positiveSpinorConnection, Frame.selfDualConnectionForm, h1, h2, hA, hΦ.eq_of_nhds]

end

section
variable {r s s₁ : ℕ} {V V₁ W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem circleFactorCoord_couplingScale (b : Fin s) (c : GaugeFactor r s → ℝ) (ξ : InfinitesimalGaugeAlgebra r s) :
    InfinitesimalGaugeAlgebra.circleFactorCoord b (InfinitesimalGaugeAlgebra.couplingScale c ξ) = c (Sum.inr b) * InfinitesimalGaugeAlgebra.circleFactorCoord b ξ := rfl

theorem restrict_scaledMomentMap_eq_reduced (P : QuaternionicRepresentation r s V) (P₁ : QuaternionicRepresentation r s₁ V₁) (Q : QuaternionicRepresentation r s W) (σ : Fin s₁ → Fin s)
    (ι : V₁ →L[ℝ] V) (ρ : V →L[ℝ] V₁) (ρ' : V →L[ℝ] W)
    (hmu : ∀ a v w, P.polarizedMomentMap a v w = InfinitesimalGaugeAlgebra.extendByZero σ (P₁.polarizedMomentMap a (ρ v) (ρ w)) + Q.polarizedMomentMap a (ρ' v) (ρ' w))
    (hri : ∀ ξ : InfinitesimalGaugeAlgebra r s₁, InfinitesimalGaugeAlgebra.restrict σ (InfinitesimalGaugeAlgebra.extendByZero σ ξ) = ξ)
    (hsc : ∀ c (ξ : InfinitesimalGaugeAlgebra r s), InfinitesimalGaugeAlgebra.restrict σ (InfinitesimalGaugeAlgebra.couplingScale c ξ) = InfinitesimalGaugeAlgebra.couplingScale (c ∘ GaugeFactor.inclusion σ) (InfinitesimalGaugeAlgebra.restrict σ ξ))
    (hρι : ∀ v, ρ (ι v) = v) (hρ'ι : ∀ v, ρ' (ι v) = 0) (c : GaugeFactor r s → ℝ) (v : V) :
    selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.restrict σ) (P.scaledMomentMap c (ι (ρ v)) v) = P₁.scaledMomentMap (c ∘ GaugeFactor.inclusion σ) (ρ v) (ρ v) := by
  refine piLp_ext fun a => ?_
  rw [selfDualTensorMap_one_apply]
  simp only [QuaternionicRepresentation.scaledMomentMap, PiLp.toLp_apply]
  rw [hsc, hmu, hρι, hρ'ι, map_zero, ContinuousLinearMap.zero_apply, add_zero, hri]

theorem circleFactorCoord_scaledMomentMap_eq_zero (P : QuaternionicRepresentation r s V) (P₁ : QuaternionicRepresentation r s₁ V₁) (Q : QuaternionicRepresentation r s W) (σ : Fin s₁ → Fin s)
    (ι : V₁ →L[ℝ] V) (ρ : V →L[ℝ] V₁) (ρ' : V →L[ℝ] W) (b₀ : Fin s)
    (hmu : ∀ a v w, P.polarizedMomentMap a v w = InfinitesimalGaugeAlgebra.extendByZero σ (P₁.polarizedMomentMap a (ρ v) (ρ w)) + Q.polarizedMomentMap a (ρ' v) (ρ' w))
    (hci : ∀ ξ : InfinitesimalGaugeAlgebra r s₁, InfinitesimalGaugeAlgebra.circleFactorCoord b₀ (InfinitesimalGaugeAlgebra.extendByZero σ ξ) = 0) (hρ'ι : ∀ v, ρ' (ι v) = 0) (c : GaugeFactor r s → ℝ) (v : V) :
    selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.circleFactorCoord b₀) (P.scaledMomentMap c (ι (ρ v)) v) = 0 := by
  refine piLp_ext fun a => ?_
  rw [selfDualTensorMap_one_apply]
  simp only [QuaternionicRepresentation.scaledMomentMap, PiLp.toLp_apply, PiLp.zero_apply]
  rw [circleFactorCoord_couplingScale, hmu, hρ'ι, map_zero, ContinuousLinearMap.zero_apply, add_zero, hci, mul_zero]

theorem blockWeightedExtension_weight_eq (f : InterpolationProfile) (π : Fin 3 → V →L[ℝ] V) (Ω : Set (ℝ × (Fin 3 → ℝ))) (n : Fin 3 → ℝ)
    (h1 : f.saturationPoint < n 1) (h2 : n 2 < f.halfLevelPoint) : (f.toBlockWeightedExtension π Ω).weightOperator n = π 0 + π 1 := by
  have ha1 : f.increasingCutoff (n 1) = 1 := (f.increasingCutoff_mem_unitInterval (n 1)).2.2.2 h1.le
  have hb2 : f.decreasingCutoff (n 2) = 1 := (f.decreasingCutoff_mem_unitInterval (n 2)).2.2.1 h2.le
  have ha2 : f.increasingCutoff (n 2) = 0 := by
    have h := f.increasingCutoff_mem_unitInterval (n 2)
    have hlt : ¬ f.transitionPoint < n 2 := not_lt.2 (h2.trans (f.thresholds_pos_lt.2.2.1)).le
    exact le_antisymm (not_lt.1 fun hp => hlt (h.2.2.1.1 hp)) h.1
  simp only [BlockWeightedExtension.weightOperator, InterpolationProfile.toBlockWeightedExtension, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ha1, hb2, ha2, one_smul, mul_one,
    zero_mul, zero_smul, add_zero]
  change ∑ β : Fin 3, (![1, 1, 0] : Fin 3 → ℝ) β • π β = π 0 + π 1
  simp [Fin.sum_univ_three]

theorem blockWeightedExtension_coeff_eq (f : InterpolationProfile) (π : Fin 3 → V →L[ℝ] V) (Ω : Set (ℝ × (Fin 3 → ℝ))) (n : Fin 3 → ℝ)
    (h1 : f.saturationPoint < n 1) : (f.toBlockWeightedExtension π Ω).constraint n = ![f.decreasingProfile (n 2) - 1] := by
  have hp : f.decreasingProfile (n 1) = 0 := f.profile_eq_zero_of_le _ (f.thresholds_pos_lt.2.2.2.trans h1).le
  simp only [InterpolationProfile.toBlockWeightedExtension, hp, zero_add]

end

end MonopoleEquations.SplitFieldEquation
