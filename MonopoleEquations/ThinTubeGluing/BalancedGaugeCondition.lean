import MonopoleEquations.ThinTubeGluing.BalancedInnerProduct
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Filter Set
noncomputable section
namespace MonopoleEquations.BalancedGaugeFixing
open PlanarFieldEquations DeckPeriodicTubeSolutions

theorem inner_cotangentTensorMap_one_invCouplingScale (b a : CotangentTensor GaugeAlgebra) : ⟪pullbackTensorMap 1 invCouplingScale b, a⟫ = ∑ i, ⟪invCouplingScale (b i), a i⟫ := by
  rw [PiLp.inner_apply]; simp only [cotangentTensorMap_one_apply]

theorem adjointConnection_apply_congr {A A' : GaugePotential 2 2} {x : RealFourSpace} (h : A x = A' x) : adjointConnection A x = adjointConnection A' x := by
  funext i; simp only [adjointConnection, h]

theorem divergence_apply_congr {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {e : Frame} {Γ Γ' : Connection W}
    {w w' : RealFourSpace → CotangentTensor W} {x : RealFourSpace} (hΓ : Γ x = Γ' x) (hw : w =ᶠ[𝓝 x] w') : divergence e Γ w x = divergence e Γ' w' x := by
  rw [(divergence_congr (e := e) (Γ := Γ) hw).eq_of_nhds]
  simp only [divergence, covariantDeriv, covariantDerivAlong, Connection.cotangentTensor, hΓ]

theorem covariantDeriv_apply_congr {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {e : Frame} {Γ Γ' : Connection W}
    {w w' : RealFourSpace → W} {x : RealFourSpace} (hΓ : Γ x = Γ' x) (hw : w =ᶠ[𝓝 x] w') : covariantDeriv e Γ w x = covariantDeriv e Γ' w' x := by
  rw [(covariantDeriv_congr (e := e) (Γ := Γ) hw).eq_of_nhds]
  simp only [covariantDeriv, covariantDerivAlong, hΓ]

theorem infinitesimalGaugeAction_apply_congr {e : Frame} {A A' : GaugePotential 2 2} {Φ Φ' : RealFourSpace → MatterSpace} {ξ ξ' : RealFourSpace → GaugeAlgebra} {x : RealFourSpace}
    (hA : A x = A' x) (hΦ : Φ x = Φ' x) (hξ : ξ =ᶠ[𝓝 x] ξ') :
    bifundamentalDoubletFirstRep.infinitesimalGaugeAction e A Φ ξ x = bifundamentalDoubletFirstRep.infinitesimalGaugeAction e A' Φ' ξ' x := by
  simp only [QuaternionicRepresentation.infinitesimalGaugeAction, hΦ, hξ.eq_of_nhds, covariantDeriv_apply_congr (adjointConnection_apply_congr hA) hξ]

theorem deformationOperator_fst_fst (t : GaugeFactor 2 2 → ℝ) (e : Frame) (A : GaugePotential 2 2) (Φ : RealFourSpace → MatterSpace) (u : RealFourSpace → FieldSpace) (x : RealFourSpace) :
    (bifundamentalDoubletFirstRep.deformationOperator t e A Φ u x).fst.fst = -divergence e (adjointConnection A) (fun y => (u y).fst) x - bifundamentalDoubletFirstRep.infinitesimalActionDual (Φ x) (u x).snd := by
  simp only [QuaternionicRepresentation.deformationOperator, QuaternionicRepresentation.zerothOrderDeformation, WithLp.add_fst, sub_eq_add_neg]
  rw [← (TensorSelfDualSplitting.components_codiffSelfDual_codiffAntiSelfDual e (adjointConnection A) (fun y => (u y).fst) x).1]; rfl

theorem balancedGaugeCondition_apply (e : Frame) (c v : RealFourSpace → FieldSpace) (x : RealFourSpace) : balancedGaugeCondition e c v x =
    -divergence e (adjointConnection (potentialPart c)) (potentialPart v) x - (2 : ℝ) • InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings (bifundamentalDoubletFirstRep.infinitesimalActionDual (c x).snd (v x).snd) := by
  simp only [balancedGaugeCondition, (TensorSelfDualSplitting.components_codiffSelfDual_codiffAntiSelfDual _ _ _ _).1]

theorem balancedGaugeCondition_apply_congr {e : Frame} {c c' v v' : RealFourSpace → FieldSpace} {x : RealFourSpace} (hc : c x = c' x) (hv : v =ᶠ[𝓝 x] v') :
    balancedGaugeCondition e c v x = balancedGaugeCondition e c' v' x := by
  rw [balancedGaugeCondition_apply, balancedGaugeCondition_apply, hc, hv.eq_of_nhds]
  congr 2
  exact divergence_apply_congr (adjointConnection_apply_congr (by simp only [potentialPart, hc])) (hv.fun_comp fun w => w.fst)

theorem covariantDeriv_invCouplingScale {e : Frame} {A : GaugePotential 2 2} {ξ : RealFourSpace → GaugeAlgebra} {x : RealFourSpace} (hξ : DifferentiableAt ℝ ξ x) :
    covariantDeriv e (adjointConnection A) (fun y => invCouplingScale (ξ y)) x = pullbackTensorMap 1 invCouplingScale (covariantDeriv e (adjointConnection A) ξ x) := by
  ext1 i
  rw [cotangentTensorMap_one_apply]
  simp only [covariantDeriv, covariantDerivAlong, Frame.directionalDeriv, adjointConnection]
  rw [show (fun y => invCouplingScale (ξ y)) = invCouplingScale ∘ ξ from rfl, fderiv_comp x invCouplingScale.differentiableAt hξ]
  simp only [ContinuousLinearMap.fderiv, ContinuousLinearMap.coe_comp, Function.comp_apply, map_add]
  congr 1
  exact (InfinitesimalGaugeAlgebra.couplingScale_bracket _ _ _).symm

theorem inner_balancedGaugeCondition_add_balancedInner_eq (e : Frame) (c : RealFourSpace → FieldSpace) (ξ : RealFourSpace → GaugeAlgebra) (v : RealFourSpace → FieldSpace) (x : RealFourSpace) (hξ : DifferentiableAt ℝ ξ x) :
    ⟪ξ x, invCouplingScale (balancedGaugeCondition e c v x)⟫ + balancedInner (infinitesimalGaugeAction e c ξ x) (v x) =
      -(⟪invCouplingScale (ξ x), divergence e (adjointConnection (potentialPart c)) (potentialPart v) x⟫ +
        ⟪covariantDeriv e (adjointConnection (potentialPart c)) (fun y => invCouplingScale (ξ y)) x, (v x).fst⟫) := by
  rw [balancedGaugeCondition_apply, balancedInner_eq_sum, covariantDeriv_invCouplingScale hξ, inner_cotangentTensorMap_one_invCouplingScale]
  have h1 : (infinitesimalGaugeAction e c ξ x).fst = -covariantDeriv e (adjointConnection (potentialPart c)) ξ x := rfl
  have h2 : (infinitesimalGaugeAction e c ξ x).snd = bifundamentalDoubletFirstRep.infinitesimalAction (ξ x) (c x).snd := rfl
  have h3 : ⟪ξ x, invCouplingScale (InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings (bifundamentalDoubletFirstRep.infinitesimalActionDual (c x).snd (v x).snd))⟫ = ⟪bifundamentalDoubletFirstRep.infinitesimalAction (ξ x) (c x).snd, (v x).snd⟫ := by
    rw [invCouplingScale_couplingScale, real_inner_comm, inner_infinitesimalActionDual_left, real_inner_comm]
  rw [h1, h2, map_sub, map_neg, map_smul, inner_sub_right, inner_neg_right, real_inner_smul_right, h3,
    ← inner_invCouplingScale_symm]
  have h4 : ∀ i, ⟪invCouplingScale ((-covariantDeriv e (adjointConnection (potentialPart c)) ξ x) i), (v x).fst i⟫ =
      -⟪invCouplingScale ((covariantDeriv e (adjointConnection (potentialPart c)) ξ x) i), (v x).fst i⟫ := fun i => by
    rw [PiLp.neg_apply, map_neg, inner_neg_left]
  simp only [h4, Finset.sum_neg_distrib]
  rw [← inner_cotangentTensorMap_one_invCouplingScale]
  ring

end MonopoleEquations.BalancedGaugeFixing

namespace MonopoleEquations.BalancedGaugeFixing
open PlanarFieldEquations DeckPeriodicTubeSolutions

theorem infinitesimalActionDual_add_left (Φ Ψ φ : MatterSpace) : bifundamentalDoubletFirstRep.infinitesimalActionDual (Φ + Ψ) φ = bifundamentalDoubletFirstRep.infinitesimalActionDual Φ φ + bifundamentalDoubletFirstRep.infinitesimalActionDual Ψ φ := by
  ext α; simp [QuaternionicRepresentation.infinitesimalActionDual, inner_add_left]
theorem infinitesimalActionDual_add_right (Φ φ ψ : MatterSpace) : bifundamentalDoubletFirstRep.infinitesimalActionDual Φ (φ + ψ) = bifundamentalDoubletFirstRep.infinitesimalActionDual Φ φ + bifundamentalDoubletFirstRep.infinitesimalActionDual Φ ψ := by
  ext α; simp [QuaternionicRepresentation.infinitesimalActionDual, inner_add_right]
theorem infinitesimalActionDual_smul_left (c : ℝ) (Φ φ : MatterSpace) : bifundamentalDoubletFirstRep.infinitesimalActionDual (c • Φ) φ = c • bifundamentalDoubletFirstRep.infinitesimalActionDual Φ φ := by
  ext α; simp [QuaternionicRepresentation.infinitesimalActionDual, real_inner_smul_left]
theorem infinitesimalActionDual_smul_right (c : ℝ) (Φ φ : MatterSpace) : bifundamentalDoubletFirstRep.infinitesimalActionDual Φ (c • φ) = c • bifundamentalDoubletFirstRep.infinitesimalActionDual Φ φ := by
  ext α; simp [QuaternionicRepresentation.infinitesimalActionDual, real_inner_smul_right]

def infinitesimalActionDualBilinear : MatterSpace →L[ℝ] MatterSpace →L[ℝ] GaugeAlgebra :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ
    LinearMap.mk₂ ℝ bifundamentalDoubletFirstRep.infinitesimalActionDual infinitesimalActionDual_add_left infinitesimalActionDual_smul_left infinitesimalActionDual_add_right infinitesimalActionDual_smul_right)

@[simp] theorem infinitesimalActionDualBilinear_apply (Φ φ : MatterSpace) : infinitesimalActionDualBilinear Φ φ = bifundamentalDoubletFirstRep.infinitesimalActionDual Φ φ := by
  simp [infinitesimalActionDualBilinear]

def oneSubTwoCouplingScale : GaugeAlgebra →L[ℝ] GaugeAlgebra := ContinuousLinearMap.id ℝ GaugeAlgebra - (2 : ℝ) • InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings

def zeroOrderGaugeFixing (Φ : MatterSpace) : FieldSpace →L[ℝ] GaugeAlgebra := oneSubTwoCouplingScale ∘L infinitesimalActionDualBilinear Φ ∘L orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace

def zeroOrderGaugeFixingOrbit (Φ : MatterSpace) : GaugeAlgebra →L[ℝ] GaugeAlgebra := oneSubTwoCouplingScale ∘L infinitesimalActionDualBilinear Φ ∘L bifundamentalDoubletFirstRep.infinitesimalAction.flip Φ

theorem zeroOrderGaugeFixing_apply (Φ : MatterSpace) (v : FieldSpace) :
    zeroOrderGaugeFixing Φ v = bifundamentalDoubletFirstRep.infinitesimalActionDual Φ v.snd - (2 : ℝ) • InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings (bifundamentalDoubletFirstRep.infinitesimalActionDual Φ v.snd) := by
  simp [zeroOrderGaugeFixing, oneSubTwoCouplingScale]

theorem zeroOrderGaugeFixingOrbit_apply (Φ : MatterSpace) (ξ : GaugeAlgebra) :
    zeroOrderGaugeFixingOrbit Φ ξ = zeroOrderGaugeFixing Φ (WithLp.toLp 2 (0, bifundamentalDoubletFirstRep.infinitesimalAction ξ Φ)) := by
  simp [zeroOrderGaugeFixingOrbit, zeroOrderGaugeFixing]

theorem balancedGaugeCondition_eq_deformationOperator_add (e : Frame) (c v : RealFourSpace → FieldSpace) (x : RealFourSpace) :
    balancedGaugeCondition e c v x = (bifundamentalDoubletFirstRep.deformationOperator firstRepCouplings e (potentialPart c) (spinorPart c) v x).fst.fst + zeroOrderGaugeFixing (c x).snd (v x) := by
  rw [balancedGaugeCondition_apply, deformationOperator_fst_fst, zeroOrderGaugeFixing_apply]
  have : (fun y => (v y).fst) = potentialPart v := rfl
  rw [this]; simp only [spinorPart]
  abel

theorem contDiffOn_zeroOrderGaugeFixingOrbit {U : Set RealFourSpace} {Φ : RealFourSpace → MatterSpace} (h : ContDiffOn ℝ ∞ Φ U) :
    ContDiffOn ℝ ∞ (fun x => zeroOrderGaugeFixingOrbit (Φ x)) U := by
  have h1 : ContDiffOn ℝ ∞ (fun x => infinitesimalActionDualBilinear (Φ x)) U := infinitesimalActionDualBilinear.contDiff.comp_contDiffOn h
  have h2 : ContDiffOn ℝ ∞ (fun x => bifundamentalDoubletFirstRep.infinitesimalAction.flip (Φ x)) U := bifundamentalDoubletFirstRep.infinitesimalAction.flip.contDiff.comp_contDiffOn h
  exact contDiffOn_const.clm_comp (h1.clm_comp h2)

end MonopoleEquations.BalancedGaugeFixing
