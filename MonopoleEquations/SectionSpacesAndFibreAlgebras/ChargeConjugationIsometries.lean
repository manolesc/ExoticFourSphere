import MonopoleEquations.SectionSpacesAndFibreAlgebras.ModuliDegreeProperties
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace ChargeConjugationSymmetry

variable {r s : ℕ}

theorem couplingScale_apply (t : GaugeFactor r s → ℝ) (ξ : InfinitesimalGaugeAlgebra r s) (α : GaugeAlgebraBasisIndex r s) : InfinitesimalGaugeAlgebra.couplingScale t ξ α = t α.factor * ξ α := rfl

theorem couplingScale_comm (t t' : GaugeFactor r s → ℝ) (ξ : InfinitesimalGaugeAlgebra r s) :
    InfinitesimalGaugeAlgebra.couplingScale t (InfinitesimalGaugeAlgebra.couplingScale t' ξ) = InfinitesimalGaugeAlgebra.couplingScale t' (InfinitesimalGaugeAlgebra.couplingScale t ξ) := by
  ext α; simp only [couplingScale_apply]; ring

theorem conjFactorDifferential_conjFactorDifferential (b : Fin s) (ξ : InfinitesimalGaugeAlgebra r s) : InfinitesimalGaugeAlgebra.conjFactorDifferential b (InfinitesimalGaugeAlgebra.conjFactorDifferential b ξ) = ξ := by
  ext α; simp only [InfinitesimalGaugeAlgebra.conjFactorDifferential, couplingScale_apply]
  rcases α with ⟨a, k⟩ | c
  · simp [GaugeAlgebraBasisIndex.factor]
  · simp only [GaugeAlgebraBasisIndex.factor, Sum.map_inr, id, Sum.elim_inr]; split_ifs <;> ring

def conjFactorCLM (b : Fin s) : GaugeAmbientAlgebra r s →L[ℝ] GaugeAmbientAlgebra r s :=
  LinearMap.toContinuousLinearMap
  { toFun := GaugeAmbientAlgebra.conjFactor b
    map_add' := fun g h => by
      refine Prod.ext rfl (funext fun c => ?_)
      simp only [GaugeAmbientAlgebra.conjFactor, Prod.snd_add, Pi.add_apply]; split_ifs <;> simp
    map_smul' := fun t g => by
      refine Prod.ext rfl (funext fun c => ?_)
      simp only [GaugeAmbientAlgebra.conjFactor, Prod.smul_snd, Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp }

theorem conjFactorCLM_apply (b : Fin s) (g : GaugeAmbientAlgebra r s) : conjFactorCLM b g = GaugeAmbientAlgebra.conjFactor b g := rfl

theorem ofGaugeAlgebra_conjFactor (b : Fin s) (g : GaugeAmbientAlgebra r s) : InfinitesimalGaugeAlgebra.ofGaugeAlgebra (GaugeAmbientAlgebra.conjFactor b g) = InfinitesimalGaugeAlgebra.conjFactorDifferential b (InfinitesimalGaugeAlgebra.ofGaugeAlgebra g) := by
  ext α
  rcases α with ⟨a, k⟩ | c
  · simp [InfinitesimalGaugeAlgebra.ofGaugeAlgebra, InfinitesimalGaugeAlgebra.conjFactorDifferential, couplingScale_apply, GaugeAmbientAlgebra.conjFactor, GaugeAlgebraBasisIndex.factor]
  · simp only [InfinitesimalGaugeAlgebra.ofGaugeAlgebra, InfinitesimalGaugeAlgebra.conjFactorDifferential, couplingScale_apply, GaugeAmbientAlgebra.conjFactor, GaugeAlgebraBasisIndex.factor, Sum.map_inr, id, Sum.elim_inr]
    simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inr]
    split_ifs <;> simp

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W']

theorem cotangentTensorMap_one_apply (κ : W →L[ℝ] W') (w : CotangentTensor W) (i : Fin 4) : pullbackTensorMap 1 κ w i = κ (w i) := by
  simp [pullbackTensorMap]

theorem conjImMatrix_one (a c : Fin 3) : conjImMatrix 1 a c = if a = c then 1 else 0 := by
  fin_cases a <;> fin_cases c <;> simp [conjImMatrix, imCoords, imaginaryUnits]

theorem selfDualTensorMap_one_apply (κ : W →L[ℝ] W') (w : SelfDualTensor W) (a : Fin 3) : selfDualTensorMap 1 κ w a = κ (w a) := by
  simp [selfDualTensorMap, conjImMatrix_one]

def gaugeAlgebraConjIsometry (b : Fin s) : InfinitesimalGaugeAlgebra r s ≃ₗᵢ[ℝ] InfinitesimalGaugeAlgebra r s :=
  { toLinearEquiv := LinearEquiv.ofInvolutive (InfinitesimalGaugeAlgebra.conjFactorDifferential b).toLinearMap (fun ξ => by
        show InfinitesimalGaugeAlgebra.conjFactorDifferential b (InfinitesimalGaugeAlgebra.conjFactorDifferential b ξ) = ξ; exact conjFactorDifferential_conjFactorDifferential b ξ)
    norm_map' := fun ξ => by
      show ‖InfinitesimalGaugeAlgebra.conjFactorDifferential b ξ‖ = ‖ξ‖
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      congr 1
      refine Finset.sum_congr rfl fun α _ => ?_
      simp only [InfinitesimalGaugeAlgebra.conjFactorDifferential, couplingScale_apply]
      rcases α with ⟨a, k⟩ | c
      · simp [GaugeAlgebraBasisIndex.factor]
      · simp only [GaugeAlgebraBasisIndex.factor, Sum.map_inr, id, Sum.elim_inr]; split_ifs <;> simp }

theorem gaugeAlgebraConjIsometry_apply (b : Fin s) (ξ : InfinitesimalGaugeAlgebra r s) : gaugeAlgebraConjIsometry b ξ = InfinitesimalGaugeAlgebra.conjFactorDifferential b ξ := rfl

def cotangentTensorConjIsometry (b : Fin s) : CotangentTensor (InfinitesimalGaugeAlgebra r s) ≃ₗᵢ[ℝ] CotangentTensor (InfinitesimalGaugeAlgebra r s) :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun _ => gaugeAlgebraConjIsometry b)

theorem cotangentTensorConjIsometry_apply (b : Fin s) (w : CotangentTensor (InfinitesimalGaugeAlgebra r s)) : cotangentTensorConjIsometry b w = pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.conjFactorDifferential b) w := by
  ext i; rw [cotangentTensorMap_one_apply]; rfl

section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V} {b : Fin s}
  {cc : V →L[ℝ] V}

theorem lift_lift_apply (hc : P.IsConjFactorLift b cc) (v : V) : cc (cc v) = v := by
  have := congrArg (fun L : V →L[ℝ] V => L v) hc.mul_self_eq_one
  simpa using this

def conjIsometry (hc : P.IsConjFactorLift b cc) : V ≃ₗᵢ[ℝ] V :=
  { toLinearEquiv := LinearEquiv.ofInvolutive cc.toLinearMap (fun v => by
        show cc (cc v) = v; exact lift_lift_apply hc v)
    norm_map' := fun v => by
      show ‖cc v‖ = ‖v‖
      have h : ‖cc v‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hc.inner_apply_comm, lift_lift_apply hc]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h }

theorem conjIsometry_apply (hc : P.IsConjFactorLift b cc) (v : V) : conjIsometry hc v = cc v := rfl

theorem lift_groupAction_apply (hc : P.IsConjFactorLift b cc) (g : GaugeAmbientAlgebra r s) (v : V) : cc (P.groupAction g v) = P.groupAction (GaugeAmbientAlgebra.conjFactor b g) (cc v) := by
  have h2 := congrArg (fun L : V →L[ℝ] V => L v) (hc.mul_groupAction_eq g)
  exact h2

theorem lift_quaternionMul_apply (hc : P.IsConjFactorLift b cc) (p : ℍ) (v : V) : cc (P.quaternionMul p v) = P.quaternionMul p (cc v) := by
  have h := congrArg (fun L : V →L[ℝ] V => L v) (hc.commute_quaternionMul p)
  exact h

theorem lift_infinitesimalAction_apply (hc : P.IsConjFactorLift b cc) (ξ : InfinitesimalGaugeAlgebra r s) (v : V) : cc (P.infinitesimalAction ξ v) = P.infinitesimalAction (InfinitesimalGaugeAlgebra.conjFactorDifferential b ξ) (cc v) := by
  have h := congrArg (fun L : V →L[ℝ] V => L v) (hc.mul_infinitesimalAction_eq ξ)
  exact h

theorem lift_positiveAction_apply_of_conjFactor_eq (hc : P.IsConjFactorLift b cc) (k : SpinGaugeMonoid r s) (hk : GaugeAmbientAlgebra.conjFactor b k.2.2 = k.2.2) (v : V) :
    cc (P.positiveAction k v) = P.positiveAction k (cc v) := by
  show cc (P.quaternionMul k.1 (P.groupAction k.2.2 v)) = P.quaternionMul k.1 (P.groupAction k.2.2 (cc v))
  rw [lift_quaternionMul_apply hc, lift_groupAction_apply hc, hk]

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}

theorem chargeConj_chargeConj (hc : P.IsConjFactorLift b cc) (z : Configuration 𝒜 r s V) : (z.chargeConj b cc).chargeConj b cc = z := by
  cases z with
  | mk A Φ =>
    simp only [Configuration.chargeConj]
    congr 1
    · funext a x; ext i; simp [cotangentTensorMap_one_apply, conjFactorDifferential_conjFactorDifferential]
    · funext a x; exact lift_lift_apply hc _

theorem chargeConj_eqOnTargets {z z' : Configuration 𝒜 r s V} (hA : 𝒜.EqOnTargets z.potential z'.potential) (hΦ : 𝒜.EqOnTargets z.matterField z'.matterField) :
    𝒜.EqOnTargets (z.chargeConj b cc).potential (z'.chargeConj b cc).potential ∧ 𝒜.EqOnTargets (z.chargeConj b cc).matterField (z'.chargeConj b cc).matterField :=
  ⟨fun a x hx => by simp only [Configuration.chargeConj, hA a hx], fun a x hx => by simp only [Configuration.chargeConj, hΦ a hx]⟩
end
end
end ChargeConjugationSymmetry
end MonopoleEquations
