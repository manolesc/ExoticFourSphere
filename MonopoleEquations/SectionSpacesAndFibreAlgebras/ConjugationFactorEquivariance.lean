import MonopoleEquations.SectionSpacesAndFibreAlgebras.ModuliDegreeProperties
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace RealStructureConjugation

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W']

theorem withLp_prod_ext {α β : Type} {x y : WithLp 2 (α × β)} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) :
    x = y := (WithLp.ext_iff 2).2 (Prod.ext h1 h2)

theorem selfDualTensorMap_apply (q : ℍ) (κ : W →L[ℝ] W') (w : SelfDualTensor W) (a : Fin 3) :
    selfDualTensorMap q κ w a = ∑ b, conjImMatrix q a b • κ (w b) := by
  simp [selfDualTensorMap, piLpCLM_apply, piLpProj_apply]

theorem selfDualTensorMap_one_apply (κ : W →L[ℝ] W') (w : SelfDualTensor W) (a : Fin 3) : selfDualTensorMap 1 κ w a = κ (w a) := by
  rw [selfDualTensorMap_apply]
  fin_cases a <;> simp [conjImMatrix, imCoords, imaginaryUnits, Fin.sum_univ_three]

theorem covariantDeriv_map_of_intertwines {e : Frame} {Γ : Connection W} {Γ' : Connection W'} {u : RealFourSpace → W} {u' : RealFourSpace → W'} {x : RealFourSpace}
    (L : W →L[ℝ] W') (hu : DifferentiableAt ℝ u x) (h : u' =ᶠ[𝓝 x] fun y => L (u y)) (i : Fin 4)
    (hΓ : ∀ w, Γ' x i (L w) = L (Γ x i w)) : covariantDerivAlong e Γ' i u' x = L (covariantDerivAlong e Γ i u x) := by
  unfold covariantDerivAlong
  rw [Frame.directionalDeriv_congr h, Frame.directionalDeriv_continuousLinearMap L hu, h.eq_of_nhds, hΓ, map_add]

theorem tensorConnection_cotangentTensorMap_comm {e : Frame} {Γ : Connection W} {Γ' : Connection W'} {x : RealFourSpace} (L : W →L[ℝ] W') (i : Fin 4)
    (hΓ : ∀ w, Γ' x i (L w) = L (Γ x i w)) (w : CotangentTensor W) :
    Γ'.cotangentTensor e x i (pullbackTensorMap 1 L w) = pullbackTensorMap 1 L (Γ.cotangentTensor e x i w) := by
  ext1 j
  rw [cotangentTensorMap_one_apply, Connection.cotangentTensor_apply, Connection.cotangentTensor_apply]
  simp only [cotangentTensorMap_one_apply, hΓ, map_sub, map_sum, map_smul]

theorem selfDualProjection_map (L : W →L[ℝ] W') (F : CotangentTensor (CotangentTensor W)) (F' : CotangentTensor (CotangentTensor W')) (h : ∀ i j, F' i j = L (F i j)) :
    selfDualComponents W' F' = selfDualTensorMap 1 L (selfDualComponents W F) := by
  ext1 a
  rw [selfDualTensorMap_one_apply]
  fin_cases a <;> simp [selfDualComponents, h]
end

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}
  {b : Fin s} {cc : V →L[ℝ] V}

def conjFactorCLM (b : Fin s) : GaugeAmbientAlgebra r s →L[ℝ] GaugeAmbientAlgebra r s := LinearMap.toContinuousLinearMap
  { toFun := GaugeAmbientAlgebra.conjFactor b
    map_add' := fun g h => by
      refine Prod.ext rfl (funext fun c => ?_)
      simp only [GaugeAmbientAlgebra.conjFactor, Prod.snd_add, Pi.add_apply]
      split_ifs <;> simp
    map_smul' := fun m g => by
      refine Prod.ext rfl (funext fun c => ?_)
      simp only [GaugeAmbientAlgebra.conjFactor, Prod.smul_snd, Pi.smul_apply, RingHom.id_apply]
      split_ifs <;> simp }
theorem conjFactorLinear_apply (g : GaugeAmbientAlgebra r s) : conjFactorCLM b g = GaugeAmbientAlgebra.conjFactor b g := rfl

theorem ofAlg_conjFactor (g : GaugeAmbientAlgebra r s) : InfinitesimalGaugeAlgebra.ofGaugeAlgebra (GaugeAmbientAlgebra.conjFactor b g) = InfinitesimalGaugeAlgebra.conjFactorDifferential b (InfinitesimalGaugeAlgebra.ofGaugeAlgebra g) := by
  ext (⟨a, k⟩ | c)
  · simp [InfinitesimalGaugeAlgebra.ofGaugeAlgebra, InfinitesimalGaugeAlgebra.conjFactorDifferential, InfinitesimalGaugeAlgebra.couplingScale, GaugeAmbientAlgebra.conjFactor, GaugeAlgebraBasisIndex.factor]
  · by_cases h : c = b <;> simp [InfinitesimalGaugeAlgebra.ofGaugeAlgebra, InfinitesimalGaugeAlgebra.conjFactorDifferential, InfinitesimalGaugeAlgebra.couplingScale, GaugeAmbientAlgebra.conjFactor, GaugeAlgebraBasisIndex.factor, h]

theorem scale_conjFactorDifferential_comm (t : GaugeFactor r s → ℝ) (ξ : InfinitesimalGaugeAlgebra r s) : InfinitesimalGaugeAlgebra.couplingScale t (InfinitesimalGaugeAlgebra.conjFactorDifferential b ξ) = InfinitesimalGaugeAlgebra.conjFactorDifferential b (InfinitesimalGaugeAlgebra.couplingScale t ξ) := by
  ext α
  simp [InfinitesimalGaugeAlgebra.conjFactorDifferential, InfinitesimalGaugeAlgebra.couplingScale, mul_left_comm]

theorem exists_sign_conjFactorDifferential_basis (α : GaugeAlgebraBasisIndex r s) : ∃ ε : ℝ, ε * ε = 1 ∧ InfinitesimalGaugeAlgebra.conjFactorDifferential b (InfinitesimalGaugeAlgebra.basisVector α) = ε • InfinitesimalGaugeAlgebra.basisVector α ∧
    ∀ ξ : InfinitesimalGaugeAlgebra r s, InfinitesimalGaugeAlgebra.conjFactorDifferential b ξ α = ε * ξ α := by
  refine ⟨Sum.elim (fun _ => (1 : ℝ)) (fun c => if c = b then -1 else 1) α.factor, ?_, ?_, fun ξ => rfl⟩
  · rcases α with ⟨a, k⟩ | c
    · simp [GaugeAlgebraBasisIndex.factor]
    · by_cases h : c = b <;> simp [GaugeAlgebraBasisIndex.factor, h]
  · ext β
    by_cases h : β = α
    · subst h; simp [InfinitesimalGaugeAlgebra.conjFactorDifferential, InfinitesimalGaugeAlgebra.couplingScale, InfinitesimalGaugeAlgebra.basisVector]
    · simp [InfinitesimalGaugeAlgebra.conjFactorDifferential, InfinitesimalGaugeAlgebra.couplingScale, InfinitesimalGaugeAlgebra.basisVector, h]

section
variable (hc : P.IsConjFactorLift b cc)
include hc
theorem conj_conj (v : V) : cc (cc v) = v := congrArg (fun L : V →L[ℝ] V => L v) hc.mul_self_eq_one
theorem quaternionMul_conj (p : ℍ) (v : V) : P.quaternionMul p (cc v) = cc (P.quaternionMul p v) :=
  (congrArg (fun L : V →L[ℝ] V => L v) (hc.commute_quaternionMul p)).symm
theorem infinitesimalAction_conj (ξ : InfinitesimalGaugeAlgebra r s) (v : V) : P.infinitesimalAction (InfinitesimalGaugeAlgebra.conjFactorDifferential b ξ) (cc v) = cc (P.infinitesimalAction ξ v) :=
  (congrArg (fun L : V →L[ℝ] V => L v) (hc.mul_infinitesimalAction_eq ξ)).symm
theorem action_conjFactor_conj (g : GaugeAmbientAlgebra r s) (v : V) : P.groupAction (GaugeAmbientAlgebra.conjFactor b g) (cc v) = cc (P.groupAction g v) :=
  (congrArg (fun L : V →L[ℝ] V => L v) (hc.mul_groupAction_eq g)).symm
theorem scaledMomentMap_conj (t : GaugeFactor r s → ℝ) (v w : V) :
    P.scaledMomentMap t (cc v) (cc w) = selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.conjFactorDifferential b) (P.scaledMomentMap t v w) := by
  ext1 a
  rw [selfDualTensorMap_one_apply]
  show InfinitesimalGaugeAlgebra.couplingScale t (P.polarizedMomentMap a (cc v) (cc w)) = InfinitesimalGaugeAlgebra.conjFactorDifferential b (InfinitesimalGaugeAlgebra.couplingScale t (P.polarizedMomentMap a v w))
  rw [hc.polarizedMomentMap_map_map, scale_conjFactorDifferential_comm]
theorem momentMap_conj (v w : V) : P.infinitesimalActionDual (cc v) (cc w) = InfinitesimalGaugeAlgebra.conjFactorDifferential b (P.infinitesimalActionDual v w) := by
  ext α
  obtain ⟨ε, h1, h2, h3⟩ := exists_sign_conjFactorDifferential_basis (b := b) α
  rw [h3]
  show ⟪P.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector α) (cc v), cc w⟫ = ε * ⟪P.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector α) v, w⟫
  have h4 : InfinitesimalGaugeAlgebra.basisVector α = ε • InfinitesimalGaugeAlgebra.conjFactorDifferential b (InfinitesimalGaugeAlgebra.basisVector α) := by rw [h2, smul_smul, h1, one_smul]
  conv_lhs => rw [h4]
  rw [map_smul, ContinuousLinearMap.smul_apply, infinitesimalAction_conj hc, real_inner_smul_left, hc.inner_apply_comm, conj_conj hc]
end

end RealStructureConjugation
end MonopoleEquations
