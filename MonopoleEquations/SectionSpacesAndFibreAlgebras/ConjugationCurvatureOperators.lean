import MonopoleEquations.SectionSpacesAndFibreAlgebras.ConjugationFactorEquivariance
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace RealStructureConjugation

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}
  {b : Fin s} {cc : V →L[ℝ] V} {e : Frame} {x : RealFourSpace} {A A' : GaugePotential r s} {Φ Φ' : RealFourSpace → V}

theorem apply_of_eq_cotangentTensorMap_conj {w w' : CotangentTensor (InfinitesimalGaugeAlgebra r s)} (h : w' = pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.conjFactorDifferential b) w) (i : Fin 4) :
    w' i = InfinitesimalGaugeAlgebra.conjFactorDifferential b (w i) := by rw [h, cotangentTensorMap_one_apply]

theorem selfDualCurvature_conj (hA : ConjFactorIsAutomorphism) (hd : DifferentiableAt ℝ A x)
    (h : A' =ᶠ[𝓝 x] fun y => pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.conjFactorDifferential b) (A y)) :
    selfDualFieldStrength e A' x = selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.conjFactorDifferential b) (selfDualFieldStrength e A x) := by
  refine selfDualProjection_map _ _ _ fun i j => ?_
  have hk : ∀ i j, e.directionalDeriv i (fun y => A' y j) x = InfinitesimalGaugeAlgebra.conjFactorDifferential b (e.directionalDeriv i (fun y => A y j) x) := fun i j => by
    have h1 : (fun y => A' y j) =ᶠ[𝓝 x] fun y => InfinitesimalGaugeAlgebra.conjFactorDifferential b (A y j) := h.mono fun y hy => apply_of_eq_cotangentTensorMap_conj hy j
    rw [Frame.directionalDeriv_congr h1]
    exact Frame.directionalDeriv_continuousLinearMap (InfinitesimalGaugeAlgebra.conjFactorDifferential b) ((piLpProj (InfinitesimalGaugeAlgebra r s) j).differentiableAt.comp x hd) i
  have hx := apply_of_eq_cotangentTensorMap_conj h.eq_of_nhds
  show e.directionalDeriv i (fun y => A' y j) x - e.directionalDeriv j (fun y => A' y i) x + InfinitesimalGaugeAlgebra.bracket (A' x i) (A' x j) -
      ∑ k, e.structureCoeff i j k x • A' x k = InfinitesimalGaugeAlgebra.conjFactorDifferential b (e.directionalDeriv i (fun y => A y j) x - e.directionalDeriv j (fun y => A y i) x +
      InfinitesimalGaugeAlgebra.bracket (A x i) (A x j) - ∑ k, e.structureCoeff i j k x • A x k)
  simp only [hk, hx, map_sub, map_add, map_sum, map_smul, ((hA r s b).2.2.2.2.1 _ _).1]

theorem curvatureEquation_conj (hA : ConjFactorIsAutomorphism) (hc : P.IsConjFactorLift b cc) (t : GaugeFactor r s → ℝ) (hd : DifferentiableAt ℝ A x)
    (h : A' =ᶠ[𝓝 x] fun y => pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.conjFactorDifferential b) (A y)) (hΦ : Φ' x = cc (Φ x)) :
    P.curvatureResidual t e A' Φ' x = selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.conjFactorDifferential b) (P.curvatureResidual t e A Φ x) := by
  unfold QuaternionicRepresentation.curvatureResidual
  rw [selfDualCurvature_conj hA hd h, hΦ, scaledMomentMap_conj hc, map_sub]

theorem firstOrderOperator_conj (hc : P.IsConjFactorLift b cc) (h : A' x = pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.conjFactorDifferential b) (A x)) (hd : DifferentiableAt ℝ Φ x)
    (hΦ : Φ' =ᶠ[𝓝 x] fun y => cc (Φ y)) : P.chiralOperator e A' Φ' x = cc (P.chiralOperator e A Φ x) := by
  unfold QuaternionicRepresentation.chiralOperator covariantFirstOrderOperator
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [covariantDeriv_map_of_intertwines (Γ := P.positiveSpinorConnection e A) cc hd hΦ i fun w => ?_]
  · exact quaternionMul_conj hc _ _
  · show P.quaternionMul _ (cc w) + P.infinitesimalAction (A' x i) (cc w) = cc (P.quaternionMul _ w + P.infinitesimalAction (A x i) w)
    rw [apply_of_eq_cotangentTensorMap_conj h, quaternionMul_conj hc, infinitesimalAction_conj hc, map_add]

theorem adjointConnection_conj (hA : ConjFactorIsAutomorphism) (h : A' x = pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.conjFactorDifferential b) (A x)) (i : Fin 4) (w : InfinitesimalGaugeAlgebra r s) :
    adjointConnection A' x i (InfinitesimalGaugeAlgebra.conjFactorDifferential b w) = InfinitesimalGaugeAlgebra.conjFactorDifferential b (adjointConnection A x i w) := by
  show InfinitesimalGaugeAlgebra.bracket (A' x i) _ = InfinitesimalGaugeAlgebra.conjFactorDifferential b (InfinitesimalGaugeAlgebra.bracket (A x i) w)
  rw [apply_of_eq_cotangentTensorMap_conj h, ((hA r s b).2.2.2.2.1 _ _).1]

theorem linearizedGaugeAction_eq_zero_of_conj (hA : ConjFactorIsAutomorphism) (hc : P.IsConjFactorLift b cc) (h : A' x = pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.conjFactorDifferential b) (A x))
    (hΦ : Φ' x = cc (Φ x)) {ξ ξ' : RealFourSpace → InfinitesimalGaugeAlgebra r s} (hd : DifferentiableAt ℝ ξ x)
    (hξ : ξ' =ᶠ[𝓝 x] fun y => InfinitesimalGaugeAlgebra.conjFactorDifferential b (ξ y)) (h0 : P.infinitesimalGaugeAction e A Φ ξ x = 0) : P.infinitesimalGaugeAction e A' Φ' ξ' x = 0 := by
  have h1 : -covariantDeriv e (adjointConnection A) ξ x = 0 := congrArg WithLp.fst h0
  have h2 : P.infinitesimalAction (ξ x) (Φ x) = 0 := congrArg WithLp.snd h0
  refine withLp_prod_ext ?_ ?_
  · show -covariantDeriv e (adjointConnection A') ξ' x = 0
    rw [neg_eq_zero] at h1 ⊢
    ext1 i
    have h3 : covariantDerivAlong e (adjointConnection A) i ξ x = 0 := by rw [← covariantDeriv_apply, h1]; rfl
    rw [covariantDeriv_apply, covariantDeriv_map_of_intertwines (Γ := adjointConnection A) (InfinitesimalGaugeAlgebra.conjFactorDifferential b) hd hξ i (adjointConnection_conj hA h i), h3, map_zero]; rfl
  · show P.infinitesimalAction (ξ' x) (Φ' x) = 0
    rw [hξ.eq_of_nhds, hΦ, infinitesimalAction_conj hc, h2, map_zero]

theorem deformationOperator_fst_fst_conj (hA : ConjFactorIsAutomorphism) (hc : P.IsConjFactorLift b cc) (t : GaugeFactor r s → ℝ) (h : A' x = pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.conjFactorDifferential b) (A x))
    (hΦ : Φ' x = cc (Φ x)) {v v' : RealFourSpace → OrthogonalSum (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V} (hd : DifferentiableAt ℝ v x)
    (hv : v' =ᶠ[𝓝 x] fun y => orthogonalSumMap (oneFormMap (InfinitesimalGaugeAlgebra.conjFactorDifferential b)) cc (v y)) :
    (P.deformationOperator t e A' Φ' v' x).fst.fst = InfinitesimalGaugeAlgebra.conjFactorDifferential b (P.deformationOperator t e A Φ v x).fst.fst := by
  have hd1 : DifferentiableAt ℝ (fun y => (v y).fst) x := (orthogonalSumFst (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V).differentiableAt.comp x hd
  have hv1 : (fun y => (v' y).fst) =ᶠ[𝓝 x] fun y => pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.conjFactorDifferential b) (v y).fst :=
    hv.mono fun y hy => by show (v' y).fst = _; rw [hy]; rfl
  have hv2 : (v' x).snd = cc (v x).snd := by rw [hv.eq_of_nhds]; rfl
  have key : ∀ (Γ : Connection (InfinitesimalGaugeAlgebra r s)) (w : RealFourSpace → CotangentTensor (InfinitesimalGaugeAlgebra r s)),
      (codiffSelfDualOperator e Γ w x).fst = -∑ i, covariantDerivAlong e (Γ.cotangentTensor e) i w x i := fun Γ w => by
    show orthogonalSumFst _ _ (∑ i, codiffSelfDualSymbol (InfinitesimalGaugeAlgebra r s) i (covariantDerivAlong e (Γ.cotangentTensor e) i w x)) = _
    rw [map_sum, ← Finset.sum_neg_distrib]; rfl
  show (codiffSelfDualOperator e (adjointConnection A') (fun y => (v' y).fst) x).fst + -P.infinitesimalActionDual (Φ' x) (v' x).snd =
    InfinitesimalGaugeAlgebra.conjFactorDifferential b ((codiffSelfDualOperator e (adjointConnection A) (fun y => (v y).fst) x).fst + -P.infinitesimalActionDual (Φ x) (v x).snd)
  rw [key, key, hΦ, hv2, momentMap_conj hc, map_add, map_neg, map_neg, map_sum]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [covariantDeriv_map_of_intertwines (Γ := (adjointConnection A).cotangentTensor e) (pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.conjFactorDifferential b)) hd1 hv1 i
    (tensorConnection_cotangentTensorMap_comm _ i (adjointConnection_conj hA h i)), cotangentTensorMap_one_apply]

theorem gaugeTransformPotential_conj (hA : ConjFactorIsAutomorphism) (h : A' x = pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.conjFactorDifferential b) (A x)) {g g' : RealFourSpace → GaugeAmbientAlgebra r s}
    (hd : DifferentiableAt ℝ g x) (hg : g' =ᶠ[𝓝 x] fun y => GaugeAmbientAlgebra.conjFactor b (g y)) :
    gaugeTransform e g' A' x = pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.conjFactorDifferential b) (gaugeTransform e g A x) := by
  ext1 i
  rw [cotangentTensorMap_one_apply]
  show InfinitesimalGaugeAlgebra.adjointAction (g' x) (A' x i) - InfinitesimalGaugeAlgebra.ofGaugeAlgebra (e.directionalDeriv i g' x * star (g' x)) =
    InfinitesimalGaugeAlgebra.conjFactorDifferential b (InfinitesimalGaugeAlgebra.adjointAction (g x) (A x i) - InfinitesimalGaugeAlgebra.ofGaugeAlgebra (e.directionalDeriv i g x * star (g x)))
  have h1 : e.directionalDeriv i g' x = GaugeAmbientAlgebra.conjFactor b (e.directionalDeriv i g x) := by
    rw [Frame.directionalDeriv_congr hg]; exact Frame.directionalDeriv_continuousLinearMap (conjFactorCLM b) hd i
  rw [h1, hg.eq_of_nhds, apply_of_eq_cotangentTensorMap_conj h, map_sub, (hA r s b).2.2.2.2.2.1, ← ofAlg_conjFactor, (hA r s b).1,
    ((hA r s b).2.1 _).1]

theorem ker_of_ker_conjFactor (hA : ConjFactorIsAutomorphism) (hc : P.IsConjFactorLift b cc) {g : GaugeAmbientAlgebra r s} (h : P.IsIneffectiveCentral (1, 1, GaugeAmbientAlgebra.conjFactor b g)) :
    P.IsIneffectiveCentral (1, 1, g) := by
  obtain ⟨hm, hs, h1, -⟩ := hA r s b
  obtain ⟨k1, k2, k3, k4, k5⟩ := h
  have hu : GaugeAmbientAlgebra.conjFactor b g ∈ unitary (GaugeAmbientAlgebra r s) := by
    rw [Unitary.mem_iff] at k1 ⊢
    exact ⟨congrArg (fun z : SpinGaugeMonoid r s => z.2.2) k1.1, congrArg (fun z : SpinGaugeMonoid r s => z.2.2) k1.2⟩
  have hu' : g ∈ unitary (GaugeAmbientAlgebra r s) := by
    have := (hs _).2.2 hu
    rwa [(hs _).2.1] at this
  have hact : P.quaternionMul 1 * P.groupAction g = 1 := by
    ext1 v
    have k : P.quaternionMul 1 (P.groupAction (GaugeAmbientAlgebra.conjFactor b g) (cc v)) = cc v := congrArg (fun L : V →L[ℝ] V => L (cc v)) k4
    rw [action_conjFactor_conj hc, quaternionMul_conj hc] at k
    have := congrArg cc k
    rwa [conj_conj hc, conj_conj hc] at this
  refine ⟨?_, fun k => ?_, k3, hact, hact⟩
  · rw [Unitary.mem_iff] at hu' ⊢
    refine ⟨?_, ?_⟩
    · show ((star 1 * 1, star 1 * 1, star g * g) : SpinGaugeMonoid r s) = (1, 1, 1)
      rw [hu'.1]; simp
    · show ((1 * star 1, 1 * star 1, g * star g) : SpinGaugeMonoid r s) = (1, 1, 1)
      rw [hu'.2]; simp
  · have k6 : GaugeAmbientAlgebra.conjFactor b g * GaugeAmbientAlgebra.conjFactor b k.2.2 = GaugeAmbientAlgebra.conjFactor b k.2.2 * GaugeAmbientAlgebra.conjFactor b g :=
      congrArg (fun z : SpinGaugeMonoid r s => z.2.2) (k2 (1, 1, GaugeAmbientAlgebra.conjFactor b k.2.2))
    have k7 := congrArg (GaugeAmbientAlgebra.conjFactor b) k6
    rw [hm, hm, (hs _).2.1, (hs _).2.1] at k7
    show ((1 * k.1, 1 * k.2.1, g * k.2.2) : SpinGaugeMonoid r s) = (k.1 * 1, k.2.1 * 1, k.2.2 * g)
    rw [k7]; simp

end RealStructureConjugation
end MonopoleEquations
