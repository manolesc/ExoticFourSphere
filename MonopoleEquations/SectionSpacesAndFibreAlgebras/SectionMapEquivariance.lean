import MonopoleEquations.SectionSpacesAndFibreAlgebras.SectionMapConstruction
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentation
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations
namespace SectionMapExistence

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V}

omit [FiniteDimensional ℝ V] in
theorem gaugeComponent_mem_unitary {k : SpinGaugeMonoid r s} (hk : k ∈ unitary (SpinGaugeMonoid r s)) : k.2.2 ∈ unitary (GaugeAmbientAlgebra r s) :=
  ⟨congrArg (fun z : SpinGaugeMonoid r s => z.2.2) hk.1, congrArg (fun z : SpinGaugeMonoid r s => z.2.2) hk.2⟩

omit [FiniteDimensional ℝ V] in
theorem quaternion_groupAction_infinitesimalAction_comm (hP : P.IsQuaternionicUnitary) {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) (p : ℍ) (ξ : InfinitesimalGaugeAlgebra r s) :
    P.quaternionMul p * P.groupAction g * P.infinitesimalAction ξ = P.infinitesimalAction (InfinitesimalGaugeAlgebra.adjointAction g ξ) * (P.quaternionMul p * P.groupAction g) := by
  rw [mul_assoc, hP.groupAction_mul_infinitesimalAction hg, ← mul_assoc, ← hP.infinitesimalAction_mul_quaternionMul_comm, mul_assoc]

theorem cotangentTensorMap_comm_of_intertwines {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] (O : RealFourSpace →L[ℝ] RealFourSpace) {T T' : W →L[ℝ] W'}
    {κ : W →L[ℝ] W} {κ' : W' →L[ℝ] W'}
    (h : ∀ v, T' (κ v) = κ' (T v)) (u : CotangentTensor W) :
    pullbackTensorMap 1 T' (pullbackTensorMap O κ u) = pullbackTensorMap O κ' (pullbackTensorMap 1 T u) := by
  ext1 i
  rw [cotangentTensorMap_one_apply, cotangentTensorMap_apply, cotangentTensorMap_apply, map_sum]
  simp only [map_smul, h, cotangentTensorMap_one_apply]

omit [FiniteDimensional ℝ V] in
theorem adjointSymbol_sum_equivariant [Fact PrincipalSymbolEquivariance] (hP : P.IsQuaternionicUnitary) {k : SpinGaugeMonoid r s} (hk : k ∈ unitary (SpinGaugeMonoid r s))
    (ξ : CotangentTensor (InfinitesimalGaugeAlgebra r s)) (v : V) :
    ∑ i, P.adjointSymbol i (P.infinitesimalAction (pullbackTensorMap (leftRightMulCLM (star k.1) (star k.2.1)) (InfinitesimalGaugeAlgebra.adjointAction k.2.2) ξ i) (P.negativeAction k v)) =
      P.positiveAction k (∑ i, P.adjointSymbol i (P.infinitesimalAction (ξ i) v)) := by
  have h1 : ∀ ζ, P.infinitesimalAction.flip (P.negativeAction k v) (InfinitesimalGaugeAlgebra.adjointAction k.2.2 ζ) = P.negativeAction k (P.infinitesimalAction.flip v ζ) := fun ζ =>
    (congrArg (fun L : V →L[ℝ] V => L v) (quaternion_groupAction_infinitesimalAction_comm hP (gaugeComponent_mem_unitary hk) k.2.1 ζ)).symm
  have h2 := cotangentTensorMap_comm_of_intertwines (leftRightMulCLM (star k.1) (star k.2.1)) h1 ξ
  have h3 := congrArg (fun S => S (pullbackTensorMap 1 (P.infinitesimalAction.flip v) ξ)) ((Fact.out : PrincipalSymbolEquivariance).symbol_equivariant hP hk).2
  simp only [ContinuousLinearMap.comp_apply] at h3
  rw [← h2, principalSymbol_apply, principalSymbol_apply] at h3
  simpa only [cotangentTensorMap_one_apply, ContinuousLinearMap.flip_apply] using h3

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}

theorem fibreAlgebraCocycle_apply_intertwines [Fact FibreAlgebraOperationsContinuousLinear] [Fact BundleCocyclesOrthogonal] [Fact HasAssociatedBundleCocycles] (hP : P.IsQuaternionicUnitary) (B : LiftedPrincipalBundle P 𝒜) {a b : Fin 𝒜.numCharts}
    {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a b) (w : FibreAlgebra r s V) (v : V) :
    (B.fibreAlgebraCocycle a b x w).negativePart (B.negativeActionCocycle a b x v) = B.negativeActionCocycle a b x (w.negativePart v) ∧
    (B.fibreAlgebraCocycle a b x w).positivePart (B.positiveActionCocycle a b x v) = B.positiveActionCocycle a b x (w.positivePart v) := by
  rw [((Fact.out : BundleCocyclesOrthogonal) X 𝒜 r s V P hP B).2.2.2.2.2 a b x hx w]
  have hA : B.HasOrthogonalAssociatedCocycles B.negativeActionCocycle := ‹Fact HasAssociatedBundleCocycles›.out B.negativeActionCocycle hP
  obtain ⟨hm, hp⟩ := negativePart_mk_and_positivePart_mk hP (SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x) (B.adjointCocycle a b x) (B.positiveActionCocycle a b x) (B.negativeActionCocycle a b x)
  generalize FibreAlgebra.mk (SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x) (B.adjointCocycle a b x) (B.positiveActionCocycle a b x) (B.negativeActionCocycle a b x) = K at hm hp
  obtain ⟨s1, s2⟩ := star_leftInverse_of_isometry hP K
  refine ⟨?_, ?_⟩
  · rw [(negativePart_mul_and_positivePart_mul hP _ _).1, (negativePart_mul_and_positivePart_mul hP _ _).1]
    have := s1 (fun v => by rw [hm]; exact hA.negativeActionCocycle_isOrthogonalCocycle.norm_apply_eq a b x hx v) v
    rw [hm] at this
    change K.negativePart (w.negativePart (K.star.negativePart (B.negativeActionCocycle a b x v))) = _
    rw [this, hm]
  · rw [(negativePart_mul_and_positivePart_mul hP _ _).2, (negativePart_mul_and_positivePart_mul hP _ _).2]
    have := s2 (fun v => by rw [hp]; exact hA.positiveActionCocycle_isOrthogonalCocycle.norm_apply_eq a b x hx v) v
    rw [hp] at this
    change K.positivePart (w.positivePart (K.star.positivePart (B.positiveActionCocycle a b x v))) = _
    rw [this, hp]

theorem configCocycle_adjointSymbol_sum_equivariant [Fact PrincipalSymbolEquivariance] (hP : P.IsQuaternionicUnitary) (B : LiftedPrincipalBundle P 𝒜) {a b : Fin 𝒜.numCharts}
    {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a b) (u : ConfigurationFibre r s V) (v : V) :
    -∑ i, P.adjointSymbol i (P.infinitesimalAction ((B.configCocycle a b x u).fst i) (B.negativeActionCocycle a b x v)) =
      B.positiveActionCocycle a b x (-∑ i, P.adjointSymbol i (P.infinitesimalAction (u.fst i) v)) := by
  rw [map_neg]
  exact congrArg Neg.neg (adjointSymbol_sum_equivariant hP (B.liftedTransition_mem_unitary a b x hx) u.fst v)

end SectionMapExistence
end MonopoleEquations
