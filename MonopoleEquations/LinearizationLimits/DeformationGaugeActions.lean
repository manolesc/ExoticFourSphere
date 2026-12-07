import MonopoleEquations.LinearizationLimits.DeformationOperatorEstimates
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace WordValueGaugeNaturality
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
  [InnerProductSpace ℝ W']
@[simp] theorem orthogonalSumMk_fst (u : W) (v : W') : (orthogonalSumMk u v).fst = u := rfl
@[simp] theorem orthogonalSumMk_snd (u : W) (v : W') : (orthogonalSumMk u v).snd = v := rfl
theorem orthogonalSum_ext {p q : OrthogonalSum W W'} (h1 : p.fst = q.fst) (h2 : p.snd = q.snd) : p = q :=
  WithLp.ofLp_injective 2 (Prod.ext h1 h2)
theorem firstOrderOperator_congr_of_eventuallyEq {e : Frame} {Γ : Connection W} {γ : Fin 4 → W →L[ℝ] W'} {u u' : RealFourSpace → W} {x : RealFourSpace}
    (h : u =ᶠ[𝓝 x] u') : covariantFirstOrderOperator e Γ γ u x = covariantFirstOrderOperator e Γ γ u' x := by
  simp only [covariantFirstOrderOperator, covariantDerivAlong, Frame.directionalDeriv, h.fderiv_eq, h.eq_of_nhds]
end

def deformationDomainAction (P : QuaternionicRepresentation r s V) (k : SpinGaugeMonoid r s) (u : DeformationDomainFiber r s V) : DeformationDomainFiber r s V :=
  orthogonalSumMk (P.positiveAction k u.fst) (orthogonalSumMk (InfinitesimalGaugeAlgebra.adjointAction k.2.2 u.snd.fst) (selfDualTensorMap k.1 (InfinitesimalGaugeAlgebra.adjointAction k.2.2) u.snd.snd))
def deformationTargetAction (P : QuaternionicRepresentation r s V) (k : SpinGaugeMonoid r s) (χ : DeformationTargetFiber r s V) : DeformationTargetFiber r s V :=
  orthogonalSumMk (P.negativeAction k χ.fst) (pullbackTensorMap (leftRightMulCLM (star k.1) (star k.2.1)) (InfinitesimalGaugeAlgebra.adjointAction k.2.2) χ.snd)

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

theorem positiveFieldCocycle_apply (B : LiftedPrincipalBundle P 𝒜) (a b : Fin 𝒜.numCharts) (x : RealFourSpace) (u : DeformationDomainFiber r s V) :
    B.positiveFieldCocycle a b x u = deformationDomainAction P (B.liftedTransition a b x) u := rfl
theorem negativeFieldCocycle_apply (B : LiftedPrincipalBundle P 𝒜) (a b : Fin 𝒜.numCharts) (x : RealFourSpace) (χ : DeformationTargetFiber r s V) :
    B.negativeFieldCocycle a b x χ = deformationTargetAction P (B.liftedTransition a b x) χ := rfl

variable [FiniteDimensional ℝ V]

theorem ad_mul_of_mem_unitary [Fact DeformationOperatorLocalCalculus] (hP : P.IsQuaternionicUnitary) {g h : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s))
    (hh : h ∈ unitary (GaugeAmbientAlgebra r s)) : InfinitesimalGaugeAlgebra.adjointAction (g * h) = InfinitesimalGaugeAlgebra.adjointAction g ∘L InfinitesimalGaugeAlgebra.adjointAction h := by
  have D := (Fact.out (p := DeformationOperatorLocalCalculus)) r s V P (fun _ => 0) hP
  beta_reduce at D
  ext1 ξ
  have := congrArg (fun w : DeformationDomainFiber r s V => w.snd.fst)
    (((D.2.2.2.2.2.2.1 g hg).2.2 h hh).1 (orthogonalSumMk 0 (orthogonalSumMk ξ 0)))
  simpa [QuaternionicRepresentation.positiveGaugeAction] using this

theorem positiveGaugeAction_deformationDomainAction [Fact DeformationOperatorLocalCalculus] [Fact FieldEquationTransitionCovariance] (hP : P.IsQuaternionicUnitary) {k k' : SpinGaugeMonoid r s} {ga gb : GaugeAmbientAlgebra r s}
    (h1 : k'.1 = k.1) (hk : k.2.2 ∈ unitary (GaugeAmbientAlgebra r s)) (hk' : k'.2.2 ∈ unitary (GaugeAmbientAlgebra r s))
    (ha : ga ∈ unitary (GaugeAmbientAlgebra r s)) (hb : gb ∈ unitary (GaugeAmbientAlgebra r s)) (hm : ga * k.2.2 = k'.2.2 * gb)
    (u : DeformationDomainFiber r s V) : P.positiveGaugeAction ga (deformationDomainAction P k u) = deformationDomainAction P k' (P.positiveGaugeAction gb u) := by
  have TE : FieldEquationTransitionCovariance := Fact.out
  have hAd : InfinitesimalGaugeAlgebra.adjointAction ga ∘L InfinitesimalGaugeAlgebra.adjointAction k.2.2 = InfinitesimalGaugeAlgebra.adjointAction k'.2.2 ∘L InfinitesimalGaugeAlgebra.adjointAction gb := by
    rw [← ad_mul_of_mem_unitary hP ha hk, ← ad_mul_of_mem_unitary hP hk' hb, hm]
  refine orthogonalSum_ext ?_ (orthogonalSum_ext ?_ ?_)
  · simp only [QuaternionicRepresentation.positiveGaugeAction, deformationDomainAction, orthogonalSumMk_fst, QuaternionicRepresentation.positiveAction, ContinuousLinearMap.mul_apply, h1]
    rw [← ContinuousLinearMap.mul_apply (P.groupAction ga), hP.groupAction_commute_quaternionMul, ContinuousLinearMap.mul_apply,
      ← ContinuousLinearMap.mul_apply (P.groupAction ga), ← hP.groupAction_mul, hm, hP.groupAction_mul]; rfl
  · simp only [QuaternionicRepresentation.positiveGaugeAction, deformationDomainAction, orthogonalSumMk_fst, orthogonalSumMk_snd]
    exact congrArg (fun L : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s => L u.snd.fst) hAd
  · simp only [QuaternionicRepresentation.positiveGaugeAction, deformationDomainAction, orthogonalSumMk_snd, h1]
    rw [← ContinuousLinearMap.comp_apply, (TE.selfDualTensorMap_comp _ _ _ _).1, ← ContinuousLinearMap.comp_apply,
      (TE.selfDualTensorMap_comp _ _ _ _).1, one_mul, mul_one, hAd]

theorem negativeGaugeAction_deformationTargetAction [Fact DeformationOperatorLocalCalculus] [Fact LocalIsometryNaturality] (hP : P.IsQuaternionicUnitary) {k k' : SpinGaugeMonoid r s} {ga gb : GaugeAmbientAlgebra r s}
    (h1 : k'.1 = k.1) (h2 : k'.2.1 = k.2.1) (hk : k.2.2 ∈ unitary (GaugeAmbientAlgebra r s))
    (hk' : k'.2.2 ∈ unitary (GaugeAmbientAlgebra r s))
    (ha : ga ∈ unitary (GaugeAmbientAlgebra r s)) (hb : gb ∈ unitary (GaugeAmbientAlgebra r s)) (hm : ga * k.2.2 = k'.2.2 * gb)
    (χ : DeformationTargetFiber r s V) : P.negativeGaugeAction ga (deformationTargetAction P k χ) = deformationTargetAction P k' (P.negativeGaugeAction gb χ) := by
  have IA : LocalIsometryNaturality := Fact.out
  have hAd : InfinitesimalGaugeAlgebra.adjointAction ga ∘L InfinitesimalGaugeAlgebra.adjointAction k.2.2 = InfinitesimalGaugeAlgebra.adjointAction k'.2.2 ∘L InfinitesimalGaugeAlgebra.adjointAction gb := by
    rw [← ad_mul_of_mem_unitary hP ha hk, ← ad_mul_of_mem_unitary hP hk' hb, hm]
  refine orthogonalSum_ext ?_ ?_
  · simp only [QuaternionicRepresentation.negativeGaugeAction, deformationTargetAction, orthogonalSumMk_fst, QuaternionicRepresentation.negativeAction, ContinuousLinearMap.mul_apply, h2]
    rw [← ContinuousLinearMap.mul_apply (P.groupAction ga), hP.groupAction_commute_quaternionMul, ContinuousLinearMap.mul_apply,
      ← ContinuousLinearMap.mul_apply (P.groupAction ga), ← hP.groupAction_mul, hm, hP.groupAction_mul]; rfl
  · simp only [QuaternionicRepresentation.negativeGaugeAction, deformationTargetAction, orthogonalSumMk_snd, h1, h2]
    rw [← ContinuousLinearMap.comp_apply, (IA.cotangentTensorMap_comp _ _ _ _).1, ← ContinuousLinearMap.comp_apply,
      (IA.cotangentTensorMap_comp _ _ _ _).1, ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp, hAd]

theorem groupAction_positiveAction (hP : P.IsQuaternionicUnitary) {k k' : SpinGaugeMonoid r s} {ga gb : GaugeAmbientAlgebra r s} (h1 : k'.1 = k.1)
    (hm : ga * k.2.2 = k'.2.2 * gb) (v : V) : P.groupAction ga (P.positiveAction k v) = P.positiveAction k' (P.groupAction gb v) := by
  simp only [QuaternionicRepresentation.positiveAction, ContinuousLinearMap.mul_apply, h1]
  rw [← ContinuousLinearMap.mul_apply (P.groupAction ga), hP.groupAction_commute_quaternionMul, ContinuousLinearMap.mul_apply,
    ← ContinuousLinearMap.mul_apply (P.groupAction ga), ← hP.groupAction_mul, hm, hP.groupAction_mul]; rfl

theorem deformationOperator_congr_of_eventuallyEq (e : Frame) (A : GaugePotential r s) {u u' : RealFourSpace → DeformationDomainFiber r s V} {x : RealFourSpace} (h : u =ᶠ[𝓝 x] u') :
    P.unperturbedDeformationOperator e A u x = P.unperturbedDeformationOperator e A u' x := by
  have h1 : (fun y => (u y).fst) =ᶠ[𝓝 x] (fun y => (u' y).fst) := h.mono fun y hy => by simp only [hy]
  have h2 : (fun y => (u y).snd) =ᶠ[𝓝 x] (fun y => (u' y).snd) := h.mono fun y hy => by simp only [hy]
  simp only [QuaternionicRepresentation.unperturbedDeformationOperator, QuaternionicRepresentation.chiralOperator, QuaternionicRepresentation.codiffSelfDualAdjoint, Pi.neg_apply, firstOrderOperator_congr_of_eventuallyEq h1, firstOrderOperator_congr_of_eventuallyEq h2]

theorem adjointChiralCodiffOperator_congr_of_eventuallyEq (e : Frame) (A : GaugePotential r s) {u u' : RealFourSpace → DeformationTargetFiber r s V} {x : RealFourSpace} (h : u =ᶠ[𝓝 x] u') :
    P.adjointChiralCodiffOperator e A u x = P.adjointChiralCodiffOperator e A u' x := by
  have h1 : (fun y => (u y).fst) =ᶠ[𝓝 x] (fun y => (u' y).fst) := h.mono fun y hy => by simp only [hy]
  have h2 : (fun y => (u y).snd) =ᶠ[𝓝 x] (fun y => (u' y).snd) := h.mono fun y hy => by simp only [hy]
  simp only [QuaternionicRepresentation.adjointChiralCodiffOperator, QuaternionicRepresentation.chiralOperatorAdjoint, codiffSelfDualOperator, Pi.neg_apply, firstOrderOperator_congr_of_eventuallyEq h1, firstOrderOperator_congr_of_eventuallyEq h2]

theorem deformationOperator_congr_potential [Fact DeformationOperatorLocalCalculus] (hP : P.IsQuaternionicUnitary) (e : Frame) {A A' : GaugePotential r s} (u : RealFourSpace → DeformationDomainFiber r s V)
    {x : RealFourSpace} (h : A x = A' x) : P.unperturbedDeformationOperator e A u x = P.unperturbedDeformationOperator e A' u x := by
  have D := (Fact.out (p := DeformationOperatorLocalCalculus)) r s V P (fun _ => 0) hP
  obtain ⟨Lp, Lm, Cp, Cm, -, hC⟩ := D.2.2.2.2.1
  have h4 := (D.2.2.2.1 e A (A' - A) x).2.1 u
  rw [add_sub_cancel] at h4
  rw [h4, Pi.sub_apply, h, sub_self, ← (hC 0).1, map_zero, zero_apply, add_zero]

theorem adjointChiralCodiffOperator_congr_potential [Fact DeformationOperatorLocalCalculus] (hP : P.IsQuaternionicUnitary) (e : Frame) {A A' : GaugePotential r s} (u : RealFourSpace → DeformationTargetFiber r s V)
    {x : RealFourSpace} (h : A x = A' x) : P.adjointChiralCodiffOperator e A u x = P.adjointChiralCodiffOperator e A' u x := by
  have D := (Fact.out (p := DeformationOperatorLocalCalculus)) r s V P (fun _ => 0) hP
  obtain ⟨Lp, Lm, Cp, Cm, -, hC⟩ := D.2.2.2.2.1
  have h4 := (D.2.2.2.1 e A (A' - A) x).2.2 u
  rw [add_sub_cancel] at h4
  rw [h4, Pi.sub_apply, h, sub_self, ← (hC 0).2, map_zero, zero_apply, add_zero]

end WordValueGaugeNaturality
end MonopoleEquations
