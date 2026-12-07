import MonopoleEquations.LinearizationLimits.DeformationOperatorEstimates
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

section
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
structure IsQuotientOrthogonalRep (P : QuaternionicRepresentation r s V) (ρ : SpinGaugeMonoid r s → W →L[ℝ] W) : Prop where
  contDiff : ContDiff ℝ ∞ ρ
  map_one : ρ 1 = 1
  map_mul : ∀ k ∈ unitary (SpinGaugeMonoid r s), ∀ k' ∈ unitary (SpinGaugeMonoid r s), ρ (k * k') = ρ k * ρ k'
  norm_map : ∀ k ∈ unitary (SpinGaugeMonoid r s), ∀ w, ‖ρ k w‖ = ‖w‖
  eq_one_of_isIneffectiveCentral : ∀ z, P.IsIneffectiveCentral z → ρ z = 1
def LiftedPrincipalBundle.associatedCocycle (B : LiftedPrincipalBundle P 𝒜) (ρ : SpinGaugeMonoid r s → W →L[ℝ] W) : TransitionCocycle 𝒜 W := fun a b x => ρ (B.liftedTransition a b x)
def gaugeAction (ρ : SpinGaugeMonoid r s → W →L[ℝ] W) (g : GaugeAmbientAlgebra r s) (w : W) : W := ρ (1, 1, g) w
def FiniteAtlas.VanishesOn (𝒜 : FiniteAtlas X) (O : Set X) (u : 𝒜.LocalFamily W) : Prop := ∀ a, ∀ x ∈ 𝒜.chartTargetOver O a, u a x = 0
def FiniteAtlas.VanishesNear (𝒜 : FiniteAtlas X) (S : Finset X) (u : 𝒜.LocalFamily W) : Prop := ∃ O, IsOpen O ∧ ↑S ⊆ O ∧ 𝒜.VanishesOn O u
def TendstoVanishingNearSections {ι : Type} (l : Filter ι) {B : LiftedPrincipalBundle P 𝒜} (S : Finset X) (g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s))
    (ρ : SpinGaugeMonoid r s → W →L[ℝ] W) (Bn : ι → B.EquivalentOffFinite) (σn : ι → 𝒜.LocalFamily W) (σ : 𝒜.LocalFamily W) : Prop :=
  (∃ O, IsOpen O ∧ ↑S ⊆ O ∧ ∀ᶠ n in l, σn n ∈ ((Bn n).1.associatedCocycle ρ).smoothSections ∧ 𝒜.VanishesOn O (σn n)) ∧
    TendstoSectionsModGauge l S g (gaugeAction ρ) σn σ
end
def gaugeAdjointAction (k : SpinGaugeMonoid r s) : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s := InfinitesimalGaugeAlgebra.adjointAction k.2.2
def selfDualTensorAction (k : SpinGaugeMonoid r s) : SelfDualTensor (InfinitesimalGaugeAlgebra r s) →L[ℝ] SelfDualTensor (InfinitesimalGaugeAlgebra r s) := selfDualTensorMap k.1 (InfinitesimalGaugeAlgebra.adjointAction k.2.2)
def cotangentTensorAction (k : SpinGaugeMonoid r s) : CotangentTensor (InfinitesimalGaugeAlgebra r s) →L[ℝ] CotangentTensor (InfinitesimalGaugeAlgebra r s) :=
  pullbackTensorMap (leftRightMulCLM (star k.1) (star k.2.1)) (InfinitesimalGaugeAlgebra.adjointAction k.2.2)
def QuaternionicRepresentation.domainFiberTangentAction (P : QuaternionicRepresentation r s V) (k : SpinGaugeMonoid r s) : DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V :=
  orthogonalSumProd (P.positiveAction k ∘L orthogonalSumFst _ _) (orthogonalSumProd (gaugeAdjointAction k ∘L orthogonalSumFst _ _) (selfDualTensorAction k ∘L orthogonalSumSnd _ _) ∘L orthogonalSumSnd _ _)
def QuaternionicRepresentation.targetFiberTangentAction (P : QuaternionicRepresentation r s V) (k : SpinGaugeMonoid r s) : DeformationTargetFiber r s V →L[ℝ] DeformationTargetFiber r s V :=
  orthogonalSumProd (P.negativeAction k ∘L orthogonalSumFst _ _) (cotangentTensorAction k ∘L orthogonalSumSnd _ _)
def QuaternionicRepresentation.configurationFibreAction (P : QuaternionicRepresentation r s V) (k : SpinGaugeMonoid r s) : ConfigurationFibre r s V →L[ℝ] ConfigurationFibre r s V :=
  orthogonalSumProd (cotangentTensorAction k ∘L orthogonalSumFst _ _) (P.positiveAction k ∘L orthogonalSumSnd _ _)
def QuaternionicRepresentation.equationFibreAction (P : QuaternionicRepresentation r s V) (k : SpinGaugeMonoid r s) : EquationFibre r s V →L[ℝ] EquationFibre r s V :=
  orthogonalSumProd (selfDualTensorAction k ∘L orthogonalSumFst _ _) (P.negativeAction k ∘L orthogonalSumSnd _ _)
def QuaternionicRepresentation.gaugeSumNegativeAction (P : QuaternionicRepresentation r s V) (k : SpinGaugeMonoid r s) :
    OrthogonalSum (OrthogonalSum (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s))) V →L[ℝ] OrthogonalSum (OrthogonalSum (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s))) V :=
  orthogonalSumProd (orthogonalSumProd (gaugeAdjointAction k ∘L orthogonalSumFst _ _) (selfDualTensorAction k ∘L orthogonalSumSnd _ _) ∘L orthogonalSumFst _ _) (P.negativeAction k ∘L orthogonalSumSnd _ _)

def StandardRepresentationsCompatible : Prop := ForallMetric fun r s V _ _ _ _ _ _ _ P 𝒜 B _ =>
  (IsQuotientOrthogonalRep P (gaugeAdjointAction (r := r) (s := s)) ∧ IsQuotientOrthogonalRep P (selfDualTensorAction (r := r) (s := s)) ∧ IsQuotientOrthogonalRep P (cotangentTensorAction (r := r) (s := s)) ∧
    IsQuotientOrthogonalRep P P.positiveAction ∧ IsQuotientOrthogonalRep P P.negativeAction ∧ IsQuotientOrthogonalRep P P.domainFiberTangentAction ∧ IsQuotientOrthogonalRep P P.targetFiberTangentAction ∧ IsQuotientOrthogonalRep P P.configurationFibreAction ∧ IsQuotientOrthogonalRep P P.equationFibreAction ∧
    IsQuotientOrthogonalRep P P.gaugeSumNegativeAction) ∧
  (B.associatedCocycle gaugeAdjointAction = B.adjointCocycle ∧ B.associatedCocycle selfDualTensorAction = B.selfDualCocycle B.adjointCocycle ∧ B.associatedCocycle cotangentTensorAction = B.cotangentAdjointCocycle ∧ B.associatedCocycle P.positiveAction = B.positiveActionCocycle ∧ B.associatedCocycle P.negativeAction = B.negativeActionCocycle ∧
    B.associatedCocycle P.domainFiberTangentAction = B.positiveFieldCocycle ∧ B.associatedCocycle P.targetFiberTangentAction = B.negativeFieldCocycle ∧ B.associatedCocycle P.configurationFibreAction = B.configCocycle ∧ B.associatedCocycle P.equationFibreAction = B.equationCocycle ∧
    B.associatedCocycle P.gaugeSumNegativeAction = (B.adjointCocycle.orthogonalSum (B.selfDualCocycle B.adjointCocycle)).orthogonalSum B.negativeActionCocycle) ∧
  (gaugeAction P.domainFiberTangentAction = P.positiveGaugeAction ∧ gaugeAction P.targetFiberTangentAction = P.negativeGaugeAction ∧ (gaugeAction P.positiveAction = fun g v => P.groupAction g v) ∧ (gaugeAction P.negativeAction = fun g v => P.groupAction g v) ∧
    (gaugeAction gaugeAdjointAction = fun (g : GaugeAmbientAlgebra r s) ξ => InfinitesimalGaugeAlgebra.adjointAction g ξ) ∧ (gaugeAction selfDualTensorAction = fun (g : GaugeAmbientAlgebra r s) w => selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction g) w) ∧
    (gaugeAction cotangentTensorAction = fun (g : GaugeAmbientAlgebra r s) w => pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction g) w) ∧
    (gaugeAction P.configurationFibreAction = fun g u => orthogonalSumMk (pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction g) u.fst) (P.groupAction g u.snd)) ∧
    (gaugeAction P.equationFibreAction = fun g u => orthogonalSumMk (selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction g) u.fst) (P.groupAction g u.snd)) ∧
    gaugeAction P.gaugeSumNegativeAction = fun g u => orthogonalSumMk (orthogonalSumMk (InfinitesimalGaugeAlgebra.adjointAction g u.fst.fst) (selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction g) u.fst.snd)) (P.groupAction g u.snd)) ∧
  ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] (ρ : SpinGaugeMonoid r s → W →L[ℝ] W),
    IsQuotientOrthogonalRep P ρ → (B.associatedCocycle ρ).IsOrthogonalCocycle

def ForallTendstoModGauge (Q : ∀ (r s : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (X : Type) [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X] (P : QuaternionicRepresentation r s V) (𝒜 : FiniteAtlas X)
    (B : LiftedPrincipalBundle P 𝒜) (_ : ℝ → CompatibleMetric B) (ι : Type) (_ : Ultrafilter ι) (_ : ι → B.EquivalentOffFinite) (_ : ι → ℝ)
    (_ : ι → Configuration 𝒜 r s V) (_ : B.EquivalentOffFinite) (_ : ℝ) (_ : Configuration 𝒜 r s V) (_ : Finset X), (ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)) → Prop) :
    Prop :=
  ForallSmoothMetricPath fun r s V _ _ _ X _ _ _ P 𝒜 B M => ∀ (ι : Type) (l : Ultrafilter ι) Bn tn cn B' t' c' S g,
    TendstoModGaugeOffFinite (l : Filter ι) M Bn tn cn B' t' c' S g →
    (∀ᶠ n in (l : Filter ι), tn n ∈ Icc (-1 : ℝ) 2 ∧ ((Bn n).metric M (tn n)).IsSmoothConfiguration (cn n)) →
    Q r s V X P 𝒜 B M ι l Bn tn cn B' t' c' S g

def ExistsTransportedSectionSequence : Prop := ForallTendstoModGauge fun r s _ _ _ _ _ _ _ _ P 𝒜 _ _ _ l Bn _ _ B' _ _ S g =>
  ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (ρ : SpinGaugeMonoid r s → W →L[ℝ] W), IsQuotientOrthogonalRep P ρ →
  ∀ σ ∈ (B'.1.associatedCocycle ρ).smoothSections, 𝒜.VanishesNear S σ → ∃ σn, TendstoVanishingNearSections l S g ρ Bn σn σ
def IntegralTendstoOfBoundedConvergence : Prop := ForallSmoothMetricPath fun _ _ _ _ _ _ X _ _ _ _ 𝒜 _ M => ∀ (ι : Type) (l : Ultrafilter ι) (tn : ι → ℝ) t'
  (S : Finset X) (f : ι → 𝒜.LocalFamily ℝ) (f' : 𝒜.LocalFamily ℝ) (C : ℝ), Tendsto tn l (𝓝 t') → 𝒜.IsContinuous f' →
  (∀ᶠ n in (l : Filter ι), 𝒜.IsContinuous (f n) ∧ 𝒜.IsNormBoundedBy (f n) C) →
  (∀ a, ∀ K ⊆ 𝒜.chartTargetOver (↑S)ᶜ a, IsCompact K → TendstoUniformlyOn (fun n => f n a) (f' a) l K) →
  Tendsto (fun n => (M (tn n)).frameGeometry.integral (f n)) l (𝓝 ((M t').frameGeometry.integral f'))
def ConvergentSectionsCalculus : Prop := ForallTendstoModGauge fun r s _ _ _ _ X _ _ _ P 𝒜 _ M ι l Bn tn _ B' t' _ S g =>
  ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (ρ : SpinGaugeMonoid r s → W →L[ℝ] W), IsQuotientOrthogonalRep P ρ →
  ∀ (u : ι → 𝒜.LocalFamily W) u', (∀ᶠ n in (l : Filter ι), ((Bn n).1.associatedCocycle ρ).IsSmoothSection (u n)) → (B'.1.associatedCocycle ρ).IsSmoothSection u' →
    TendstoSectionsModGauge l S g (gaugeAction ρ) u u' →
    (∀ C, (∀ᶠ n in (l : Filter ι), 𝒜.IsNormBoundedBy (u n) C) → 𝒜.IsNormBoundedBy u' C) ∧
    (∀ O : Set X, IsOpen O → ↑S ⊆ O → (∀ᶠ n in (l : Filter ι), 𝒜.VanishesOn O (u n)) →
      𝒜.VanishesOn O u' ∧ ∃ C, ∀ᶠ n in (l : Filter ι), 𝒜.IsNormBoundedBy (u n) C) ∧
    (∀ (c : ι → ℝ) c', Tendsto c l (𝓝 c') → TendstoSectionsModGauge l S g (gaugeAction ρ) (fun n => c n • u n) (c' • u')) ∧
    ∀ (v : ι → 𝒜.LocalFamily W) v', (∀ᶠ n in (l : Filter ι), ((Bn n).1.associatedCocycle ρ).IsSmoothSection (v n)) → (B'.1.associatedCocycle ρ).IsSmoothSection v' →
      TendstoSectionsModGauge l S g (gaugeAction ρ) v v' → TendstoSectionsModGauge l S g (gaugeAction ρ) (fun n => u n + v n) (u' + v') ∧
      TendstoSectionsModGauge l S g (gaugeAction ρ) (fun n => u n - v n) (u' - v') ∧
      ∀ C, (∀ᶠ n in (l : Filter ι), 𝒜.IsNormBoundedBy (u n) C ∧ 𝒜.IsNormBoundedBy (v n) C) →
        Tendsto (fun n => (M (tn n)).l2Inner (u n) (v n)) l (𝓝 ((M t').l2Inner u' v')) ∧
        Tendsto (fun n => (M (tn n)).l2NormSq (u n - v n)) l (𝓝 ((M t').l2NormSq (u' - v')))
def LimitIsSmoothSection : Prop := ForallTendstoModGauge fun r s _ _ _ _ _ _ _ _ P 𝒜 _ _ ι l Bn _ _ B' _ _ S g =>
  ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (ρ : SpinGaugeMonoid r s → W →L[ℝ] W), IsQuotientOrthogonalRep P ρ →
  ∀ (u : ι → 𝒜.LocalFamily W) u', (∀ᶠ n in (l : Filter ι), ((Bn n).1.associatedCocycle ρ).IsSmoothSection (u n)) → 𝒜.IsSmooth u' →
    TendstoSectionsModGauge l S g (gaugeAction ρ) u u' → (B'.1.associatedCocycle ρ).IsSmoothSection u' ∧
    ∀ u'', 𝒜.IsSmooth u'' → TendstoSectionsModGauge l S g (gaugeAction ρ) u u'' → 𝒜.EqOnTargets u'' u'
def OperatorsTendstoModGauge : Prop := ForallTendstoModGauge fun r s V _ _ _ _ _ _ _ P 𝒜 _ M ι l _ tn cn _ t' c' S g =>
  TendstoSectionsModGauge l S g (gaugeAction selfDualTensorAction) (fun n => (M (tn n)).localSelfDualCurvature (cn n).potential) ((M t').localSelfDualCurvature c'.potential) ∧
  (∀ (u : ι → 𝒜.LocalFamily (DeformationDomainFiber r s V)) u', (∀ᶠ n in (l : Filter ι), 𝒜.IsSmooth (u n)) → TendstoSectionsModGauge l S g (gaugeAction P.domainFiberTangentAction) u u' →
    TendstoSectionsModGauge l S g (gaugeAction P.targetFiberTangentAction) (fun n => (M (tn n)).localDeformationOperator (cn n).potential (u n)) ((M t').localDeformationOperator c'.potential u') ∧
    ∀ a, TendstoSmoothLocally l (𝒜.chartTargetOver (↑S)ᶜ a) (fun n x => ‖(M (tn n)).localCovariantDeriv (cn n).potential (u n) a x‖ ^ 2)
      fun x => ‖(M t').localCovariantDeriv c'.potential u' a x‖ ^ 2) ∧
  (∀ (u : ι → 𝒜.LocalFamily (DeformationTargetFiber r s V)) u', (∀ᶠ n in (l : Filter ι), 𝒜.IsSmooth (u n)) → TendstoSectionsModGauge l S g (gaugeAction P.targetFiberTangentAction) u u' →
    TendstoSectionsModGauge l S g (gaugeAction P.domainFiberTangentAction) (fun n => (M (tn n)).localDeformationAdjoint (cn n).potential (u n)) ((M t').localDeformationAdjoint c'.potential u')) ∧
  (∀ (u : ι → 𝒜.LocalFamily V) u', (∀ᶠ n in (l : Filter ι), 𝒜.IsSmooth (u n)) → TendstoSectionsModGauge l S g (gaugeAction P.positiveAction) u u' →
    TendstoSectionsModGauge l S g (gaugeAction P.negativeAction) (fun n a => P.chiralOperator ((M (tn n)).frame a) ((cn n).potential a) (u n a))
      (fun a => P.chiralOperator ((M t').frame a) (c'.potential a) (u' a)) ∧
    TendstoSectionsModGauge l S g (gaugeAction P.positiveAction) (fun n a => P.chiralOperatorAdjoint ((M (tn n)).frame a) ((cn n).potential a) (u n a))
      fun a => P.chiralOperatorAdjoint ((M t').frame a) (c'.potential a) (u' a)) ∧
  ∀ (τ : ι → GaugeFactor r s → ℝ) τ' (Ψ : ι → 𝒜.LocalFamily V) Ψ' (u : ι → 𝒜.LocalFamily (ConfigurationFibre r s V)) u', Tendsto τ l (𝓝 τ') →
    TendstoSectionsModGauge l S g (gaugeAction P.positiveAction) Ψ Ψ' →
    TendstoSectionsModGauge l S g (gaugeAction selfDualTensorAction) (fun n a x => P.scaledMomentMap (τ n) (Ψ n a x) (Ψ n a x)) (fun a x => P.scaledMomentMap τ' (Ψ' a x) (Ψ' a x)) ∧
    ((∀ᶠ n in (l : Filter ι), 𝒜.IsSmooth (u n)) → TendstoSectionsModGauge l S g (gaugeAction P.configurationFibreAction) u u' →
      TendstoSectionsModGauge l S g (gaugeAction P.gaugeSumNegativeAction) (fun n a => P.deformationOperator (τ n) ((M (tn n)).frame a) ((cn n).potential a) (Ψ n a) (u n a))
        fun a => P.deformationOperator τ' ((M t').frame a) (c'.potential a) (Ψ' a) (u' a))
def PointsHaveZeroCapacity : Prop := ForallMetric fun _ _ _ _ _ _ X _ _ _ _ 𝒜 _ M => ∀ (S : Finset X), ∀ ε > 0, ∃ β : X → ℝ,
  ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ β ∧ (∀ q, 0 ≤ β q ∧ β q ≤ 1) ∧ (∃ O, IsOpen O ∧ ↑S ⊆ O ∧ ∀ q ∈ O, β q = 0) ∧
  M.l2NormSq (𝒜.localize fun q => 1 - β q) ≤ ε ∧ M.l2NormSq (fun a => covariantDeriv (M.frame a) (0 : Connection ℝ) (𝒜.localize β a)) ≤ ε
def TendstoL2ZeroOfWeaklyNullOffFinite : Prop := ForallTendstoModGauge fun r s V _ _ _ _ _ _ _ P 𝒜 _ M ι l Bn tn cn B' _ _ S g =>
  ∀ (u : ι → 𝒜.LocalFamily (DeformationDomainFiber r s V)) (C : ℝ), (∀ᶠ n in (l : Filter ι), (Bn n).1.positiveFieldCocycle.IsSmoothSection (u n) ∧
    (M (tn n)).l2NormSq (u n) + (M (tn n)).l2NormSq ((M (tn n)).localCovariantDeriv (cn n).potential (u n)) ≤ C) →
  (∀ σ ∈ B'.1.positiveFieldCocycle.smoothSections, 𝒜.VanishesNear S σ → ∀ ε > 0, ∃ σn, TendstoVanishingNearSections l S g P.domainFiberTangentAction Bn σn σ ∧
    ∀ᶠ n in (l : Filter ι), |(M (tn n)).l2Inner (u n) (σn n)| ≤ ε) →
  Tendsto (fun n => (M (tn n)).l2NormSq (u n)) l (𝓝 0)
def ShiftedInverseTendstoLocallyL2 : Prop := ForallTendstoModGauge fun r s V _ _ _ _ _ _ _ P 𝒜 _ M ι l Bn tn cn B' t' c' S g =>
  ∀ (m : ℝ) (f : ι → 𝒜.LocalFamily (DeformationDomainFiber r s V)) f' (C : ℝ), 0 < m →
  (∀ᶠ n in (l : Filter ι), (Bn n).1.positiveFieldCocycle.IsSmoothSection (f n) ∧ 𝒜.IsNormBoundedBy (f n) C) → B'.1.positiveFieldCocycle.IsSmoothSection f' →
  TendstoSectionsModGauge l S g P.positiveGaugeAction f f' → ∀ a, ∀ K ⊆ 𝒜.chartTargetOver (↑S)ᶜ a, IsCompact K →
    Tendsto (fun n => ∫ x in K, ‖P.positiveGaugeAction (g n a x) (((Bn n).metric M (tn n)).shiftedCompositeOperatorInverse m (cn n).potential (f n) a x) -
      (B'.metric M t').shiftedCompositeOperatorInverse m c'.potential f' a x‖ ^ 2) l (𝓝 0) ∧
    Tendsto (fun n => ∫ x in K, ‖P.negativeGaugeAction (g n a x)
      ((M (tn n)).localDeformationOperator (cn n).potential (((Bn n).metric M (tn n)).shiftedCompositeOperatorInverse m (cn n).potential (f n)) a x) -
      (M t').localDeformationOperator c'.potential ((B'.metric M t').shiftedCompositeOperatorInverse m c'.potential f') a x‖ ^ 2) l (𝓝 0)
def ShiftedInverseTendstoModGauge : Prop := ForallTendstoModGauge fun r s V _ _ _ _ _ _ _ P 𝒜 _ M ι l Bn tn cn B' t' c' S g =>
  ∀ (m : ℝ) (f : ι → 𝒜.LocalFamily (DeformationDomainFiber r s V)) f' (C : ℝ), 0 < m →
  (∀ᶠ n in (l : Filter ι), (Bn n).1.positiveFieldCocycle.IsSmoothSection (f n) ∧ 𝒜.IsNormBoundedBy (f n) C) → B'.1.positiveFieldCocycle.IsSmoothSection f' →
  TendstoSectionsModGauge l S g P.positiveGaugeAction f f' →
  TendstoSectionsModGauge l S g P.positiveGaugeAction (fun n => ((Bn n).metric M (tn n)).shiftedCompositeOperatorInverse m (cn n).potential (f n)) ((B'.metric M t').shiftedCompositeOperatorInverse m c'.potential f')
def WordValueTendstoModGauge : Prop := ForallTendstoModGauge fun r s V _ _ _ _ _ _ _ P 𝒜 B M ι l Bn tn cn B' t' c' S g =>
  ∀ b m, IsLargeShift M b m → (∀ᶠ n in (l : Filter ι), (cn n).matterField ∈ (Bn n).1.positiveActionCocycle.smoothSections ∧ 𝒜.IsNormBoundedBy (cn n).matterField b ∧
    𝒜.IsNormBoundedBy ((M (tn n)).localSelfDualCurvature (cn n).potential) b) → c'.matterField ∈ B'.1.positiveActionCocycle.smoothSections → ∀ w : OperatorWord 𝒜 r s V, w.IsAdmissible B →
  TendstoSectionsModGauge l S g P.positiveGaugeAction (fun n => ((Bn n).metric M (tn n)).wordValue m (cn n) w) ((B'.metric M t').wordValue m c' w)

end MonopoleEquations
