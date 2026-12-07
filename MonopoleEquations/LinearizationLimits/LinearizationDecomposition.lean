import MonopoleEquations.LinearizationLimits.SmoothLocalConvergenceAndMomentMap
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace LinearizationConvergence

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

theorem orthogonalSumMk_sub {W W' : Type} [NormedAddCommGroup W] [NormedAddCommGroup W'] (a c : W) (b d : W') :
    (orthogonalSumMk a b : OrthogonalSum W W') - orthogonalSumMk c d = orthogonalSumMk (a - c) (b - d) := by
  simp only [orthogonalSumMk, ← WithLp.toLp_sub, Prod.mk_sub_mk]
theorem orthogonalSumMk_add {W W' : Type} [NormedAddCommGroup W] [NormedAddCommGroup W'] (a c : W) (b d : W') :
    (orthogonalSumMk a b : OrthogonalSum W W') + orthogonalSumMk c d = orthogonalSumMk (a + c) (b + d) := by
  simp only [orthogonalSumMk, ← WithLp.toLp_add, Prod.mk_add_mk]
theorem orthogonalSumMk_smul {W W' : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W']
    [NormedSpace ℝ W'] (k : ℝ) (a : W) (b : W') : k • (orthogonalSumMk a b : OrthogonalSum W W') = orthogonalSumMk (k • a) (k • b) := by
  simp only [orthogonalSumMk, ← WithLp.toLp_smul, Prod.smul_mk]
theorem orthogonalSumMk_fst {W W' : Type} (a : W) (b : W') : (orthogonalSumMk a b : OrthogonalSum W W').fst = a := rfl
theorem orthogonalSumMk_snd {W W' : Type} (a : W) (b : W') : (orthogonalSumMk a b : OrthogonalSum W W').snd = b := rfl
theorem orthogonalSumMk_eta {W W' : Type} (u : OrthogonalSum W W') : orthogonalSumMk u.fst u.snd = u := rfl

theorem deformationOperator_zero_fst_snd (e : Frame) (A : GaugePotential r s) (Φ : RealFourSpace → V) (u : RealFourSpace → ConfigurationFibre r s V) (x : RealFourSpace) :
    (P.deformationOperator 0 e A Φ u x).fst.snd = (codiffSelfDualOperator e (adjointConnection A) (fun y => (u y).fst) x).snd := by
  simp [QuaternionicRepresentation.deformationOperator, QuaternionicRepresentation.zerothOrderDeformation, scaledMomentMap_zero_coupling]
theorem deformationOperator_zero_snd (e : Frame) (A : GaugePotential r s) (Φ : RealFourSpace → V) (u : RealFourSpace → ConfigurationFibre r s V) (x : RealFourSpace) :
    (P.deformationOperator 0 e A Φ u x).snd = P.chiralOperator e A (fun y => (u y).snd) x + ∑ i, P.symbol i (P.infinitesimalAction ((u x).fst i) (Φ x)) := by
  simp [QuaternionicRepresentation.deformationOperator, QuaternionicRepresentation.zerothOrderDeformation]

variable [MeasurableSpace X] {B : LiftedPrincipalBundle P 𝒜}

def symmScaledMomentMap (P : QuaternionicRepresentation r s V) (τ : GaugeFactor r s → ℝ) (L : V →L[ℝ] V) (Φ v : V) : SelfDualTensor (InfinitesimalGaugeAlgebra r s) :=
  P.scaledMomentMap τ (L v) Φ + P.scaledMomentMap τ (L Φ) v
def equationLinearizationLocal (E : BlockWeightedExtension V) (M : CompatibleMetric B) (c : Configuration 𝒜 r s V) (τ : GaugeFactor r s → ℝ) (u : 𝒜.LocalFamily (ConfigurationFibre r s V))
    (ξ1 : 𝒜.LocalFamily V) : 𝒜.LocalFamily (EquationFibre r s V) := fun a x =>
  orthogonalSumMk ((P.deformationOperator 0 (M.frame a) (c.potential a) (c.matterField a) (u a) x).fst.snd - symmScaledMomentMap P τ (E.weightOperator (E.blockSqNorms M c)) (c.matterField a x) (u a x).snd)
    ((P.deformationOperator 0 (M.frame a) (c.potential a) (c.matterField a) (u a) x).snd - ξ1 a x)
def equationLinearizationWeightWord (p : ThickeningChoice 𝒜 r s V) (M : CompatibleMetric B) (c : Configuration 𝒜 r s V) (τ : GaugeFactor r s → ℝ) (u : 𝒜.LocalFamily (ConfigurationFibre r s V))
    (γ2 : StandardInnerSpace p.numWords) : 𝒜.LocalFamily (EquationFibre r s V) := fun a x =>
  orthogonalSumMk (P.scaledMomentMap τ (p.extension.weightDeriv M c u (c.matterField a x)) (c.matterField a x) + (p.wordCombination M c γ2 a x).snd.snd) 0
def equationLinearizationRemainder (p : ThickeningChoice 𝒜 r s V) (M : CompatibleMetric B) (c : Configuration 𝒜 r s V) (γ : StandardInnerSpace p.numWords) (u : 𝒜.LocalFamily (ConfigurationFibre r s V)) :
    𝒜.LocalFamily (EquationFibre r s V) := fun a x => orthogonalSumMk ((p.wordCombinationDeriv M c γ u a x).snd.snd) 0
def spinorLinearizationPrincipal (p : ThickeningChoice 𝒜 r s V) (M : CompatibleMetric B) (c : Configuration 𝒜 r s V) (ξ : ThickenedTargetSpace 𝒜 V p.numWords) : 𝒜.LocalFamily V := fun a x =>
  P.chiralOperatorAdjoint (M.frame a) (c.potential a) (ξ.1 a) x - (p.wordCombination M c ξ.2.1 a x).fst
def spinorLinearizationRemainder (p : ThickeningChoice 𝒜 r s V) (M : CompatibleMetric B) (c : Configuration 𝒜 r s V) (γ : StandardInnerSpace p.numWords) (u : 𝒜.LocalFamily (ConfigurationFibre r s V)) :
    𝒜.LocalFamily V := fun a x =>
  ∑ i, P.adjointSymbol i (P.infinitesimalAction ((u a x).fst i) (P.chiralOperator (M.frame a) (c.potential a) (c.matterField a) x)) + (p.wordCombinationDeriv M c γ u a x).fst

def equationLinearizationPrincipal (p : ThickeningChoice 𝒜 r s V) (M : CompatibleMetric B) (c : Configuration 𝒜 r s V) (τ : GaugeFactor r s → ℝ) (u : 𝒜.LocalFamily (ConfigurationFibre r s V))
    (ξ : ThickenedTargetSpace 𝒜 V p.numWords) : 𝒜.LocalFamily (EquationFibre r s V) := fun a x => equationLinearizationLocal p.extension M c τ u ξ.1 a x - equationLinearizationWeightWord p M c τ u ξ.2.2 a x

theorem linearizedEquation_eq_local_sub_sub {p : ThickeningChoice 𝒜 r s V} (z : StabilizedConfiguration 𝒜 r s V p.numWords) (M : CompatibleMetric B) (τ : GaugeFactor r s → ℝ)
    (u : 𝒜.LocalFamily (ConfigurationFibre r s V)) (ξ : ThickenedTargetSpace 𝒜 V p.numWords) (a : Fin 𝒜.numCharts) (x : RealFourSpace) :
    z.linearizedFieldEquations M τ u ξ a x = equationLinearizationLocal p.extension M z.configuration τ u ξ.1 a x - equationLinearizationWeightWord p M z.configuration τ u ξ.2.2 a x - equationLinearizationRemainder p M z.configuration z.curvatureParameter u a x := by
  simp only [StabilizedConfiguration.linearizedFieldEquations, equationLinearizationLocal, equationLinearizationWeightWord, equationLinearizationRemainder, BlockWeightedExtension.curvatureEquationDeriv, symmScaledMomentMap, deformationOperator_zero_fst_snd, deformationOperator_zero_snd, orthogonalSumMk_sub, sub_zero]
  congr 1
  abel

theorem linearizedAdjointEquation_eq_principal_sub_remainder {p : ThickeningChoice 𝒜 r s V} (z : StabilizedConfiguration 𝒜 r s V p.numWords) (M : CompatibleMetric B) (u : 𝒜.LocalFamily (ConfigurationFibre r s V))
    (ξ : ThickenedTargetSpace 𝒜 V p.numWords) (a : Fin 𝒜.numCharts) (x : RealFourSpace) :
    z.linearizedAdjointEquation M u ξ a x = spinorLinearizationPrincipal p M z.configuration ξ a x - spinorLinearizationRemainder p M z.configuration z.spinorParameter u a x := by
  simp only [StabilizedConfiguration.linearizedAdjointEquation, spinorLinearizationPrincipal, spinorLinearizationRemainder]
  abel
end

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}
  {ι : Type}

def ConvergingSequenceSetting (M : ℝ → CompatibleMetric B) (l : Ultrafilter ι) (Bn : ι → B.EquivalentOffFinite) (tn : ι → ℝ) (cn : ι → Configuration 𝒜 r s V)
    (B' : B.EquivalentOffFinite) (t' : ℝ) (c' : Configuration 𝒜 r s V) (S : Finset X) (g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)) : Prop :=
  P.IsQuaternionicUnitary ∧ CompatibleMetric.IsSmoothFamily M ∧ TendstoModGaugeOffFinite (l : Filter ι) M Bn tn cn B' t' c' S g ∧
    ∀ᶠ n in (l : Filter ι), tn n ∈ Icc (-1 : ℝ) 2 ∧ ((Bn n).metric M (tn n)).IsSmoothConfiguration (cn n)

variable {M : ℝ → CompatibleMetric B} {l : Ultrafilter ι} {Bn : ι → B.EquivalentOffFinite} {tn : ι → ℝ} {cn : ι → Configuration 𝒜 r s V}
  {B' : B.EquivalentOffFinite} {t' : ℝ} {c' : Configuration 𝒜 r s V} {S : Finset X} {g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)}
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {ρ : SpinGaugeMonoid r s → W →L[ℝ] W}

theorem isNormBoundedBy_of_tendstoSectionsModGauge [Fact ConvergentSectionsCalculus] (h : ConvergingSequenceSetting M l Bn tn cn B' t' c' S g) (hρ : IsQuotientOrthogonalRep P ρ) {u : ι → 𝒜.LocalFamily W}
    {u' : 𝒜.LocalFamily W} (hu : ∀ᶠ n in (l : Filter ι), ((Bn n).1.associatedCocycle ρ).IsSmoothSection (u n)) (hu' : (B'.1.associatedCocycle ρ).IsSmoothSection u')
    (hc : TendstoSectionsModGauge (l : Filter ι) S g (gaugeAction ρ) u u') {C : ℝ} (hb : ∀ᶠ n in (l : Filter ι), 𝒜.IsNormBoundedBy (u n) C) :
    𝒜.IsNormBoundedBy u' C :=
  ((@Fact.out ConvergentSectionsCalculus _) r s V X P 𝒜 B M h.1 h.2.1 ι l Bn tn cn B' t' c' S g h.2.2.1 h.2.2.2 W ρ hρ u u'
    hu hu' hc).1 C hb

theorem exists_eventually_isNormBoundedBy_of_vanishOn [Fact ConvergentSectionsCalculus] (h : ConvergingSequenceSetting M l Bn tn cn B' t' c' S g) (hρ : IsQuotientOrthogonalRep P ρ) {u : ι → 𝒜.LocalFamily W}
    {u' : 𝒜.LocalFamily W} (hu : ∀ᶠ n in (l : Filter ι), ((Bn n).1.associatedCocycle ρ).IsSmoothSection (u n)) (hu' : (B'.1.associatedCocycle ρ).IsSmoothSection u')
    (hc : TendstoSectionsModGauge (l : Filter ι) S g (gaugeAction ρ) u u') {O : Set X} (hO : IsOpen O) (hSO : ↑S ⊆ O)
    (hv : ∀ᶠ n in (l : Filter ι), 𝒜.VanishesOn O (u n)) : ∃ C, ∀ᶠ n in (l : Filter ι), 𝒜.IsNormBoundedBy (u n) C :=
  (((@Fact.out ConvergentSectionsCalculus _) r s V X P 𝒜 B M h.1 h.2.1 ι l Bn tn cn B' t' c' S g h.2.2.1 h.2.2.2 W ρ hρ u u'
    hu hu' hc).2.1 O hO hSO hv).2

theorem tendsto_l2NormSq_sub_of_tendstoSectionsModGauge [Fact ConvergentSectionsCalculus] (h : ConvergingSequenceSetting M l Bn tn cn B' t' c' S g) (hρ : IsQuotientOrthogonalRep P ρ) {u v : ι → 𝒜.LocalFamily W}
    {u' v' : 𝒜.LocalFamily W} (hu : ∀ᶠ n in (l : Filter ι), ((Bn n).1.associatedCocycle ρ).IsSmoothSection (u n)) (hu' : (B'.1.associatedCocycle ρ).IsSmoothSection u')
    (hc : TendstoSectionsModGauge (l : Filter ι) S g (gaugeAction ρ) u u')
    (hv : ∀ᶠ n in (l : Filter ι), ((Bn n).1.associatedCocycle ρ).IsSmoothSection (v n)) (hv' : (B'.1.associatedCocycle ρ).IsSmoothSection v')
    (hvc : TendstoSectionsModGauge (l : Filter ι) S g (gaugeAction ρ) v v') {C : ℝ}
    (hb : ∀ᶠ n in (l : Filter ι), 𝒜.IsNormBoundedBy (u n) C ∧ 𝒜.IsNormBoundedBy (v n) C) :
    Tendsto (fun n => (M (tn n)).l2NormSq (u n - v n)) (l : Filter ι) (𝓝 ((M t').l2NormSq (u' - v'))) :=
  ((((@Fact.out ConvergentSectionsCalculus _) r s V X P 𝒜 B M h.1 h.2.1 ι l Bn tn cn B' t' c' S g h.2.2.1 h.2.2.2 W ρ hρ u u'
    hu hu' hc).2.2.2 v v' hv hv' hvc).2.2 C hb).2

theorem tendsto_l2Inner_of_tendstoSectionsModGauge [Fact ConvergentSectionsCalculus] (h : ConvergingSequenceSetting M l Bn tn cn B' t' c' S g) (hρ : IsQuotientOrthogonalRep P ρ) {u v : ι → 𝒜.LocalFamily W}
    {u' v' : 𝒜.LocalFamily W} (hu : ∀ᶠ n in (l : Filter ι), ((Bn n).1.associatedCocycle ρ).IsSmoothSection (u n)) (hu' : (B'.1.associatedCocycle ρ).IsSmoothSection u')
    (hc : TendstoSectionsModGauge (l : Filter ι) S g (gaugeAction ρ) u u')
    (hv : ∀ᶠ n in (l : Filter ι), ((Bn n).1.associatedCocycle ρ).IsSmoothSection (v n)) (hv' : (B'.1.associatedCocycle ρ).IsSmoothSection v')
    (hvc : TendstoSectionsModGauge (l : Filter ι) S g (gaugeAction ρ) v v') {C : ℝ}
    (hb : ∀ᶠ n in (l : Filter ι), 𝒜.IsNormBoundedBy (u n) C ∧ 𝒜.IsNormBoundedBy (v n) C) :
    Tendsto (fun n => (M (tn n)).l2Inner (u n) (v n)) (l : Filter ι) (𝓝 ((M t').l2Inner u' v')) :=
  ((((@Fact.out ConvergentSectionsCalculus _) r s V X P 𝒜 B M h.1 h.2.1 ι l Bn tn cn B' t' c' S g h.2.2.1 h.2.2.2 W ρ hρ u u'
    hu hu' hc).2.2.2 v v' hv hv' hvc).2.2 C hb).1
end

end LinearizationConvergence
end MonopoleEquations
