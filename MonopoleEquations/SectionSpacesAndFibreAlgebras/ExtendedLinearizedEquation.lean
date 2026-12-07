import MonopoleEquations.SectionSpacesAndFibreAlgebras.ExtensionTermDirectionalDeriv
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace ExtendedConfigurationCorrespondence

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {r s : ℕ} {V : Type}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {P : QuaternionicRepresentation r s V}
  {B : LiftedPrincipalBundle P 𝒜} (𝒟 : DeformationPath B)

theorem hasDirectionalDerivAtLevelZero_sub {S S' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
    {σ : InnerProductScale S'} {F G : S → S'} {u v : S} {F' G' : S'}
    (hF : σ.HasDirectionalDerivAtLevelZero F u v F') (hG : σ.HasDirectionalDerivAtLevelZero G u v G') : σ.HasDirectionalDerivAtLevelZero (fun w => F w - G w) u v (F' - G') := by
  unfold InnerProductScale.HasDirectionalDerivAtLevelZero at *
  simp only [map_sub]
  exact hF.sub hG

theorem fst_eq_chiralOperator_of_isExtendedZero (hGD : GeometricSystemCorrespondence) (hGT : GeometricThickeningFormulas) (hP : P.IsQuaternionicUnitary) (𝒮 : B.ScaledSystem) (h𝒮 : 𝒟.IsGeometric 𝒮)
    {p : ThickeningChoice 𝒜 r s V} (hp : p.IsAdmissible B) {Θ : B.SectionThickening p.numWords} (hΘ : 𝒟.IsGeometricThickening p Θ)
    {σ : ℝ → B.configCocycle.smoothSections → B.equationCocycle.smoothSections} {κ : ℝ → B.configCocycle.smoothSections → RealCoordinateSpace p.extension.numConstraints} (hσ : 𝒟.IsGeometricExtension p.extension σ κ)
    (t : ℝ) (u : B.configCocycle.smoothSections) (ξ : B.negativeActionCocycle.smoothSections × RealCoordinateSpace p.numWords × RealCoordinateSpace p.numWords) (hz : Θ.IsExtendedZero 𝒮 σ κ p.constraintIndex t u ξ) :
    ∀ a, ∀ x ∈ 𝒜.chartTarget a, ξ.1.1 a x = P.chiralOperator ((𝒟.metric t).frame a) ((𝒟.configuration t u.1).potential a) ((𝒟.configuration t u.1).matterField a) x := by
  obtain ⟨-, hsec⟩ := (isExtendedZero_iff_isSolution 𝒟 hGD hGT hP 𝒮 h𝒮 hp hΘ hσ t u ξ).1 hz
  intro a x hx
  have e := congrArg (fun z : ThickenedTargetSpace 𝒜 V p.numWords => z.1 a x) hsec
  simp only [toExtendedFamily, StabilizedConfiguration.stabilizedSection, DeformationPath.thickenedState, FiniteAtlas.indicatorTarget] at e
  rw [Set.indicator_of_mem hx] at e
  exact e

theorem linearizedEquation_apply_of_isGeometric (hGD : GeometricSystemCorrespondence) (hP : P.IsQuaternionicUnitary) (𝒮 : B.ScaledSystem) (h𝒮 : 𝒟.IsGeometric 𝒮) (t : ℝ) (u v : B.configCocycle.smoothSections)
    (a : Fin 𝒜.numCharts) (x : RealFourSpace) (hx : x ∈ 𝒜.chartTarget a) :
    (𝒮.linearizedEquation t u v).1 a x = WithLp.toLp 2
      ((codiffSelfDualOperator ((𝒟.metric t).frame a) (adjointConnection ((𝒟.configuration t u.1).potential a)) (fun y => (v.1 a y).fst) x).snd -
          (2 : ℝ) • P.scaledMomentMap (𝒟.coupling t) ((u.1 a x).snd) ((v.1 a x).snd),
        P.chiralOperator ((𝒟.metric t).frame a) ((𝒟.configuration t u.1).potential a) (fun y => (v.1 a y).snd) x +
          ∑ i, P.symbol i (P.infinitesimalAction ((v.1 a x).fst i) ((u.1 a x).snd))) := by
  have e := ((hGD X 𝒜 r s V P hP B 𝒟 𝒮 h𝒮 t).2.2.2.2.2.2 u a x hx).2.1 v
  have e1 := congrArg (fun w => w.fst.snd) e
  have e2 := congrArg (fun w => w.snd) e
  simp only [QuaternionicRepresentation.deformationOperator, QuaternionicRepresentation.zerothOrderDeformation, WithLp.add_fst, WithLp.add_snd, fst_toLp, snd_toLp] at e1 e2
  apply orthogonalSum_ext
  · refine e1.symm.trans ?_
    rw [fst_toLp, neg_smul, ← sub_eq_add_neg]
    rfl
  · refine e2.symm.trans ?_
    rw [snd_toLp]
    rfl

end ExtendedConfigurationCorrespondence
end MonopoleEquations
