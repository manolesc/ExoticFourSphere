import MonopoleEquations.SectionSpacesAndFibreAlgebras.ExtendedMomentMap
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace ExtendedConfigurationCorrespondence

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {r s : ℕ} {V : Type}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {P : QuaternionicRepresentation r s V}
  {B : LiftedPrincipalBundle P 𝒜}

theorem snd_mem_smoothSections (u : B.configCocycle.smoothSections) : (fun a x => (u.1 a x).snd) ∈ B.positiveActionCocycle.smoothSections := by
  refine ⟨⟨fun a => ?_, fun a b x hx => ?_⟩, fun a x hx => ?_⟩
  · exact (orthogonalSumSnd (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V).contDiff.comp_contDiffOn (u.2.1.1 a)
  · show (u.1 a x).snd = _
    rw [u.2.1.2 a b x hx]; rfl
  · show (u.1 a x).snd = 0
    rw [u.2.2 a x hx]; rfl

variable (𝒟 : DeformationPath B)

theorem equation_add_apply_of_isGeometricExtension (hGD : GeometricSystemCorrespondence) (hP : P.IsQuaternionicUnitary) (𝒮 : B.ScaledSystem) (h𝒮 : 𝒟.IsGeometric 𝒮) {E : BlockWeightedExtension V}
    {σ : ℝ → B.configCocycle.smoothSections → B.equationCocycle.smoothSections} {κ : ℝ → B.configCocycle.smoothSections → RealCoordinateSpace E.numConstraints} (hσ : 𝒟.IsGeometricExtension E σ κ)
    (t : ℝ) (u : B.configCocycle.smoothSections) (a : Fin 𝒜.numCharts) (x : RealFourSpace) (hx : x ∈ 𝒜.chartTarget a) :
    (𝒮.equation t u + σ t u).1 a x = WithLp.toLp 2
      (E.selfDualCurvatureMinusMoment (𝒟.metric t) (𝒟.coupling t) (𝒟.configuration t u.1) a x - 𝒟.perturbation t a x,
        P.chiralOperator ((𝒟.metric t).frame a) ((𝒟.configuration t u.1).potential a) ((𝒟.configuration t u.1).matterField a) x) := by
  have hF := ((hGD X 𝒜 r s V P hP B 𝒟 𝒮 h𝒮 t).2.2.2.2.2.2 u a x hx).1
  have hs := hσ.extensionTerm_eq t u a x hx
  simp only [Submodule.coe_add, Pi.add_apply]
  rw [hF, hs]
  apply orthogonalSum_ext
  · simp only [WithLp.add_fst, fst_toLp]
    simp only [QuaternionicRepresentation.curvatureResidual, BlockWeightedExtension.selfDualCurvatureMinusMoment]
    show selfDualFieldStrength _ _ x - P.scaledMomentMap _ ((u.1 a x).snd) ((u.1 a x).snd) - 𝒟.perturbation t a x + _ = _
    abel
  · simp [WithLp.add_snd]

theorem covariantDeriv_eq_of_eqOn {e : Frame} {A : GaugePotential r s} {f g : RealFourSpace → V} {U : Set RealFourSpace} (hU : IsOpen U)
    (h : ∀ y ∈ U, f y = g y) {x : RealFourSpace} (hx : x ∈ U) : P.chiralOperatorAdjoint e A f x = P.chiralOperatorAdjoint e A g x := by
  have h1 : f =ᶠ[𝓝 x] g := Filter.eventually_of_mem (hU.mem_nhds hx) h
  have := (firstOrderOperator_congr (e := e) (Γ := P.negativeSpinorConnection e A) h1 P.adjointSymbol).eq_of_nhds
  simp only [QuaternionicRepresentation.chiralOperatorAdjoint, Pi.neg_apply, this]

theorem isExtendedZero_iff_isSolution (hGD : GeometricSystemCorrespondence) (hGT : GeometricThickeningFormulas) (hP : P.IsQuaternionicUnitary) (𝒮 : B.ScaledSystem) (h𝒮 : 𝒟.IsGeometric 𝒮)
    {p : ThickeningChoice 𝒜 r s V} (hp : p.IsAdmissible B) {Θ : B.SectionThickening p.numWords} (hΘ : 𝒟.IsGeometricThickening p Θ)
    {σ : ℝ → B.configCocycle.smoothSections → B.equationCocycle.smoothSections} {κ : ℝ → B.configCocycle.smoothSections → RealCoordinateSpace p.extension.numConstraints} (hσ : 𝒟.IsGeometricExtension p.extension σ κ)
    (t : ℝ) (u : B.configCocycle.smoothSections) (ξ : B.negativeActionCocycle.smoothSections × RealCoordinateSpace p.numWords × RealCoordinateSpace p.numWords) :
    Θ.IsExtendedZero 𝒮 σ κ p.constraintIndex t u ξ ↔ ((𝒟.thickenedState t u ξ).IsSolution 𝒟.metric 𝒟.coupling 𝒟.perturbation ∧ toExtendedFamily ξ = (𝒟.thickenedState t u ξ).stabilizedSection 𝒟.metric) := by
  have hcfg := (hGD X 𝒜 r s V P hP B 𝒟 𝒮 h𝒮 t).1 u
  obtain ⟨hPz, -, hev, -⟩ := hGT X 𝒜 r s V P hP B 𝒟 𝒮 h𝒮 p hp Θ hΘ t u
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hpt : ∀ a, ∀ x ∈ 𝒜.chartTarget a,
        p.extension.selfDualCurvatureMinusMoment (𝒟.metric t) (𝒟.coupling t) (𝒟.configuration t u.1) a x - 𝒟.perturbation t a x =
          (p.wordCombination (𝒟.metric t) (𝒟.configuration t u.1) ξ.2.2 a x).snd.snd ∧
        P.chiralOperator ((𝒟.metric t).frame a) ((𝒟.configuration t u.1).potential a) ((𝒟.configuration t u.1).matterField a) x = ξ.1.1 a x := by
      intro a x hx
      have e := congrArg (fun w : B.equationCocycle.smoothSections => w.1 a x) h1
      rw [equation_add_apply_of_isGeometricExtension 𝒟 hGD hP 𝒮 h𝒮 hσ t u a x hx, hev ξ a x hx] at e
      exact ⟨congrArg (fun w => w.fst) e, congrArg (fun w => w.snd) e⟩
    obtain ⟨-, hXi⟩ := (hPz ξ).1 h2
    refine ⟨⟨hcfg, snd_mem_smoothSections u, fun a x hx => ?_, fun a x hx => ?_, fun j => ?_⟩, ?_⟩
    · show p.extension.selfDualCurvatureMinusMoment (𝒟.metric t) (𝒟.coupling t) (𝒟.configuration t u.1) a x =
        𝒟.perturbation t a x + (p.wordCombination (𝒟.metric t) (𝒟.configuration t u.1) ξ.2.2 a x).snd.snd
      rw [← (hpt a x hx).1]; abel
    · show P.chiralOperatorAdjoint ((𝒟.metric t).frame a) ((𝒟.configuration t u.1).potential a)
        (P.chiralOperator ((𝒟.metric t).frame a) ((𝒟.configuration t u.1).potential a) ((𝒟.configuration t u.1).matterField a)) x =
          (p.wordCombination (𝒟.metric t) (𝒟.configuration t u.1) ξ.2.1 a x).fst
      rw [covariantDeriv_eq_of_eqOn (isOpen_chartTarget a) (fun y hy => (hpt a y hy).2) hx]
      exact hXi a x hx
    · show ξ.2.2 (p.constraintIndex j) = p.extension.constraint (p.extension.blockSqNorms (𝒟.metric t) (𝒟.configuration t u.1)) j
      rw [← h3 j, hσ.constraint_eq t u j]
    · refine Prod.ext ?_ rfl
      funext a x
      show ξ.1.1 a x = (𝒜.chartTarget a).indicator _ x
      by_cases hx : x ∈ 𝒜.chartTarget a
      · rw [Set.indicator_of_mem hx]; exact ((hpt a x hx).2).symm
      · rw [Set.indicator_of_notMem hx]; exact ξ.1.2.2 a x hx
  · rintro ⟨hsol, hsec⟩
    have hD : ∀ a, ∀ x ∈ 𝒜.chartTarget a,
        ξ.1.1 a x = P.chiralOperator ((𝒟.metric t).frame a) ((𝒟.configuration t u.1).potential a) ((𝒟.configuration t u.1).matterField a) x := by
      intro a x hx
      have e := congrArg (fun z : ThickenedTargetSpace 𝒜 V p.numWords => z.1 a x) hsec
      simp only [toExtendedFamily, StabilizedConfiguration.stabilizedSection, DeformationPath.thickenedState, FiniteAtlas.indicatorTarget] at e
      rw [Set.indicator_of_mem hx] at e
      exact e
    refine ⟨smoothSections_ext fun a x hx => ?_, (hPz ξ).2 ⟨ξ.1.2, fun a x hx => ?_⟩, fun j => ?_⟩
    · rw [equation_add_apply_of_isGeometricExtension 𝒟 hGD hP 𝒮 h𝒮 hσ t u a x hx, hev ξ a x hx]
      have e1 : p.extension.selfDualCurvatureMinusMoment (𝒟.metric t) (𝒟.coupling t) (𝒟.configuration t u.1) a x =
          𝒟.perturbation t a x + (p.wordCombination (𝒟.metric t) (𝒟.configuration t u.1) ξ.2.2 a x).snd.snd := hsol.curvature_eq a x hx
      rw [e1, hD a x hx]
      congr 1
      simp
    · have e2 : P.chiralOperatorAdjoint ((𝒟.metric t).frame a) ((𝒟.configuration t u.1).potential a)
          (P.chiralOperator ((𝒟.metric t).frame a) ((𝒟.configuration t u.1).potential a) ((𝒟.configuration t u.1).matterField a)) x =
            (p.wordCombination (𝒟.metric t) (𝒟.configuration t u.1) ξ.2.1 a x).fst := hsol.chiralOperatorAdjoint_chiralOperator_eq a x hx
      show P.chiralOperatorAdjoint ((𝒟.metric t).frame a) ((𝒟.configuration t u.1).potential a) (ξ.1.1 a) x = _
      rw [covariantDeriv_eq_of_eqOn (isOpen_chartTarget a) (fun y hy => hD a y hy) hx]
      exact e2
    · have e3 : ξ.2.2 (p.constraintIndex j) = p.extension.constraint (p.extension.blockSqNorms (𝒟.metric t) (𝒟.configuration t u.1)) j := hsol.curvatureParameter_eq_constraint j
      rw [hσ.constraint_eq t u j, e3]

def extendedSpaceEmbedding (N : ℕ) : (B.negativeActionCocycle.smoothSections × RealCoordinateSpace N × RealCoordinateSpace N) →ₗ[ℝ] ThickenedTargetSpace 𝒜 V N :=
  (B.negativeActionCocycle.smoothSections.subtype).prodMap LinearMap.id

theorem isFrame_toExtendedFamily_of_frame (hGT : GeometricThickeningFormulas) (hP : P.IsQuaternionicUnitary) (𝒮 : B.ScaledSystem) (h𝒮 : 𝒟.IsGeometric 𝒮)
    {p : ThickeningChoice 𝒜 r s V} (hp : p.IsAdmissible B) {Θ : B.SectionThickening p.numWords} (hΘ : 𝒟.IsGeometricThickening p Θ) (t : ℝ) (u : B.configCocycle.smoothSections)
    (k : ℕ) (χ : Fin k → B.negativeActionCocycle.smoothSections × RealCoordinateSpace p.numWords × RealCoordinateSpace p.numWords) (h : Θ.IsOrthonormalKernelFrame t u χ) :
    p.IsOrthonormalSolutionBasis (𝒟.metric t) (𝒟.configuration t u.1) fun a => toExtendedFamily (χ a) := by
  obtain ⟨hPz, hip, -⟩ := hGT X 𝒜 r s V P hP B 𝒟 𝒮 h𝒮 p hp Θ hΘ t u
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨fun i => (hPz (χ i)).1 (h0 i), fun i j => ?_, fun ξ hξ => ?_⟩
  · rw [← hip, h1]
  · let ξ0 : B.negativeActionCocycle.smoothSections × RealCoordinateSpace p.numWords × RealCoordinateSpace p.numWords := (⟨ξ.1, hξ.1⟩, ξ.2)
    have e0 : toExtendedFamily ξ0 = ξ := rfl
    have hm := h2 ξ0 ((hPz ξ0).2 (e0 ▸ hξ))
    have := Submodule.mem_map_of_mem (f := extendedSpaceEmbedding (B := B) p.numWords) hm
    rw [Submodule.map_span, ← Set.range_comp] at this
    exact this
end ExtendedConfigurationCorrespondence
end MonopoleEquations
