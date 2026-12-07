import MonopoleEquations.CuspNeckDensities.ParametrizedBaseCharts
open scoped Manifold ContDiff Topology Real RealInnerProductSpace ENNReal ComplexConjugate
open Set Metric Filter MeasureTheory FourManifoldQuotient Complex
noncomputable section
namespace MonopoleEquations.BubbleGluing.BaseGeometryConditions
def HasCollar (c : ConstantChoice) (g : GluingData) (D : ℝ × ℝ → ℂ) (B : BaseDataFamily) (C : ℝ) : Prop :=
  SymmetricNeckParametrization g D
def CuspComplementIsOpen (c : ConstantChoice) (g : GluingData) (D : ℝ × ℝ → ℂ) (B : BaseDataFamily) (C : ℝ) : Prop :=
  IsOpen g.cuspComplement
def CuspComplementCoveredByRegions (c : ConstantChoice) (g : GluingData) (D : ℝ × ℝ → ℂ) (B : BaseDataFamily) (C : ℝ) : Prop :=
  ∀ z ∈ g.cuspComplement, (∃ j, z ∈ g.sheetRegion j) ∨ ∃ j k, z ∈ g.latticeDiskRegion j k
def CoordSmooth (c : ConstantChoice) (g : GluingData) (D : ℝ × ℝ → ℂ) (B : BaseDataFamily) (C : ℝ) : Prop :=
  ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => (B.baseData p.1).coord p.2) (univ ×ˢ g.cuspComplement)
def LogDensitySmooth (c : ConstantChoice) (g : GluingData) (D : ℝ × ℝ → ℂ) (B : BaseDataFamily) (C : ℝ) : Prop :=
  ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => (B.baseData p.1).logDensity p.2) (univ ×ˢ g.cuspComplement)
def PhaseDifferentialSmooth (c : ConstantChoice) (g : GluingData) (D : ℝ × ℝ → ℂ) (B : BaseDataFamily) (C : ℝ) : Prop :=
  ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => (B.baseData p.1).phaseDifferential p.2) (univ ×ˢ g.cuspComplement)
def DepthPeriodOffsetSmooth (c : ConstantChoice) (g : GluingData) (D : ℝ × ℝ → ℂ) (B : BaseDataFamily) (C : ℝ) : Prop :=
  ContDiffOn ℝ ∞ B.depth g.cuspComplement ∧ ContDiff ℝ ∞ B.periodScale ∧ ContDiff ℝ ∞ B.offsetCoeff
def DeformationTimeMarginBounds (c : ConstantChoice) (g : GluingData) (D : ℝ × ℝ → ℂ) (B : BaseDataFamily) (C : ℝ) : Prop :=
  1 ≤ B.deformationTime ∧ B.deformationTime ≤ C * Real.log g.depth ∧ 1 ≤ B.stripMargin ∧ B.stripMargin ≤ C
def ConstantOutsideDeformationTime (c : ConstantChoice) (g : GluingData) (D : ℝ × ℝ → ℂ) (B : BaseDataFamily) (C : ℝ) : Prop :=
  (∀ σ ≤ 0, B.baseData σ = B.baseData 0) ∧ ∀ σ, B.deformationTime + 1 ≤ σ → B.baseData σ = B.baseData (B.deformationTime + 1) ∧ B.periodScale σ = B.periodScale (B.deformationTime + 1)
def CoordInjOn (c : ConstantChoice) (g : GluingData) (D : ℝ × ℝ → ℂ) (B : BaseDataFamily) (C : ℝ) : Prop :=
  ∀ σ, InjOn (B.baseData σ).coord g.cuspComplement
def PhaseDifferentialLocallyExact (c : ConstantChoice) (g : GluingData) (D : ℝ × ℝ → ℂ) (B : BaseDataFamily) (C : ℝ) : Prop :=
  ∀ σ, ∀ z ∈ g.cuspComplement, ∃ ph : ℂ → ℂ, IsSmoothNear ph z ∧ ∀ᶠ y in 𝓝 z, (B.baseData σ).phaseDifferential y = fderiv ℝ ph y
def LatticeEquivariant (c : ConstantChoice) (g : GluingData) (D : ℝ × ℝ → ℂ) (B : BaseDataFamily) (C : ℝ) : Prop :=
  ∀ σ j k, ∀ z ∈ g.cuspComplement, z + g.torusLattice j k ∈ g.cuspComplement ∧ (B.baseData σ).coord (z + g.torusLattice j k) = (B.baseData σ).coord z + B.periods σ j k ∧
    (B.baseData σ).logDensity (z + g.torusLattice j k) = (B.baseData σ).logDensity z ∧ B.depth (z + g.torusLattice j k) = B.depth z ∧
    CarriesHolomorphicallyAt (B.baseData σ) (B.baseData σ) (fun y => y + g.torusLattice j k) z
def DepthZeroOnSheet (c : ConstantChoice) (g : GluingData) (D : ℝ × ℝ → ℂ) (B : BaseDataFamily) (C : ℝ) : Prop :=
  ∀ j, ∀ z ∈ g.sheetRegion j, z ∈ g.cuspComplement ∧ B.depth z = 0
def DepthOnLatticeDisk (c : ConstantChoice) (g : GluingData) (D : ℝ × ℝ → ℂ) (B : BaseDataFamily) (C : ℝ) : Prop :=
  ∀ j k, ∀ z ∈ g.latticeDiskRegion j k, B.depth z = c.triangularEndDepthSum .horizontalNeg (g.twistedBaseCoord (z - g.torusLattice j k))
def DepthReflectionInvariant (c : ConstantChoice) (g : GluingData) (D : ℝ × ℝ → ℂ) (B : BaseDataFamily) (C : ℝ) : Prop :=
  ∀ z ∈ g.cuspComplement, ∀ z', g.IsReflection z z' → z' ∈ g.cuspComplement ∧ B.depth z' = B.depth z
def SheetCoordNormalForm (c : ConstantChoice) (g : GluingData) (D : ℝ × ℝ → ℂ) (B : BaseDataFamily) (C : ℝ) : Prop :=
  ∀ j, ∀ z ∈ g.sheetRegion j, ∃ ph : ℂ → ℂ, IsSmoothNear ph z ∧ (∀ᶠ y in 𝓝 z, exp (ph y) =
      (Real.exp (rampedDepthCorrection c.initialDepth .horizontalDeck (exp (y - j * g.depth))) : ℝ) * exp (-π * g.twists.areaTwist (g.areaCoord (y.re - j * g.depth)) * I) *
        (unitVector (cutoffOneSubAtThreePoints (exp (y - j * g.depth))))⁻¹) ∧
    CarriesHolomorphicallyAt (B.baseData 0) ⟨fun y => exp (y - j * g.depth), fun y => c.basePotential (scaleParameter c g.depth) .horizontalDeck (exp (y - j * g.depth)),
      fderiv ℝ ph⟩ id z
def LatticeDiskCoordNormalForm (c : ConstantChoice) (g : GluingData) (D : ℝ × ℝ → ℂ) (B : BaseDataFamily) (C : ℝ) : Prop :=
  ∀ j k, ∀ z ∈ g.latticeDiskRegion j k, ∃ ph : ℂ → ℂ, IsSmoothNear ph z ∧ (∀ᶠ y in 𝓝 z, exp (ph y) =
      (Real.exp (rampedDepthCorrection c.initialDepth .horizontalNeg (g.twistedBaseCoord (y - g.torusLattice j k))) : ℝ) * conj (unitVector (cutoffOneSubAtThreePoints (g.normalizedBaseCoord (y - g.torusLattice j k))⁻¹)) *
        exp ((g.twists.radialTwist (logNorm (g.normalizedBaseCoord (y - g.torusLattice j k))) / 2 : ℝ) * I)) ∧
    CarriesHolomorphicallyAt (B.baseData 0) ⟨fun y => conj (g.twistedBaseCoord (y - g.torusLattice j k)),
      fun y => c.basePotential (scaleParameter c g.depth) .horizontalNeg (g.twistedBaseCoord (y - g.torusLattice j k)), fderiv ℝ ph⟩ id z
def CuspCoordNormalForm (c : ConstantChoice) (g : GluingData) (D : ℝ × ℝ → ℂ) (B : BaseDataFamily) (C : ℝ) : Prop :=
  ∀ σ j k, ∀ z ∈ g.latticeDiskRegion j k, C ≤ B.depth z → ∃ ζ : ℂ → ℂ, IsSmoothNear ζ z ∧
    (∀ᶠ y in 𝓝 z, B.depth y = -2 * (ζ y).re ∧ (exp (ζ y) = conj (g.twistedBaseCoord (y - g.torusLattice j k)) ∨
      exp (-ζ y) = conj (g.twistedBaseCoord (y - g.torusLattice j k)))) ∧
    CarriesHolomorphicallyAt (B.baseData σ) ⟨ζ, fun y => selfInteractionTerm c.lengthOffset (scaleParameter c g.depth) (B.depth y),
      fderiv ℝ fun y => ((-(B.depth y) / 2 : ℝ) : ℂ)⟩ id z
def ConnectionFormAfterDeformation (c : ConstantChoice) (g : GluingData) (D : ℝ × ℝ → ℂ) (B : BaseDataFamily) (C : ℝ) : Prop :=
  ∀ σ, B.deformationTime ≤ σ → ∀ z ∈ g.cuspComplement, (B.baseData σ).phaseDifferential z = fderiv ℝ (fun y => ((-(B.depth y) / 2 : ℝ) : ℂ)) z
def ReflectionAntiholomorphic (c : ConstantChoice) (g : GluingData) (D : ℝ × ℝ → ℂ) (B : BaseDataFamily) (C : ℝ) : Prop :=
  ∀ σ, B.deformationTime ≤ σ → ∀ z ∈ g.cuspComplement, ∀ z', g.IsReflection z z' → (B.baseData σ).logDensity z' = (B.baseData σ).logDensity z ∧
    ((∀ θ n j k, |n| ≤ 1 → z ≠ D (θ, n) + g.torusLattice j k) → ∃ (r : ℂ → ℂ) (a : ℂ), r z = z' ∧ IsSmoothNear r z ∧
      ∀ᶠ y in 𝓝 z, g.IsReflection y (r y) ∧ (B.baseData σ).coord (r y) = -conj ((B.baseData σ).coord y) + a)
def ReflectionCoordRe (c : ConstantChoice) (g : GluingData) (D : ℝ × ℝ → ℂ) (B : BaseDataFamily) (C : ℝ) : Prop :=
  ∀ σ, B.deformationTime ≤ σ → ∀ z ∈ g.cuspComplement, ∀ z', g.IsReflection z z' →
    ∃ m : ℤ, ((B.baseData σ).coord z').re = -((B.baseData σ).coord z).re + m * (B.periods σ 0 1).re
def ReflectionOnStrip (c : ConstantChoice) (g : GluingData) (D : ℝ × ℝ → ℂ) (B : BaseDataFamily) (C : ℝ) : Prop :=
  ∀ σ, B.deformationTime ≤ σ → ∀ z ∈ g.cuspComplement, ∀ z', g.IsReflection z z' → |((B.baseData σ).coord z).re| ≤ π / B.periodScale σ - B.stripMargin →
    (2 * TubeModelGeometry.arctanSinh 1 / B.periodScale σ ≤ ((B.baseData σ).coord z).re → (B.baseData σ).coord z' = -conj ((B.baseData σ).coord z) + (4 * π / 3 : ℝ) * I) ∧
    (((B.baseData σ).coord z).re ≤ -(2 * TubeModelGeometry.arctanSinh 1 / B.periodScale σ) → (B.baseData σ).coord z' = -conj ((B.baseData σ).coord z) - (4 * π / 3 : ℝ) * I)
def PeriodScaleBounds (c : ConstantChoice) (g : GluingData) (D : ℝ × ℝ → ℂ) (B : BaseDataFamily) (C : ℝ) : Prop :=
  ∀ σ, B.deformationTime ≤ σ → 0 < B.periodScale σ ∧ B.periodScale σ ≤ 1 / 100 ∧ |B.offsetCoeff σ| ≤ C ∧ B.periods σ (-1) 2 = 4 * π * I ∧
    2 * π / B.periodScale σ - B.stripMargin ≤ |(B.periods σ 0 1).re| ∧ ∀ j k, (B.periods σ j k).re = (2 * j + k) * (B.periods σ 0 1).re
def PeriodScaleAntitone (c : ConstantChoice) (g : GluingData) (D : ℝ × ℝ → ℂ) (B : BaseDataFamily) (C : ℝ) : Prop :=
  AntitoneOn B.periodScale (Ici B.deformationTime) ∧ C⁻¹ ≤ B.periodScale B.deformationTime ∧ B.periodScale (B.deformationTime + 1) = (g.depth ^ 3)⁻¹
def ExactStrip (c : ConstantChoice) (g : GluingData) (D : ℝ × ℝ → ℂ) (B : BaseDataFamily) (C : ℝ) : Prop :=
  ∀ σ, B.deformationTime ≤ σ → (∀ Z : ℂ, |Z.re| ≤ π / B.periodScale σ - B.stripMargin → ∃ z ∈ g.cuspComplementBoundedLog, (B.baseData σ).coord z = Z) ∧
    ∀ z ∈ g.cuspComplement, |((B.baseData σ).coord z).re| ≤ π / B.periodScale σ - B.stripMargin → B.depth z = 0 ∧
      (B.baseData σ).logDensity z = 2 * Real.log (B.periodScale σ / 2 / Real.cos (B.periodScale σ * ((B.baseData σ).coord z).re / 2)) + B.offsetCoeff σ
def CollarCoord (c : ConstantChoice) (g : GluingData) (D : ℝ × ℝ → ℂ) (B : BaseDataFamily) (C : ℝ) : Prop :=
  ∀ σ, B.deformationTime ≤ σ → (∀ θ n, |n| < 12 → (B.baseData σ).coord (D (θ, n)) =
    2 * ((TubeModelGeometry.arctanSinh n / B.periodScale σ : ℝ) + (θ + 2 / 3 * TubeModelGeometry.argStep n : ℝ) * I)) ∧
    TubeModelGeometry.arctanSinh 12 * 2 / B.periodScale σ ≤ π / B.periodScale σ - B.stripMargin
def UniformChartBounds (c : ConstantChoice) (g : GluingData) (D : ℝ × ℝ → ℂ) (B : BaseDataFamily) (C : ℝ) : Prop :=
  ∀ σ₀ ∈ Icc 0 (B.deformationTime + 1), ∀ z₀ ∈ g.cuspComplementBoundedLog, ∃ m ψ Zh ph Uh bh κ,
    AdaptedChart c g B C σ₀ (if σ₀ ≤ B.deformationTime then Icc (σ₀ - 1) (min (σ₀ + 1) B.deformationTime) else {σ₀}) z₀ m ψ Zh ph Uh bh κ ∧
    (m ≤ C * g.depth ∧ (B.depth z₀ = 0 ∨ m ≤ C * (c.lengthOffset + B.depth z₀)) ∨ B.deformationTime ≤ σ₀ ∧ ∃ j k,
      |((B.baseData σ₀).coord (z₀ + g.torusLattice j k)).re| ≤ π / B.periodScale σ₀ - B.stripMargin ∧
      m ≤ C * (π / B.periodScale σ₀ - |((B.baseData σ₀).coord (z₀ + g.torusLattice j k)).re|))
def FundamentalDomain (c : ConstantChoice) (g : GluingData) (D : ℝ × ℝ → ℂ) (B : BaseDataFamily) (C : ℝ) : Prop :=
  MeasurableSet B.exceptionalSet ∧ B.exceptionalSet ⊆ g.cuspComplement ∧ ∀ z ∈ g.cuspComplement, ∃ j k, z + g.torusLattice j k ∈ B.exceptionalSet
def AreaBound (c : ConstantChoice) (g : GluingData) (D : ℝ × ℝ → ℂ) (B : BaseDataFamily) (C : ℝ) : Prop :=
  ∀ σ, ∀ b, 0 ≤ b → ∫⁻ z in B.exceptionalSet ∩ {z | b ≤ B.depth z},
    ENNReal.ofReal (Real.exp ((B.baseData σ).logDensity z) * |(fderiv ℝ (B.baseData σ).coord z).det|) ≤ ENNReal.ofReal (C / (1 + b))
theorem mk {c g D B C} (hcol : HasCollar c g D B C) (hopn : CuspComplementIsOpen c g D B C) (hcover : CuspComplementCoveredByRegions c g D B C) (hsmZ : CoordSmooth c g D B C) (hsmU : LogDensitySmooth c g D B C) (hsmα : PhaseDifferentialSmooth c g D B C) (hsmb : DepthPeriodOffsetSmooth c g D B C) (hd_le : DeformationTimeMarginBounds c g D B C) (hconst : ConstantOutsideDeformationTime c g D B C) (hinj : CoordInjOn c g D B C) (hclosed : PhaseDifferentialLocallyExact c g D B C) (hdeck : LatticeEquivariant c g D B C) (hbe23 : DepthZeroOnSheet c g D B C) (hbe13 : DepthOnLatticeDisk c g D B C) (hbeR : DepthReflectionInvariant c g D B C) (hz23 : SheetCoordNormalForm c g D B C) (hz13 : LatticeDiskCoordNormalForm c g D B C) (hcusp : CuspCoordNormalForm c g D B C) (hendα : ConnectionFormAfterDeformation c g D B C) (hfold : ReflectionAntiholomorphic c g D B C) (hfoldRe : ReflectionCoordRe c g D B C) (hfoldS : ReflectionOnStrip c g D B C) (hell : PeriodScaleBounds c g D B C) (hell_mono : PeriodScaleAntitone c g D B C) (hstrip : ExactStrip c g D B C) (hcollar : CollarCoord c g D B C) (hchart : UniformChartBounds c g D B C) (hfund : FundamentalDomain c g D B C) (harea : AreaBound c g D B C) : BaseGeometry c g D B C :=
  ⟨hcol, hopn, hcover, hsmZ, hsmU, hsmα, hsmb, hd_le, hconst, hinj, hclosed, hdeck, hbe23, hbe13, hbeR, hz23, hz13, hcusp, hendα, hfold, hfoldRe, hfoldS, hell, hell_mono, hstrip, hcollar, hchart, hfund, harea⟩
end MonopoleEquations.BubbleGluing.BaseGeometryConditions
