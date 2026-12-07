import MonopoleEquations.CollarDepthCharts.GluedFrameData
import MonopoleEquations.QuotientGluingModel.CoverCoordinatesAndCollar
import MonopoleEquations.QuasiCharts.TubeModelDefs
open scoped Manifold ContDiff Topology Real RealInnerProductSpace ENNReal ComplexConjugate
open Set Metric Filter MeasureTheory FourManifoldQuotient Complex
noncomputable section
namespace MonopoleEquations

def JetBoundedOn {E A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup A] [NormedSpace ℝ A]
    (k : ℕ) (C : ℝ) (S : Set E) (f : E → A) : Prop :=
  ∀ x ∈ S, IsSmoothNear f x ∧ ∀ j ≤ k, ‖iteratedFDeriv ℝ j f x‖ ≤ C

structure HolomorphicFibreData where
  coord : ℂ → ℂ
  logDensity : ℂ → ℝ
  phaseDifferential : ℂ → (ℂ →L[ℝ] ℂ)

def CarriesHolomorphicallyAt (D D' : HolomorphicFibreData) (φ : ℂ → ℂ) (z : ℂ) : Prop := ∃ G h : ℂ → ℂ, AnalyticAt ℂ G (D.coord z) ∧
  deriv G (D.coord z) ≠ 0 ∧ AnalyticAt ℂ h (D.coord z) ∧ IsSmoothNear φ z ∧ ∀ᶠ y in 𝓝 z, D'.coord (φ y) = G (D.coord y) ∧
    D'.logDensity (φ y) + 2 * logNorm (deriv G (D.coord y)) = D.logDensity y ∧
    (D'.phaseDifferential (φ y)).comp (fderiv ℝ φ y) = D.phaseDifferential y + fderiv ℝ (h ∘ D.coord) y

namespace BubbleGluing
namespace GluingData
variable (g : GluingData)
def normalizedBaseCoord (z : ℂ) : ℂ := g.horizontalNegBaseCoord (localCoordAtOne (exp z))
def twistedBaseCoord (z : ℂ) : ℂ := g.normalizedBaseCoord z * exp (-(g.twists.radialTwist (logNorm (g.normalizedBaseCoord z)) : ℝ) * I)
def sheetRegion (j : ℤ) : Set ℂ := {z | |z.re - j * g.depth| < 3 / 5 * g.depth ∧ -(6 / 5 * g.depth) < logNorm (localCoordAtOne (exp (z - j * g.depth))) ∧
  exp (z - j * g.depth) ≠ 1}
def latticeDiskRegion (j k : ℤ) : Set ℂ := {z | z ∈ g.cuspComplement ∧ ‖z - g.torusLattice j k‖ < 1 ∧ -(6 / 5 * g.depth) < logNorm (localCoordAtOne (g.normalizedBaseCoord (z - g.torusLattice j k))) ∧
  g.normalizedBaseCoord (z - g.torusLattice j k) ≠ 1}
def cuspComplementBoundedLog : Set ℂ := {z | z ∈ g.cuspComplement ∧ ∀ j k : ℤ, ‖z - g.torusLattice j k‖ < 1 → |g.scaledLogNorm (g.normalizedBaseCoord (z - g.torusLattice j k))| ≤ 240}
end GluingData

structure BaseDataFamily where
  baseData : ℝ → HolomorphicFibreData
  depth : ℂ → ℝ
  deformationTime : ℝ
  periodScale : ℝ → ℝ
  offsetCoeff : ℝ → ℝ
  periods : ℝ → ℤ → ℤ → ℂ
  exceptionalSet : Set ℂ
  stripMargin : ℝ

structure AdaptedChart (c : ConstantChoice) (g : GluingData) (B : BaseDataFamily) (C : ℝ) (σ₀ : ℝ) (Wd : Set ℝ) (z₀ : ℂ) (m : ℝ)
    (ψ : ℂ → ℂ) (Zh ph : ℝ × ℂ → ℂ) (Uh bh : ℝ × ℂ → ℝ) (κ : ℂ → ℝ) : Prop where
  map_zero : ψ 0 = z₀
  mapsTo_ball : MapsTo ψ (ball 0 1) g.cuspComplement
  contDiffOn_shear : ContDiffOn ℝ ∞ κ (ball 0 1)
  coord_base_eq : ∀ ξ ∈ ball (0 : ℂ) 1, Zh (σ₀, ξ) = ξ
  jetBound : JetBoundedOn 15 C (Wd ×ˢ ball 0 1) Zh ∧ JetBoundedOn 15 C (Wd ×ˢ ball 0 1) ph ∧ JetBoundedOn 15 C (Wd ×ˢ ball 0 1) Uh ∧
    JetBoundedOn 15 C (Wd ×ˢ ball 0 1) bh
  norm_le_fderiv_coord : ∀ σ ∈ Wd, ∀ ξ ∈ ball (0 : ℂ) 1, ∀ v, ‖v‖ ≤ C * ‖fderiv ℝ (fun y => Zh (σ, y)) ξ v‖
  carriesHolomorphicallyAt : ∀ σ ∈ Wd, ∀ ξ ∈ ball (0 : ℂ) 1,
    CarriesHolomorphicallyAt ⟨fun y => Zh (σ, y), fun y => Uh (σ, y), fderiv ℝ fun y => ph (σ, y) + κ y * I⟩ (B.baseData σ) ψ ξ
  divGrad_density_ge_inv : ∀ σ ∈ Wd, ∀ ξ ∈ ball (0 : ℂ) 1, ∃ Ut : ℂ → ℝ, IsSmoothNear Ut (Zh (σ, ξ)) ∧
    (∀ᶠ y in 𝓝 ξ, Uh (σ, y) = Ut (Zh (σ, y))) ∧ C⁻¹ ≤ Laplacian.laplacian Ut (Zh (σ, ξ))
  exists_depth_eq_re_analytic_add : ∀ σ ∈ Wd, ∀ ξ ∈ ball (0 : ℂ) 1, ∃ h : ℂ → ℂ, AnalyticAt ℂ h (Zh (σ, ξ)) ∧
    ∀ᶠ y in 𝓝 ξ, B.depth (ψ y) = (h (Zh (σ, y))).re + bh (σ, y)
  logDepth_jetBound : JetBoundedOn 15 C (ball 0 1) (fun ξ => Real.log (c.lengthOffset + B.depth (ψ ξ)) - Real.log (c.lengthOffset + B.depth z₀)) ∧
    ∀ ξ ∈ ball (0 : ℂ) 1, ‖fderiv ℝ (fun ξ => Real.log (c.lengthOffset + B.depth (ψ ξ))) ξ‖ ≤ 1 / 100
  card_lattice_preimage_le : ∀ ξ, ∃ T : Finset ℂ, (T.card : ℝ) ≤ m ∧
    ∀ ξ' ∈ ball (0 : ℂ) 1, (∃ j k, ψ ξ' = ξ + g.torusLattice j k) → ξ' ∈ T

structure SymmetricNeckParametrization (g : GluingData) (D : ℝ × ℝ → ℂ) : Prop where
  isLocalDiffeomorphAt : ∀ θ n, |n| < 12 → IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ D (θ, n)
  periodic : ∀ θ n, |n| < 12 → D (θ + 2 * π, n) = D (θ, n) + g.torusLattice (-1) 2
  eq_of_eq_add_torusLattice : ∀ θ n θ' n' j k, |n| < 12 → |n'| < 12 → D (θ', n') = D (θ, n) + g.torusLattice j k →
    n' = n ∧ ∃ m : ℤ, θ' = θ + m * (2 * π)
  isReflection_neg : ∀ θ n, |n| < 12 → g.IsReflection (D (θ, n)) (D (θ, -n))
  mem_cuspComplementBoundedLog : ∀ θ n, |n| < 12 → D (θ, n) ∈ g.cuspComplementBoundedLog
  strictMono_im : StrictMono fun θ => (D (θ, 0)).im
  side_pos : ∀ θ n, 0 < n → n < 12 → 0 < 2 * g.areaCoord (D (θ, n)).re + g.twists.angularTwist (D (θ, n)).im

structure BaseGeometry (c : ConstantChoice) (g : GluingData) (D : ℝ × ℝ → ℂ) (B : BaseDataFamily) (C : ℝ) : Prop where
  collar : SymmetricNeckParametrization g D
  isOpen_cuspComplement : IsOpen g.cuspComplement
  mem_sheet_or_mem_latticeDisk : ∀ z ∈ g.cuspComplement, (∃ j, z ∈ g.sheetRegion j) ∨ ∃ j k, z ∈ g.latticeDiskRegion j k
  contDiffOn_coord : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => (B.baseData p.1).coord p.2) (univ ×ˢ g.cuspComplement)
  contDiffOn_density : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => (B.baseData p.1).logDensity p.2) (univ ×ˢ g.cuspComplement)
  contDiffOn_connectionForm : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => (B.baseData p.1).phaseDifferential p.2) (univ ×ˢ g.cuspComplement)
  contDiffOn_depth_contDiff_length_coeff : ContDiffOn ℝ ∞ B.depth g.cuspComplement ∧ ContDiff ℝ ∞ B.periodScale ∧ ContDiff ℝ ∞ B.offsetCoeff
  threshold_margin_bounds : 1 ≤ B.deformationTime ∧ B.deformationTime ≤ C * Real.log g.depth ∧ 1 ≤ B.stripMargin ∧ B.stripMargin ≤ C
  data_const_outside_interval : (∀ σ ≤ 0, B.baseData σ = B.baseData 0) ∧ ∀ σ, B.deformationTime + 1 ≤ σ → B.baseData σ = B.baseData (B.deformationTime + 1) ∧ B.periodScale σ = B.periodScale (B.deformationTime + 1)
  injOn_coord_cuspComplement : ∀ σ, InjOn (B.baseData σ).coord g.cuspComplement
  exists_local_primitive_form : ∀ σ, ∀ z ∈ g.cuspComplement, ∃ ph : ℂ → ℂ, IsSmoothNear ph z ∧ ∀ᶠ y in 𝓝 z, (B.baseData σ).phaseDifferential y = fderiv ℝ ph y
  lattice_translate_coord_add : ∀ σ j k, ∀ z ∈ g.cuspComplement, z + g.torusLattice j k ∈ g.cuspComplement ∧ (B.baseData σ).coord (z + g.torusLattice j k) = (B.baseData σ).coord z + B.periods σ j k ∧
    (B.baseData σ).logDensity (z + g.torusLattice j k) = (B.baseData σ).logDensity z ∧ B.depth (z + g.torusLattice j k) = B.depth z ∧
    CarriesHolomorphicallyAt (B.baseData σ) (B.baseData σ) (fun y => y + g.torusLattice j k) z
  depth_eq_zero_of_mem_deckBase : ∀ j, ∀ z ∈ g.sheetRegion j, z ∈ g.cuspComplement ∧ B.depth z = 0
  depth_eq_triangularEndDepthSum_of_mem : ∀ j k, ∀ z ∈ g.latticeDiskRegion j k, B.depth z = c.triangularEndDepthSum .horizontalNeg (g.twistedBaseCoord (z - g.torusLattice j k))
  depth_eq_of_isReflection : ∀ z ∈ g.cuspComplement, ∀ z', g.IsReflection z z' → z' ∈ g.cuspComplement ∧ B.depth z' = B.depth z
  exists_local_log_of_mem_deckBase : ∀ j, ∀ z ∈ g.sheetRegion j, ∃ ph : ℂ → ℂ, IsSmoothNear ph z ∧ (∀ᶠ y in 𝓝 z, exp (ph y) =
      (Real.exp (rampedDepthCorrection c.initialDepth .horizontalDeck (exp (y - j * g.depth))) : ℝ) * exp (-π * g.twists.areaTwist (g.areaCoord (y.re - j * g.depth)) * I) *
        (unitVector (cutoffOneSubAtThreePoints (exp (y - j * g.depth))))⁻¹) ∧
    CarriesHolomorphicallyAt (B.baseData 0) ⟨fun y => exp (y - j * g.depth), fun y => c.basePotential (scaleParameter c g.depth) .horizontalDeck (exp (y - j * g.depth)),
      fderiv ℝ ph⟩ id z
  exists_local_log_of_mem_bubbleBase : ∀ j k, ∀ z ∈ g.latticeDiskRegion j k, ∃ ph : ℂ → ℂ, IsSmoothNear ph z ∧ (∀ᶠ y in 𝓝 z, exp (ph y) =
      (Real.exp (rampedDepthCorrection c.initialDepth .horizontalNeg (g.twistedBaseCoord (y - g.torusLattice j k))) : ℝ) * conj (unitVector (cutoffOneSubAtThreePoints (g.normalizedBaseCoord (y - g.torusLattice j k))⁻¹)) *
        exp ((g.twists.radialTwist (logNorm (g.normalizedBaseCoord (y - g.torusLattice j k))) / 2 : ℝ) * I)) ∧
    CarriesHolomorphicallyAt (B.baseData 0) ⟨fun y => conj (g.twistedBaseCoord (y - g.torusLattice j k)),
      fun y => c.basePotential (scaleParameter c g.depth) .horizontalNeg (g.twistedBaseCoord (y - g.torusLattice j k)), fderiv ℝ ph⟩ id z
  exists_cusp_coord_of_le_depth : ∀ σ j k, ∀ z ∈ g.latticeDiskRegion j k, C ≤ B.depth z → ∃ ζ : ℂ → ℂ, IsSmoothNear ζ z ∧
    (∀ᶠ y in 𝓝 z, B.depth y = -2 * (ζ y).re ∧ (exp (ζ y) = conj (g.twistedBaseCoord (y - g.torusLattice j k)) ∨
      exp (-ζ y) = conj (g.twistedBaseCoord (y - g.torusLattice j k)))) ∧
    CarriesHolomorphicallyAt (B.baseData σ) ⟨ζ, fun y => selfInteractionTerm c.lengthOffset (scaleParameter c g.depth) (B.depth y),
      fderiv ℝ fun y => ((-(B.depth y) / 2 : ℝ) : ℂ)⟩ id z
  form_eq_fderiv_neg_half_depth : ∀ σ, B.deformationTime ≤ σ → ∀ z ∈ g.cuspComplement, (B.baseData σ).phaseDifferential z = fderiv ℝ (fun y => ((-(B.depth y) / 2 : ℝ) : ℂ)) z
  potential_eq_of_isReflection : ∀ σ, B.deformationTime ≤ σ → ∀ z ∈ g.cuspComplement, ∀ z', g.IsReflection z z' → (B.baseData σ).logDensity z' = (B.baseData σ).logDensity z ∧
    ((∀ θ n j k, |n| ≤ 1 → z ≠ D (θ, n) + g.torusLattice j k) → ∃ (r : ℂ → ℂ) (a : ℂ), r z = z' ∧ IsSmoothNear r z ∧
      ∀ᶠ y in 𝓝 z, g.IsReflection y (r y) ∧ (B.baseData σ).coord (r y) = -conj ((B.baseData σ).coord y) + a)
  coord_re_of_isReflection : ∀ σ, B.deformationTime ≤ σ → ∀ z ∈ g.cuspComplement, ∀ z', g.IsReflection z z' →
    ∃ m : ℤ, ((B.baseData σ).coord z').re = -((B.baseData σ).coord z).re + m * (B.periods σ 0 1).re
  coord_of_isReflection_of_mem_strip : ∀ σ, B.deformationTime ≤ σ → ∀ z ∈ g.cuspComplement, ∀ z', g.IsReflection z z' → |((B.baseData σ).coord z).re| ≤ π / B.periodScale σ - B.stripMargin →
    (2 * TubeModelGeometry.arctanSinh 1 / B.periodScale σ ≤ ((B.baseData σ).coord z).re → (B.baseData σ).coord z' = -conj ((B.baseData σ).coord z) + (4 * π / 3 : ℝ) * I) ∧
    (((B.baseData σ).coord z).re ≤ -(2 * TubeModelGeometry.arctanSinh 1 / B.periodScale σ) → (B.baseData σ).coord z' = -conj ((B.baseData σ).coord z) - (4 * π / 3 : ℝ) * I)
  length_bounds_and_period : ∀ σ, B.deformationTime ≤ σ → 0 < B.periodScale σ ∧ B.periodScale σ ≤ 1 / 100 ∧ |B.offsetCoeff σ| ≤ C ∧ B.periods σ (-1) 2 = 4 * π * I ∧
    2 * π / B.periodScale σ - B.stripMargin ≤ |(B.periods σ 0 1).re| ∧ ∀ j k, (B.periods σ j k).re = (2 * j + k) * (B.periods σ 0 1).re
  antitoneOn_length : AntitoneOn B.periodScale (Ici B.deformationTime) ∧ C⁻¹ ≤ B.periodScale B.deformationTime ∧ B.periodScale (B.deformationTime + 1) = (g.depth ^ 3)⁻¹
  coord_surjOn_strip : ∀ σ, B.deformationTime ≤ σ → (∀ Z : ℂ, |Z.re| ≤ π / B.periodScale σ - B.stripMargin → ∃ z ∈ g.cuspComplementBoundedLog, (B.baseData σ).coord z = Z) ∧
    ∀ z ∈ g.cuspComplement, |((B.baseData σ).coord z).re| ≤ π / B.periodScale σ - B.stripMargin → B.depth z = 0 ∧
      (B.baseData σ).logDensity z = 2 * Real.log (B.periodScale σ / 2 / Real.cos (B.periodScale σ * ((B.baseData σ).coord z).re / 2)) + B.offsetCoeff σ
  coord_collar_eq : ∀ σ, B.deformationTime ≤ σ → (∀ θ n, |n| < 12 → (B.baseData σ).coord (D (θ, n)) =
    2 * ((TubeModelGeometry.arctanSinh n / B.periodScale σ : ℝ) + (θ + 2 / 3 * TubeModelGeometry.argStep n : ℝ) * I)) ∧
    TubeModelGeometry.arctanSinh 12 * 2 / B.periodScale σ ≤ π / B.periodScale σ - B.stripMargin
  exists_chart : ∀ σ₀ ∈ Icc 0 (B.deformationTime + 1), ∀ z₀ ∈ g.cuspComplementBoundedLog, ∃ m ψ Zh ph Uh bh κ,
    AdaptedChart c g B C σ₀ (if σ₀ ≤ B.deformationTime then Icc (σ₀ - 1) (min (σ₀ + 1) B.deformationTime) else {σ₀}) z₀ m ψ Zh ph Uh bh κ ∧
    (m ≤ C * g.depth ∧ (B.depth z₀ = 0 ∨ m ≤ C * (c.lengthOffset + B.depth z₀)) ∨ B.deformationTime ≤ σ₀ ∧ ∃ j k,
      |((B.baseData σ₀).coord (z₀ + g.torusLattice j k)).re| ≤ π / B.periodScale σ₀ - B.stripMargin ∧
      m ≤ C * (π / B.periodScale σ₀ - |((B.baseData σ₀).coord (z₀ + g.torusLattice j k)).re|))
  measurableSet_fundamentalDomain : MeasurableSet B.exceptionalSet ∧ B.exceptionalSet ⊆ g.cuspComplement ∧ ∀ z ∈ g.cuspComplement, ∃ j k, z + g.torusLattice j k ∈ B.exceptionalSet
  lintegral_superlevel_bound : ∀ σ, ∀ b, 0 ≤ b → ∫⁻ z in B.exceptionalSet ∩ {z | b ≤ B.depth z},
    ENNReal.ofReal (Real.exp ((B.baseData σ).logDensity z) * |(fderiv ℝ (B.baseData σ).coord z).det|) ≤ ENNReal.ofReal (C / (1 + b))

def EventuallyExistsBaseGeometry : Prop := ∀ᶠ c in constantChoiceFilter, ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ L in atTop,
  ∃ (g : GluingData) (D : ℝ × ℝ → ℂ) (B : BaseDataFamily), g.params = c.parameters ∧ g.depth = L ∧ BaseGeometry c g D B C

end BubbleGluing
end MonopoleEquations
