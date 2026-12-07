import MonopoleEquations.LinearizationLimits.EllipticExtendedLinearization
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ExtendedLinearizationAssembly

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}

theorem integral_zero (hMA : IntegralPropertiesHold) (G : OrthonormalFrameMetric 𝒜) : G.integral (fun _ _ => (0 : ℝ)) = 0 := by
  have := (hMA G).integral_const_mul 0 (fun _ _ => (0 : ℝ))
  simpa using this

theorem l2Inner_add_left (hCA : HasSmoothSectionCalculus) (hMA : IntegralPropertiesHold) (M : CompatibleMetric B) {W : Type} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {κ : TransitionCocycle 𝒜 W} (hκ : κ.IsOrthogonalCocycle) {y y' L : 𝒜.LocalFamily W}
    (hy : κ.IsSmoothSection y) (hy' : κ.IsSmoothSection y') (hL : κ.IsSmoothSection L) : M.l2Inner (y + y') L = M.l2Inner y L + M.l2Inner y' L := by
  unfold CompatibleMetric.l2Inner
  rw [← (hMA M.frameGeometry).integral_add ((hCA M.frameGeometry κ κ).isSmooth_inner hκ hy hL).1 ((hCA M.frameGeometry κ κ).isSmooth_inner hκ hy' hL).1]
  congr 1; funext a x; exact inner_add_left _ _ _

theorem l2Inner_smul_left (hMA : IntegralPropertiesHold) (M : CompatibleMetric B) {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (k : ℝ) (y L : 𝒜.LocalFamily W) : M.l2Inner (k • y) L = k * M.l2Inner y L := by
  unfold CompatibleMetric.l2Inner
  rw [← (hMA M.frameGeometry).integral_const_mul]
  congr 1; funext a x; exact real_inner_smul_left _ _ _

theorem l2Inner_zero_left (hMA : IntegralPropertiesHold) (M : CompatibleMetric B) {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (L : 𝒜.LocalFamily W) : M.l2Inner (0 : 𝒜.LocalFamily W) L = 0 := by
  unfold CompatibleMetric.l2Inner
  have e : (fun a x => ⟪(0 : 𝒜.LocalFamily W) a x, L a x⟫) = fun _ _ => (0 : ℝ) := by
    funext a x; exact inner_zero_left _
  rw [e]; exact integral_zero hMA M.frameGeometry

def equationPart (y : 𝒜.LocalFamily (OrthogonalSum (DeformationDomainFiber r s V) (DeformationTargetFiber r s V))) : 𝒜.LocalFamily (EquationFibre r s V) := fun a x =>
  orthogonalSumMk (y a x).fst.snd.snd (y a x).snd.fst
def positiveSpinorPart (y : 𝒜.LocalFamily (OrthogonalSum (DeformationDomainFiber r s V) (DeformationTargetFiber r s V))) : 𝒜.LocalFamily V := fun a x => (y a x).fst.fst
def ofEquationAndSpinor (y : 𝒜.LocalFamily (EquationFibre r s V)) (h : 𝒜.LocalFamily V) : 𝒜.LocalFamily (OrthogonalSum (DeformationDomainFiber r s V) (DeformationTargetFiber r s V)) := fun a x =>
  orthogonalSumMk (orthogonalSumMk (h a x) (orthogonalSumMk 0 (y a x).fst)) (orthogonalSumMk (y a x).snd 0)
def ofSpinorAndDeformation (ψ : 𝒜.LocalFamily V) (u : 𝒜.LocalFamily (ConfigurationFibre r s V)) : 𝒜.LocalFamily (OrthogonalSum (DeformationTargetFiber r s V) (DeformationDomainFiber r s V)) := fun a x =>
  orthogonalSumMk (orthogonalSumMk (ψ a x) (u a x).fst) (orthogonalSumMk (u a x).snd 0)

theorem ofEquationAndSpinor_mem_smoothSections (hCA : HasSmoothSectionCalculus) (M : CompatibleMetric B) {y : 𝒜.LocalFamily (EquationFibre r s V)} {h : 𝒜.LocalFamily V} (hy : y ∈ B.equationCocycle.smoothSections)
    (hh : h ∈ B.positiveActionCocycle.smoothSections) : ofEquationAndSpinor y h ∈ (B.positiveFieldCocycle.orthogonalSum B.negativeFieldCocycle).smoothSections := by
  refine ⟨isSmoothSection_orthogonalSumMk hCA M.frameGeometry (isSmoothSection_orthogonalSumMk hCA M.frameGeometry hh.1 (isSmoothSection_orthogonalSumMk hCA M.frameGeometry (isSmoothSection_zero hCA M.frameGeometry)
    (isSmoothSection_fst hCA M.frameGeometry hy.1))) (isSmoothSection_orthogonalSumMk hCA M.frameGeometry (isSmoothSection_snd hCA M.frameGeometry hy.1) (isSmoothSection_zero hCA M.frameGeometry)),
    fun a x hx => ?_⟩
  show orthogonalSumMk (orthogonalSumMk (h a x) (orthogonalSumMk 0 (y a x).fst)) (orthogonalSumMk (y a x).snd 0) = 0
  rw [hy.2 a x hx, hh.2 a x hx]; rfl

theorem ofSpinorAndConfiguration_mem_smoothSections (hCA : HasSmoothSectionCalculus) (M : CompatibleMetric B) {ψ : 𝒜.LocalFamily V} {u : 𝒜.LocalFamily (ConfigurationFibre r s V)} (hψ : ψ ∈ B.negativeActionCocycle.smoothSections)
    (hu : u ∈ B.configCocycle.smoothSections) : ofSpinorAndDeformation ψ u ∈ (B.negativeFieldCocycle.orthogonalSum B.positiveFieldCocycle).smoothSections := by
  refine ⟨isSmoothSection_orthogonalSumMk hCA M.frameGeometry (isSmoothSection_orthogonalSumMk hCA M.frameGeometry hψ.1 (isSmoothSection_fst hCA M.frameGeometry hu.1))
    (isSmoothSection_orthogonalSumMk hCA M.frameGeometry (isSmoothSection_snd hCA M.frameGeometry hu.1) (isSmoothSection_zero hCA M.frameGeometry)), fun a x hx => ?_⟩
  show orthogonalSumMk (orthogonalSumMk (ψ a x) (u a x).fst) (orthogonalSumMk (u a x).snd 0) = 0
  rw [hψ.2 a x hx, hu.2 a x hx]; rfl

theorem configurationPart_mem_smoothSections (hCA : HasSmoothSectionCalculus) (M : CompatibleMetric B) (s : (B.negativeFieldCocycle.orthogonalSum B.positiveFieldCocycle).smoothSections) : configurationPart s.1 ∈ B.configCocycle.smoothSections := by
  refine ⟨isSmoothSection_orthogonalSumMk hCA M.frameGeometry (isSmoothSection_snd hCA M.frameGeometry (isSmoothSection_fst hCA M.frameGeometry s.2.1))
    (isSmoothSection_fst hCA M.frameGeometry (isSmoothSection_snd hCA M.frameGeometry s.2.1)), fun a x hx => ?_⟩
  show orthogonalSumMk (s.1 a x).fst.snd (s.1 a x).snd.fst = 0
  rw [s.2.2 a x hx]; rfl

theorem spinorComponent_mem_smoothSections (hCA : HasSmoothSectionCalculus) (M : CompatibleMetric B) (s : (B.negativeFieldCocycle.orthogonalSum B.positiveFieldCocycle).smoothSections) : spinorComponent s.1 ∈ B.negativeActionCocycle.smoothSections := by
  refine ⟨isSmoothSection_fst hCA M.frameGeometry (isSmoothSection_fst hCA M.frameGeometry s.2.1), fun a x hx => ?_⟩
  show (s.1 a x).fst.fst = 0
  rw [s.2.2 a x hx]; rfl

theorem equationPart_mem_smoothSections (hCA : HasSmoothSectionCalculus) (M : CompatibleMetric B) (y : (B.positiveFieldCocycle.orthogonalSum B.negativeFieldCocycle).smoothSections) : equationPart y.1 ∈ B.equationCocycle.smoothSections := by
  refine ⟨isSmoothSection_orthogonalSumMk hCA M.frameGeometry (isSmoothSection_snd hCA M.frameGeometry (isSmoothSection_snd hCA M.frameGeometry (isSmoothSection_fst hCA M.frameGeometry y.2.1)))
    (isSmoothSection_fst hCA M.frameGeometry (isSmoothSection_snd hCA M.frameGeometry y.2.1)), fun a x hx => ?_⟩
  show orthogonalSumMk (y.1 a x).fst.snd.snd (y.1 a x).snd.fst = 0
  rw [y.2.2 a x hx]; rfl

theorem positiveSpinorPart_mem_smoothSections (hCA : HasSmoothSectionCalculus) (M : CompatibleMetric B) (y : (B.positiveFieldCocycle.orthogonalSum B.negativeFieldCocycle).smoothSections) : positiveSpinorPart y.1 ∈ B.positiveActionCocycle.smoothSections := by
  refine ⟨isSmoothSection_fst hCA M.frameGeometry (isSmoothSection_fst hCA M.frameGeometry y.2.1), fun a x hx => ?_⟩
  show (y.1 a x).fst.fst = 0
  rw [y.2.2 a x hx]; rfl

set_option maxHeartbeats 1600000 in
theorem zerothInner_eq_l2Inner_linearized (hCA : HasSmoothSectionCalculus) (hMA : IntegralPropertiesHold) (hDG : DeformationOperatorGlobalProperties) (hLS : LinearizationMapsSections) (hP : P.IsQuaternionicUnitary) (M : CompatibleMetric B)
    (p : ThickeningChoice 𝒜 r s V) (z : StabilizedConfiguration 𝒜 r s V p.numWords) (τ : GaugeFactor r s → ℝ) (hp : p.IsAdmissible B) (hx : p.extension.IsAdmissible P)
    (hc : M.IsSmoothConfigurationSection z.configuration) {σS' : InnerProductScale (B.positiveFieldCocycle.orthogonalSum B.negativeFieldCocycle).smoothSections} (hS'l : ZerothInnerEqIntegral M.frameGeometry σS')
    (T : (B.negativeFieldCocycle.orthogonalSum B.positiveFieldCocycle).smoothSections →ₗ[ℝ] (B.positiveFieldCocycle.orthogonalSum B.negativeFieldCocycle).smoothSections)
    (Wo : (StandardInnerSpace p.numWords × StandardInnerSpace p.numWords) →ₗ[ℝ] (B.positiveFieldCocycle.orthogonalSum B.negativeFieldCocycle).smoothSections)
    (hcomp : ∀ u c' cF a, ∀ x ∈ 𝒜.chartTarget a,
        ((T u + Wo (c', cF)).1 a x).fst.fst = z.linearizedAdjointEquation M (configurationPart u.1) (spinorComponent u.1, c', cF) a x ∧
        ((T u + Wo (c', cF)).1 a x).fst.snd.snd = (z.linearizedFieldEquations M τ (configurationPart u.1) (spinorComponent u.1, c', cF) a x).fst ∧
        ((T u + Wo (c', cF)).1 a x).snd.fst = (z.linearizedFieldEquations M τ (configurationPart u.1) (spinorComponent u.1, c', cF) a x).snd)
    (y' : (B.positiveFieldCocycle.orthogonalSum B.negativeFieldCocycle).smoothSections) (hl0 : ∀ a, ∀ x ∈ 𝒜.chartTarget a, (y'.1 a x).fst.snd.fst = 0)
    (hb0 : ∀ a, ∀ x ∈ 𝒜.chartTarget a, (y'.1 a x).snd.snd = 0) (u : (B.negativeFieldCocycle.orthogonalSum B.positiveFieldCocycle).smoothSections) (c' cF : StandardInnerSpace p.numWords) :
    σS'.innerForm 0 y' (T u + Wo (c', cF)) = M.l2Inner (equationPart y'.1) (z.linearizedFieldEquations M τ (configurationPart u.1) (spinorComponent u.1, c', cF)) +
      M.l2Inner (positiveSpinorPart y'.1) (z.linearizedAdjointEquation M (configurationPart u.1) (spinorComponent u.1, c', cF)) := by
  obtain ⟨-, -, -, hPV, -, -, -, -, hYV, -, -⟩ := isOrthogonalCocycle_fieldBundles hDG hCA hP M
  obtain ⟨hY, hH, -⟩ := (hLS r s V X P 𝒜 B M hP p z τ hp hx hc).2 (configurationPart u.1) (configurationPart_mem_smoothSections hCA M u)
    (spinorComponent u.1, c', cF) (spinorComponent_mem_smoothSections hCA M u)
  rw [hS'l]
  unfold CompatibleMetric.l2Inner
  rw [← integral_inner_add_inner M.frameGeometry hCA hMA hYV hPV (equationPart_mem_smoothSections hCA M y').1 hY (positiveSpinorPart_mem_smoothSections hCA M y').1 hH]
  refine (hMA M.frameGeometry).integral_congr fun a x hx' => ?_
  obtain ⟨e1, e2, e3⟩ := hcomp u c' cF a x hx'
  beta_reduce
  rw [inner_orthogonalSum_eq (y'.1 a x), inner_orthogonalSum_eq (y'.1 a x).fst, inner_orthogonalSum_eq (y'.1 a x).fst.snd,
    inner_orthogonalSum_eq (y'.1 a x).snd, e1, e2, e3, hl0 a x hx', hb0 a x hx', inner_zero_left, inner_zero_left,
    inner_orthogonalSum_eq (equationPart y'.1 a x)]
  simp only [equationPart, positiveSpinorPart, orthogonalSumMk_fst, orthogonalSumMk_snd]
  ring
end

end ExtendedLinearizationAssembly
end MonopoleEquations
