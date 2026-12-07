import MonopoleEquations.LinearizationLimits.ExtendedLinearizationComponents
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ExtendedLinearizationAssembly

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}

set_option maxHeartbeats 1600000 in
theorem exists_finiteDimensional_coker (hCA : HasSmoothSectionCalculus) (hMA : IntegralPropertiesHold) (hDG : DeformationOperatorGlobalProperties) (hLS : LinearizationMapsSections) (hEH : EllipticRangeKernelDecomposition) (hP : P.IsQuaternionicUnitary)
    (M : CompatibleMetric B) (p : ThickeningChoice 𝒜 r s V) (z : StabilizedConfiguration 𝒜 r s V p.numWords) (τ : GaugeFactor r s → ℝ) (hp : p.IsAdmissible B) (hx : p.extension.IsAdmissible P)
    (hc : M.IsSmoothConfigurationSection z.configuration) {σS : InnerProductScale (B.negativeFieldCocycle.orthogonalSum B.positiveFieldCocycle).smoothSections} {σS' : InnerProductScale (B.positiveFieldCocycle.orthogonalSum B.negativeFieldCocycle).smoothSections}
    (hS'l : ZerothInnerEqIntegral M.frameGeometry σS') (hg : σS.IsAdmissible) (hg' : σS'.IsAdmissible)
    (T : (B.negativeFieldCocycle.orthogonalSum B.positiveFieldCocycle).smoothSections →ₗ[ℝ] (B.positiveFieldCocycle.orthogonalSum B.negativeFieldCocycle).smoothSections)
    (Ts : (B.positiveFieldCocycle.orthogonalSum B.negativeFieldCocycle).smoothSections →ₗ[ℝ] (B.negativeFieldCocycle.orthogonalSum B.positiveFieldCocycle).smoothSections)
    (Wo : (StandardInnerSpace p.numWords × StandardInnerSpace p.numWords) →ₗ[ℝ] (B.positiveFieldCocycle.orthogonalSum B.negativeFieldCocycle).smoothSections) (hell : InnerProductScale.IsElliptic σS σS' T Ts)
    (hcomp : ∀ u c' cF a, ∀ x ∈ 𝒜.chartTarget a,
        ((T u + Wo (c', cF)).1 a x).fst.fst = z.linearizedAdjointEquation M (configurationPart u.1) (spinorComponent u.1, c', cF) a x ∧
        ((T u + Wo (c', cF)).1 a x).fst.snd.snd = (z.linearizedFieldEquations M τ (configurationPart u.1) (spinorComponent u.1, c', cF) a x).fst ∧
        ((T u + Wo (c', cF)).1 a x).snd.fst = (z.linearizedFieldEquations M τ (configurationPart u.1) (spinorComponent u.1, c', cF) a x).snd) :
    ∃ C : Submodule ℝ (𝒜.LocalFamily (EquationFibre r s V) × 𝒜.LocalFamily V), FiniteDimensional ℝ C ∧
      ∀ y h, z.IsOrthogonalToRange M τ y h ↔ (y, h) ∈ C := by
  obtain ⟨-, -, -, hPV, -, -, -, -, hYV, -, -⟩ := isOrthogonalCocycle_fieldBundles hDG hCA hP M
  have hlin := (hLS r s V X P 𝒜 B M hP p z τ hp hx hc).2
  let C : Submodule ℝ (𝒜.LocalFamily (EquationFibre r s V) × 𝒜.LocalFamily V) :=
    { carrier := {q | z.IsOrthogonalToRange M τ q.1 q.2}
      add_mem' := by
        rintro ⟨y, h⟩ ⟨y', h'⟩ ⟨hy, hh, H⟩ ⟨hy', hh', H'⟩
        refine ⟨B.equationCocycle.smoothSections.add_mem hy hy', B.positiveActionCocycle.smoothSections.add_mem hh hh', fun u hu ξ hξ => ?_⟩
        obtain ⟨hY, hH, -⟩ := hlin u hu ξ hξ
        show M.l2Inner (y + y') _ + M.l2Inner (h + h') _ = 0
        rw [l2Inner_add_left hCA hMA M hYV hy.1 hy'.1 hY, l2Inner_add_left hCA hMA M hPV hh.1 hh'.1 hH]
        have e1 := H u hu ξ hξ
        have e2 := H' u hu ξ hξ
        simp only at e1 e2
        linarith
      zero_mem' := ⟨B.equationCocycle.smoothSections.zero_mem, B.positiveActionCocycle.smoothSections.zero_mem, fun u hu ξ hξ => by
        show M.l2Inner (0 : 𝒜.LocalFamily (EquationFibre r s V)) _ + M.l2Inner (0 : 𝒜.LocalFamily V) _ = 0
        rw [l2Inner_zero_left hMA, l2Inner_zero_left hMA, add_zero]⟩
      smul_mem' := by
        rintro k ⟨y, h⟩ ⟨hy, hh, H⟩
        refine ⟨B.equationCocycle.smoothSections.smul_mem k hy, B.positiveActionCocycle.smoothSections.smul_mem k hh, fun u hu ξ hξ => ?_⟩
        show M.l2Inner (k • y) _ + M.l2Inner (k • h) _ = 0
        rw [l2Inner_smul_left hMA, l2Inner_smul_left hMA, ← mul_add]
        have e1 := H u hu ξ hξ
        simp only at e1
        rw [e1, mul_zero] }
  refine ⟨C, ?_, fun y h => Iff.rfl⟩
  have hfin : FiniteDimensional ℝ (LinearMap.ker Ts) :=
    (hEH _ σS' _ σS Ts T hg' hg ⟨hell.adjoint_overdetermined_elliptic, hell.overdetermined_elliptic⟩).2.1
  let j : C →ₗ[ℝ] (B.positiveFieldCocycle.orthogonalSum B.negativeFieldCocycle).smoothSections :=
    { toFun := fun q => ⟨ofEquationAndSpinor q.1.1 q.1.2, ofEquationAndSpinor_mem_smoothSections hCA M q.2.1 q.2.2.1⟩
      map_add' := fun q q' => by
        apply Subtype.ext; funext a x
        show ofEquationAndSpinor (q.1.1 + q'.1.1) (q.1.2 + q'.1.2) a x = ofEquationAndSpinor q.1.1 q.1.2 a x + ofEquationAndSpinor q'.1.1 q'.1.2 a x
        simp only [ofEquationAndSpinor, Pi.add_apply, fst_add, snd_add, orthogonalSumMk_add, add_zero]
      map_smul' := fun k q => by
        apply Subtype.ext; funext a x
        show ofEquationAndSpinor (k • q.1.1) (k • q.1.2) a x = k • ofEquationAndSpinor q.1.1 q.1.2 a x
        simp only [ofEquationAndSpinor, Pi.smul_apply, fst_smul, snd_smul, smul_orthogonalSumMk, smul_zero] }
  have hker : ∀ q, j q ∈ LinearMap.ker Ts := fun q => by
    rw [LinearMap.mem_ker]
    refine adjoint_eq_zero_of_inner_range_eq_zero σS σS' hell.overdetermined_elliptic.inner_apply_eq_inner_adjoint (j q) fun u => ?_
    rw [σS'.inner_symm]
    have e := zerothInner_eq_l2Inner_linearized hCA hMA hDG hLS hP M p z τ hp hx hc hS'l T Wo hcomp (j q) (fun a x _ => rfl)
      (fun a x _ => rfl) u 0 0
    have e0 : Wo ((0 : StandardInnerSpace p.numWords), (0 : StandardInnerSpace p.numWords)) = 0 := map_zero Wo
    rw [e0, add_zero] at e
    rw [e]
    exact q.2.2.2 (configurationPart u.1) (configurationPart_mem_smoothSections hCA M u) (spinorComponent u.1, 0, 0) (spinorComponent_mem_smoothSections hCA M u)
  have hinj : Function.Injective (j.codRestrict (LinearMap.ker Ts) hker) := by
    intro q q' hqq
    have h1 : ofEquationAndSpinor q.1.1 q.1.2 = ofEquationAndSpinor q'.1.1 q'.1.2 :=
      congrArg (fun t : LinearMap.ker Ts => (t.1).1) hqq
    apply Subtype.ext; apply Prod.ext
    · funext a x
      have h2 := congrFun (congrFun h1 a) x
      have e1 : (q.1.1 a x).fst = (q'.1.1 a x).fst := congrArg (fun t => t.fst.snd.snd) h2
      have e2 : (q.1.1 a x).snd = (q'.1.1 a x).snd := congrArg (fun t => t.snd.fst) h2
      show orthogonalSumMk (q.1.1 a x).fst (q.1.1 a x).snd = orthogonalSumMk (q'.1.1 a x).fst (q'.1.1 a x).snd
      rw [e1, e2]
    · funext a x
      exact congrArg (fun t => t.fst.fst) (congrFun (congrFun h1 a) x)
  exact FiniteDimensional.of_injective _ hinj
end

end ExtendedLinearizationAssembly
end MonopoleEquations
