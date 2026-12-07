import MonopoleEquations.SectionSpacesAndFibreAlgebras.PerturbedSolutionsAndRealizations
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Set
noncomputable section
namespace MonopoleEquations
namespace LinearizationBundleIndex

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜}

theorem isOpen_chartTarget (a : Fin 𝒜.numCharts) : IsOpen (𝒜.chartTarget a) := (𝒜.chart a).open_target

def foldCLM (r s : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] : EquationFibre r s V →L[ℝ] GaugeFixedEquationFibre r s V :=
  orthogonalSumProd (orthogonalSumProd 0 (orthogonalSumFst _ _)) (orthogonalSumSnd _ _)

theorem foldCLM_apply (y : EquationFibre r s V) : foldCLM r s V y = EquationFibre.toGaugeFixedEquationFibre y := rfl

theorem contDiffAt_uncurry_perturbation {N : 𝒜.LocalFamily (V → EquationFibre r s V)} (hN : IsEquivariantPointwisePerturbation B (fun _ => N)) {a : Fin 𝒜.numCharts} {x : RealFourSpace}
    (hx : x ∈ 𝒜.chartTarget a) (w : V) : ContDiffAt ℝ ∞ (Function.uncurry (N a)) (x, w) := by
  have hF := hN.isSmoothFibreMapFamily.contDiffOn a
  have h0 : ContDiffAt ℝ ∞ (fun z : ℝ × RealFourSpace × V => N a z.2.1 z.2.2) ((0 : ℝ), x, w) :=
    hF.contDiffAt ((isOpen_univ.prod ((isOpen_chartTarget a).prod isOpen_univ)).mem_nhds ⟨trivial, hx, trivial⟩)
  have hg : ContDiffAt ℝ ∞ (fun p : RealFourSpace × V => ((0 : ℝ), p.1, p.2)) (x, w) :=
    contDiffAt_const.prodMk (contDiffAt_fst.prodMk contDiffAt_snd)
  exact h0.comp (x, w) hg

theorem differentiableAt_perturbation {N : 𝒜.LocalFamily (V → EquationFibre r s V)} (hN : IsEquivariantPointwisePerturbation B (fun _ => N)) {a : Fin 𝒜.numCharts} {x : RealFourSpace}
    (hx : x ∈ 𝒜.chartTarget a) (w : V) : DifferentiableAt ℝ (N a x) w := by
  have h := (contDiffAt_uncurry_perturbation hN hx w).comp w (contDiffAt_const.prodMk contDiffAt_id)
  exact h.differentiableAt (by simp)

theorem contDiffOn_fderiv_perturbation {N : 𝒜.LocalFamily (V → EquationFibre r s V)} (hN : IsEquivariantPointwisePerturbation B (fun _ => N)) {Φ : 𝒜.LocalFamily V}
    (hΦ : B.positiveActionCocycle.IsSmoothSection Φ) (a : Fin 𝒜.numCharts) :
    ContDiffOn ℝ ∞ (fun x => fderiv ℝ (N a x) (Φ a x)) (𝒜.chartTarget a) := by
  intro x hx
  have hΦa : ContDiffAt ℝ ∞ (Φ a) x := (hΦ.1 a).contDiffAt ((isOpen_chartTarget a).mem_nhds hx)
  exact (ContDiffAt.fderiv (contDiffAt_uncurry_perturbation hN hx (Φ a x)) hΦa (by simp)).contDiffWithinAt

theorem fderiv_perturbation_positiveActionCocycle_eq {N : 𝒜.LocalFamily (V → EquationFibre r s V)} (hN : IsEquivariantPointwisePerturbation B (fun _ => N)) {Φ : 𝒜.LocalFamily V}
    (hΦ : B.positiveActionCocycle.IsSmoothSection Φ) {a b : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a b) (w : V) :
    fderiv ℝ (N a x) (Φ a x) (B.positiveActionCocycle a b x w) =
      B.equationCocycle a b x (fderiv ℝ (N b (𝒜.transition a b x)) (Φ b (𝒜.transition a b x)) w) := by
  have hxa : x ∈ 𝒜.chartTarget a := hx.1
  have hyb : 𝒜.transition a b x ∈ 𝒜.chartTarget b := (𝒜.chart b).map_source hx.2
  have hfun : (N a x) ∘ (B.positiveActionCocycle a b x) = (B.equationCocycle a b x) ∘ (N b (𝒜.transition a b x)) :=
    funext fun v => by simpa using hN.isSmoothFibreMapFamily.apply_transition_eq 0 a b x hx v
  have hΦx : Φ a x = B.positiveActionCocycle a b x (Φ b (𝒜.transition a b x)) := hΦ.2 a b x hx
  have h1 : HasFDerivAt ((N a x) ∘ (B.positiveActionCocycle a b x)) ((fderiv ℝ (N a x) (Φ a x)).comp (B.positiveActionCocycle a b x))
      (Φ b (𝒜.transition a b x)) := by
    rw [hΦx]; exact (differentiableAt_perturbation hN hxa _).hasFDerivAt.comp _ (B.positiveActionCocycle a b x).hasFDerivAt
  have h2 : HasFDerivAt ((B.equationCocycle a b x) ∘ (N b (𝒜.transition a b x)))
      ((B.equationCocycle a b x : EquationFibre r s V →L[ℝ] EquationFibre r s V).comp (fderiv ℝ (N b (𝒜.transition a b x)) (Φ b (𝒜.transition a b x))))
      (Φ b (𝒜.transition a b x)) := (B.equationCocycle a b x).hasFDerivAt.comp _ (differentiableAt_perturbation hN hyb _).hasFDerivAt
  rw [hfun] at h1
  have := congrArg (fun L : V →L[ℝ] EquationFibre r s V => L w) (h1.unique h2)
  simpa using this

theorem toGaugeFixedEquationFibre_equationCocycle (a b : Fin 𝒜.numCharts) (x : RealFourSpace) (y : EquationFibre r s V) :
    EquationFibre.toGaugeFixedEquationFibre (B.equationCocycle a b x y) = B.gaugeFixedEquationCocycle a b x (EquationFibre.toGaugeFixedEquationFibre y) := by
  simp [EquationFibre.toGaugeFixedEquationFibre, LiftedPrincipalBundle.gaugeFixedEquationCocycle, LiftedPrincipalBundle.equationCocycle, TransitionCocycle.orthogonalSum, orthogonalSumProd, orthogonalSumFst, orthogonalSumSnd]

theorem configCocycle_snd (a b : Fin 𝒜.numCharts) (x : RealFourSpace) (w : ConfigurationFibre r s V) : (B.configCocycle a b x w).snd = B.positiveActionCocycle a b x w.snd := by
  simp [LiftedPrincipalBundle.configCocycle, TransitionCocycle.orthogonalSum, orthogonalSumProd, orthogonalSumSnd]

def fibreDerivBundleMap (N : 𝒜.LocalFamily (V → EquationFibre r s V)) (Φ : 𝒜.LocalFamily V) : 𝒜.LocalFamily (ConfigurationFibre r s V →L[ℝ] GaugeFixedEquationFibre r s V) :=
  fun a x => foldCLM r s V ∘L fderiv ℝ (N a x) (Φ a x) ∘L orthogonalSumSnd _ _

theorem fibreDerivBundleMap_apply (N : 𝒜.LocalFamily (V → EquationFibre r s V)) (Φ : 𝒜.LocalFamily V) (a : Fin 𝒜.numCharts) (x : RealFourSpace) (w : ConfigurationFibre r s V) :
    fibreDerivBundleMap N Φ a x w = EquationFibre.toGaugeFixedEquationFibre (fderiv ℝ (N a x) (Φ a x) w.snd) := rfl

theorem isSmooth_fibreDerivBundleMap {N : 𝒜.LocalFamily (V → EquationFibre r s V)} (hN : IsEquivariantPointwisePerturbation B (fun _ => N)) {Φ : 𝒜.LocalFamily V}
    (hΦ : B.positiveActionCocycle.IsSmoothSection Φ) : 𝒜.IsSmooth (fibreDerivBundleMap N Φ) := fun a =>
  contDiffOn_const.clm_comp ((contDiffOn_fderiv_perturbation hN hΦ a).clm_comp contDiffOn_const)

theorem exists_linearMap_fibreDerivBundleMap_apply [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X]
    (hMk : LocalOperatorsExist) (hX : B.configCocycle.IsOrthogonalCocycle) (hW : B.gaugeFixedEquationCocycle.IsOrthogonalCocycle) {N : 𝒜.LocalFamily (V → EquationFibre r s V)}
    (hN : IsEquivariantPointwisePerturbation B (fun _ => N)) {Φ : 𝒜.LocalFamily V} (hΦ : B.positiveActionCocycle.IsSmoothSection Φ) :
    ∃ K : B.configCocycle.smoothSections →ₗ[ℝ] B.gaugeFixedEquationCocycle.smoothSections, ∀ v a, ∀ x ∈ 𝒜.chartTarget a,
      (K v).1 a x = EquationFibre.toGaugeFixedEquationFibre (fderiv ℝ (N a x) (Φ a x) (v.1 a x).snd) := by
  obtain ⟨-, -, h3, -⟩ := hMk X 𝒜 _ B.configCocycle hX _ B.gaugeFixedEquationCocycle hW
  let f : 𝒜.LocalFamily (ConfigurationFibre r s V) → 𝒜.LocalFamily (GaugeFixedEquationFibre r s V) := fun u a x => fibreDerivBundleMap N Φ a x (u a x)
  have hsm : ∀ u : B.configCocycle.smoothSections, B.gaugeFixedEquationCocycle.IsSmoothSection (f u.1) := by
    intro u
    refine ⟨fun a => (isSmooth_fibreDerivBundleMap hN hΦ a).clm_apply (u.2.1.1 a), fun a b x hx => ?_⟩
    simp only [f, fibreDerivBundleMap_apply]
    rw [u.2.1.2 a b x hx, configCocycle_snd, fderiv_perturbation_positiveActionCocycle_eq hN hΦ hx, toGaugeFixedEquationFibre_equationCocycle]
  obtain ⟨K, hK⟩ := h3 f hsm (fun u v a x _ => by simp [f]) (fun c u a x _ => by simp [f])
  exact ⟨K, fun v a x hx => by rw [hK v a hx]; rfl⟩

end LinearizationBundleIndex
end MonopoleEquations
