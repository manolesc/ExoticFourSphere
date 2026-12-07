import MonopoleEquations.SectionSpacesAndFibreAlgebras.SmoothCompositionAndRealizationProperties
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace RealizationDegreeSign

theorem smoothSections_ext {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {W : Type}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] {κ : TransitionCocycle 𝒜 W} (u v : κ.smoothSections)
    (h : ∀ a, ∀ x ∈ 𝒜.chartTarget a, u.1 a x = v.1 a x) : u = v := by
  apply Subtype.ext
  funext a x
  by_cases hx : x ∈ 𝒜.chartTarget a
  · exact h a x hx
  · rw [u.2.2 a x hx, v.2.2 a x hx]

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜}

theorem isEquivariantPointwisePerturbation_const {N : ℝ → 𝒜.LocalFamily (V → EquationFibre r s V)} (hN : IsEquivariantPointwisePerturbation B N) (t : ℝ) :
    IsEquivariantPointwisePerturbation B (fun _ => N t) := by
  refine ⟨⟨fun a => ?_, fun t' a b x hx v => hN.isSmoothFibreMapFamily.apply_transition_eq t a b x hx v⟩,
    fun t' a x hx g hg v => hN.apply_groupAction_eq t a x hx g hg v⟩
  exact (hN.isSmoothFibreMapFamily.contDiffOn a).comp (contDiff_const.prodMk contDiff_snd).contDiffOn
    (fun z hz => ⟨trivial, hz.2⟩)

theorem isFib_comp_snd {N : ℝ → 𝒜.LocalFamily (V → EquationFibre r s V)} (hN : IsEquivariantPointwisePerturbation B N) :
    B.configCocycle.IsSmoothFibreMapFamily B.equationCocycle (fun t a y (w : ConfigurationFibre r s V) => N t a y w.snd) := by
  refine ⟨fun a => ?_, fun t a b x hx v => ?_⟩
  · have hs : ContDiff ℝ ∞ (fun z : ℝ × RealFourSpace × ConfigurationFibre r s V => (z.1, z.2.1, z.2.2.snd)) :=
      contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd |>.prodMk
        ((WithLp.sndL 2 ℝ (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V).contDiff.comp (contDiff_snd.comp contDiff_snd)))
    exact (hN.isSmoothFibreMapFamily.contDiffOn a).comp hs.contDiffOn (fun z hz => ⟨trivial, hz.2.1, trivial⟩)
  · have := hN.isSmoothFibreMapFamily.apply_transition_eq t a b x hx v.snd
    simp only [LiftedPrincipalBundle.configCocycle, TransitionCocycle.orthogonalSum, orthogonalSumProd, orthogonalSumSnd, orthogonalSumFst] at this ⊢
    simpa using this

theorem differentiableAt_perturbation_apply {N : ℝ → 𝒜.LocalFamily (V → EquationFibre r s V)} (hN : IsEquivariantPointwisePerturbation B N) (t : ℝ) (a : Fin 𝒜.numCharts) (x : RealFourSpace)
    (hx : x ∈ 𝒜.chartTarget a) (p : V) : DifferentiableAt ℝ (N t a x) p := by
  have hs : ContDiff ℝ ∞ (fun w : V => (t, x, w)) :=
    contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)
  have h := (hN.isSmoothFibreMapFamily.contDiffOn a).comp_contDiff hs (fun w => ⟨trivial, hx, trivial⟩)
  exact (h.differentiable (by simp)) p

theorem fderiv_perturbation_comp_snd {N : ℝ → 𝒜.LocalFamily (V → EquationFibre r s V)} (hN : IsEquivariantPointwisePerturbation B N) (t : ℝ) (a : Fin 𝒜.numCharts) (x : RealFourSpace)
    (hx : x ∈ 𝒜.chartTarget a) (p q : ConfigurationFibre r s V) :
    fderiv ℝ (fun w : ConfigurationFibre r s V => N t a x w.snd) p q = fderiv ℝ (N t a x) p.snd q.snd := by
  have he : (fun w : ConfigurationFibre r s V => N t a x w.snd) = N t a x ∘ (WithLp.sndL 2 ℝ (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V) := by
    funext w; rfl
  rw [he, fderiv_comp p (differentiableAt_perturbation_apply hN t a x hx _) (WithLp.sndL 2 ℝ (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V).differentiableAt,
    ContinuousLinearMap.fderiv]
  rfl

theorem toGaugeFixedEquationFibre_fst_fst (y : EquationFibre r s V) : (EquationFibre.toGaugeFixedEquationFibre y).fst.fst = 0 := by
  simp [EquationFibre.toGaugeFixedEquationFibre]

theorem toLp_toGaugeFixedEquationFibre (y : EquationFibre r s V) :
    (WithLp.toLp 2 ((EquationFibre.toGaugeFixedEquationFibre y).fst.snd, (EquationFibre.toGaugeFixedEquationFibre y).snd) : EquationFibre r s V) = y := by
  simp [EquationFibre.toGaugeFixedEquationFibre]
  rfl

end RealizationDegreeSign
end MonopoleEquations
