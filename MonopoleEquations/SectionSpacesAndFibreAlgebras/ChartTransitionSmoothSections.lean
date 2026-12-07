import MonopoleEquations.SectionSpacesAndFibreAlgebras.SmoothCompositionAndRealizationProperties
import MonopoleEquations.SectionSpacesAndFibreAlgebras.CompletedLevelInclusions
open scoped Topology ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
open InnerProductScale
namespace ZeroSetRegularity

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W'] [InnerProductSpace ℝ W']

lemma sum_apply_snd (κ : TransitionCocycle 𝒜 W) (κ' : TransitionCocycle 𝒜 W') (a b : Fin 𝒜.numCharts) (x : RealFourSpace) (v : OrthogonalSum W W') :
    ((κ.orthogonalSum κ') a b x v).snd = κ' a b x v.snd := by
  simp [TransitionCocycle.orthogonalSum, orthogonalSumProd, orthogonalSumSnd]

lemma smoothSections_ext (κ : TransitionCocycle 𝒜 W) (u v : κ.smoothSections) (h : ∀ a, ∀ x ∈ 𝒜.chartTarget a, u.1 a x = v.1 a x) : u = v := by
  apply Subtype.ext
  funext a x
  by_cases hx : x ∈ 𝒜.chartTarget a
  · exact h a x hx
  · rw [u.2.2 a x hx, v.2.2 a x hx]

lemma transition_mem_chartTarget {a b : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a b) : 𝒜.transition a b x ∈ 𝒜.chartTarget b :=
  (𝒜.chart b).map_source hx.2

lemma mem_chartTarget_of_mem_overlap {a b : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a b) : x ∈ 𝒜.chartTarget a := hx.1
end

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜} {N : ℝ → 𝒜.LocalFamily (V → EquationFibre r s V)}

lemma contDiff_snd_configurationFibre : ContDiff ℝ ∞ fun z : ℝ × RealFourSpace × ConfigurationFibre r s V => (z.1, z.2.1, z.2.2.snd) := by
  have h : ContDiff ℝ ∞ fun z : ℝ × RealFourSpace × ConfigurationFibre r s V => z.2.2.snd :=
    (orthogonalSumSnd (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V).contDiff.comp (contDiff_snd.comp contDiff_snd)
  exact contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk h)

lemma isFibrewise_perturbation_comp_snd (hN : IsEquivariantPointwisePerturbation B N) : B.configCocycle.IsSmoothFibreMapFamily B.equationCocycle (fun t a y w => N t a y w.snd) where
  contDiffOn a := (hN.isSmoothFibreMapFamily.contDiffOn a).comp contDiff_snd_configurationFibre.contDiffOn
    (fun z hz => ⟨trivial, hz.2.1, trivial⟩)
  apply_transition_eq t a b x hx v := by
    show N t a x ((((B.cotangentTensorCocycle B.adjointCocycle).orthogonalSum B.positiveActionCocycle) a b x v).snd) = B.equationCocycle a b x (N t b (𝒜.transition a b x) v.snd)
    rw [sum_apply_snd]
    exact hN.isSmoothFibreMapFamily.apply_transition_eq t a b x hx v.snd

open Classical in
lemma exists_smoothSection_perturbation_comp (hN : IsEquivariantPointwisePerturbation B N) (t : ℝ) (u : B.configCocycle.smoothSections) :
    ∃ u' : B.equationCocycle.smoothSections, ∀ a, ∀ x ∈ 𝒜.chartTarget a, u'.1 a x = N t a x (u.1 a x).snd := by
  let f : 𝒜.LocalFamily (EquationFibre r s V) := fun a x => if x ∈ 𝒜.chartTarget a then N t a x (u.1 a x).snd else 0
  have hf : ∀ a, ∀ x ∈ 𝒜.chartTarget a, f a x = N t a x (u.1 a x).snd := fun a x hx => if_pos hx
  have hsm : ∀ a, ContDiffOn ℝ ∞ (fun x => N t a x (u.1 a x).snd) (𝒜.chartTarget a) := by
    intro a
    have h1 : ContDiffOn ℝ ∞ (fun x : RealFourSpace => ((t, x, u.1 a x) : ℝ × RealFourSpace × ConfigurationFibre r s V)) (𝒜.chartTarget a) :=
      contDiffOn_const.prodMk (contDiffOn_id.prodMk (u.2.1.1 a))
    exact ((isFibrewise_perturbation_comp_snd hN).contDiffOn a).comp h1 (fun x hx => ⟨trivial, hx, trivial⟩)
  refine ⟨⟨f, ⟨fun a => (hsm a).congr (hf a), fun a b x hx => ?_⟩, fun a x hx => if_neg hx⟩, hf⟩
  rw [hf a x (mem_chartTarget_of_mem_overlap hx), hf b _ (transition_mem_chartTarget hx), u.2.1.2 a b x hx]
  exact (isFibrewise_perturbation_comp_snd hN).apply_transition_eq t a b x hx _

end ZeroSetRegularity
end MonopoleEquations
