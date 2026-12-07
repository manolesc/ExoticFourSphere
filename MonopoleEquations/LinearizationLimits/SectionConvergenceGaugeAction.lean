import MonopoleEquations.LinearizationLimits.GaugeActionConvergence
import MonopoleEquations.BubblingCompactness.SmoothLocalConvergenceAlgebra
import MonopoleEquations.BubblingCompactness.SmoothLocalConvergenceProperties
import MonopoleEquations.BubblingCompactness.UniformContDiffBoundOperations
import MonopoleEquations.BubblingCompactness.UniformContDiffBoundComp
import MonopoleEquations.BubblingCompactness.UltrafilterSmoothLimit
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace SectionConvergenceModGauge
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {ρ : SpinGaugeMonoid r s → W →L[ℝ] W} {ι : Type} {l : Ultrafilter ι}

theorem mk_one_one_mem_unitary {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) :
    ((1, 1, g) : SpinGaugeMonoid r s) ∈ unitary (SpinGaugeMonoid r s) := by
  rw [Unitary.mem_iff] at hg ⊢
  exact ⟨Prod.ext (by simp) (Prod.ext (by simp) (by simpa using hg.1)),
    Prod.ext (by simp) (Prod.ext (by simp) (by simpa using hg.2))⟩

theorem norm_gaugeAction (hρ : IsQuotientOrthogonalRep P ρ) {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) (w : W) :
    ‖gaugeAction ρ g w‖ = ‖w‖ := hρ.norm_map _ (mk_one_one_mem_unitary hg) w

theorem inner_gaugeAction_of_mem_unitary (hρ : IsQuotientOrthogonalRep P ρ) {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) (v w : W) :
    ⟪gaugeAction ρ g v, gaugeAction ρ g w⟫ = ⟪v, w⟫ := by
  let L : W →ₗᵢ[ℝ] W := ⟨(ρ (1, 1, g)).toLinearMap, fun w => hρ.norm_map _ (mk_one_one_mem_unitary hg) w⟩
  exact L.inner_map_map v w

theorem gaugeAction_add (g : GaugeAmbientAlgebra r s) (v w : W) : gaugeAction ρ g (v + w) = gaugeAction ρ g v + gaugeAction ρ g w := by
  unfold gaugeAction; exact map_add _ _ _

theorem gaugeAction_sub (g : GaugeAmbientAlgebra r s) (v w : W) : gaugeAction ρ g (v - w) = gaugeAction ρ g v - gaugeAction ρ g w := by
  unfold gaugeAction; exact map_sub _ _ _

theorem gaugeAction_smul (g : GaugeAmbientAlgebra r s) (c : ℝ) (w : W) : gaugeAction ρ g (c • w) = c • gaugeAction ρ g w := by
  unfold gaugeAction; exact map_smul _ _ _

theorem norm_apply_eq_norm_transition_of_isSection {B : LiftedPrincipalBundle P 𝒜} (hρ : IsQuotientOrthogonalRep P ρ) {u : 𝒜.LocalFamily W} (hu : (B.associatedCocycle ρ).IsSection u)
    {a b : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a b) : ‖u a x‖ = ‖u b (𝒜.transition a b x)‖ := by
  rw [hu a b x hx]; exact hρ.norm_map _ (B.liftedTransition_mem_unitary a b x hx) _

theorem norm_le_of_forall_notMem_finite {U F : Set RealFourSpace} (hU : IsOpen U) (hF : F.Finite) {f : RealFourSpace → W} (hf : ContinuousOn f U)
    {C : ℝ} (h : ∀ x ∈ U, x ∉ F → ‖f x‖ ≤ C) : ∀ x ∈ U, ‖f x‖ ≤ C := by
  intro x hx
  by_contra hlt
  rw [not_le] at hlt
  have h1 : ∀ᶠ y in 𝓝 x, C < ‖f y‖ :=
    (hf.continuousAt (hU.mem_nhds hx)).norm.eventually (lt_mem_nhds hlt)
  have h2 : ∀ᶠ y in 𝓝 x, y ∈ U := hU.mem_nhds hx
  have h3 : ∀ᶠ y in 𝓝 x, y ∉ F \ {x} :=
    ((hF.subset sdiff_subset).isClosed.isOpen_compl).mem_nhds (by simp)
  have h4 : ∀ᶠ y in 𝓝[≠] x, y ≠ x := self_mem_nhdsWithin
  obtain ⟨y, hy1, hy2, hy3, hy4⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and
    ((h2.filter_mono nhdsWithin_le_nhds).and ((h3.filter_mono nhdsWithin_le_nhds).and h4))).exists
  have hyF : y ∉ F := fun h => hy3 ⟨h, hy4⟩
  exact absurd (h y hy2 hyF) (not_le.2 hy1)

theorem mem_chartTargetOver_compl_of_notMem_image {S : Finset X} {a : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a)
    (hxF : x ∉ 𝒜.chart a '' (↑S : Set X)) : x ∈ 𝒜.chartTargetOver (↑S)ᶜ a :=
  ⟨hx, fun hS => hxF ⟨_, hS, (𝒜.chart a).right_inv hx⟩⟩

theorem eventually_forall_mem_unitary_of_isCompact {h : ι → RealFourSpace → GaugeAmbientAlgebra r s} {U K : Set RealFourSpace} (hU : EventuallyUnitaryLocally (l : Filter ι) h U)
    (hK : K ⊆ U) (hKc : IsCompact K) :
    ∀ᶠ n in (l : Filter ι), ∀ x ∈ K, h n x ∈ unitary (GaugeAmbientAlgebra r s) := by
  refine hKc.induction_on (p := fun T => ∀ᶠ n in (l : Filter ι), ∀ x ∈ T, h n x ∈ unitary (GaugeAmbientAlgebra r s))
    ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun n x hx => by simp at hx
  · intro T T' hst ht; exact ht.mono fun n hn x hx => hn x (hst hx)
  · intro T T' hs ht; exact (hs.and ht).mono fun n hn x hx => hx.elim (hn.1 x) (hn.2 x)
  · intro x hx
    obtain ⟨δ, hδ, hev⟩ := hU x (hK hx)
    exact ⟨ball x δ, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hδ),
      hev.mono fun n hn y hy => hn.mem_unitary y hy⟩

end SectionConvergenceModGauge
end MonopoleEquations
