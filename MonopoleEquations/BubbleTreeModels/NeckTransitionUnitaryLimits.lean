import MonopoleEquations.BubbleTreeModels.RescaledParameterConvergence
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace NeckTransitionConvergence
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

theorem eventually_mem_unitary {ι : Type} {l : Filter ι} {G : ι → RealFourSpace → GaugeAmbientAlgebra r s} {O : Set RealFourSpace} (hG : EventuallyUnitaryLocally l G O)
    {x : ι → RealFourSpace} {x₀ : RealFourSpace} (hx₀ : x₀ ∈ O) (hx : Tendsto x l (𝓝 x₀)) :
    ∀ᶠ n in l, G n (x n) ∈ unitary (GaugeAmbientAlgebra r s) := by
  obtain ⟨ρ, hρ, H⟩ := hG x₀ hx₀
  filter_upwards [H, hx (ball_mem_nhds x₀ hρ)] with n hn hb
  exact hn.mem_unitary _ hb

theorem tendsto_smul_star_mul_mul_mul_of_unitary_conj {ι : Type} {l : Filter ι} {rt : ι → ℝ} {r₀ : ℝ} {a b g pg Gy Gu Gp : ι → GaugeAmbientAlgebra r s}
    {a₀ b₀ g₀ pg₀ : GaugeAmbientAlgebra r s} (hr : Tendsto rt l (𝓝 r₀)) (h1 : Tendsto (fun n => Gy n * g n) l (𝓝 g₀))
    (h2 : Tendsto (fun n => Gp n * pg n) l (𝓝 pg₀))
    (hX1 : Tendsto (fun n => Gy n * a n * star (Gu n)) l (𝓝 a₀))
    (hX2 : Tendsto (fun n => Gu n * b n * star (Gp n)) l (𝓝 b₀))
    (hu : ∀ᶠ n in l, Gy n ∈ unitary (GaugeAmbientAlgebra r s) ∧ Gu n ∈ unitary (GaugeAmbientAlgebra r s) ∧ Gp n ∈ unitary (GaugeAmbientAlgebra r s)) :
    Tendsto (fun n => rt n • (star (g n) * a n * b n * pg n)) l (𝓝 (r₀ • (star g₀ * a₀ * b₀ * pg₀))) := by
  have := hr.smul ((h1.star.mul (hX1.mul hX2)).mul h2)
  refine (this.congr' ?_).trans (by simp only [mul_assoc]; exact le_rfl)
  filter_upwards [hu] with n hn
  rw [star_mul_mul_mul_eq_insert_unitary_factors (a n) (b n) (g n) (pg n) (Gy n) (Gu n) (Gp n) hn.1.1 hn.2.1.1 hn.2.2.1]

theorem tendsto_smul_star_mul_mul_mul_of_tendsto_one {ι : Type} {l : Filter ι} {rt : ι → ℝ} {a b g pg Gy Gp : ι → GaugeAmbientAlgebra r s}
    {L₀ g₀ pg₀ : GaugeAmbientAlgebra r s} (hr : Tendsto rt l (𝓝 1)) (h1 : Tendsto (fun n => Gy n * g n) l (𝓝 g₀))
    (h2 : Tendsto (fun n => Gp n * pg n) l (𝓝 pg₀))
    (hX : Tendsto (fun n => Gy n * a n * b n * star (Gp n)) l (𝓝 L₀))
    (hu : ∀ᶠ n in l, Gy n ∈ unitary (GaugeAmbientAlgebra r s) ∧ Gp n ∈ unitary (GaugeAmbientAlgebra r s)) :
    Tendsto (fun n => rt n • (star (g n) * a n * b n * pg n)) l (𝓝 (star g₀ * L₀ * pg₀)) := by
  have := hr.smul ((h1.star.mul hX).mul h2)
  rw [one_smul] at this
  refine this.congr' ?_
  filter_upwards [hu] with n hn
  rw [star_mul_mul_mul_eq_insert_unitary_ends (a n) (b n) (g n) (pg n) (Gy n) (Gp n) hn.1.1 hn.2.1]

theorem star_transport_mul_mul_transport_mul_eq [Fact SegmentTransportProperties] {U : Set RealFourSpace} {A : GaugePotential r s} (hU : IsOpen U) (hUc : Convex ℝ U)
    (hA : ContDiffOn ℝ ∞ A U) {x y : RealFourSpace} (hx : x ∈ U) (hy : y ∈ U) (py : RealFourSpace) (g pg : GaugeAmbientAlgebra r s) :
    star (segmentParallelTransport A y x * g) * (segmentParallelTransport A py x * pg) = star g * segmentParallelTransport A x y * segmentParallelTransport A py x * pg := by
  have H := ((Fact.out : SegmentTransportProperties) r s U A hU hUc hA).1 x hx y hy
  rw [star_mul, H.2.1, star_star]; simp only [mul_assoc]

theorem tendsto_val_fst_apply_zero {ι : Type} {l : Filter ι} {h : ι → GaugeGroup 1 0} {h₀ : GaugeGroup 1 0} (H : Tendsto h l (𝓝 h₀)) :
    Tendsto (fun n => (h n).1.1 0) l (𝓝 (h₀.1.1 0)) :=
  (((continuous_apply 0).comp (continuous_fst.comp continuous_subtype_val)).tendsto _).comp H

theorem atoms_finite {B : LiftedPrincipalBundle P 𝒜} {N k : ℕ} (T : BubbleTree B N k) (a : Fin 𝒜.numCharts) (o : Option (Fin T.numVertices)) :
    (T.atoms a o).Finite := by
  cases o with
  | none => exact (Set.finite_range fun v => 𝒜.chart a (T.basePoint v)).subset fun u ⟨v, _, hv⟩ => ⟨v, hv.symm⟩
  | some v => exact (Set.finite_range T.attachingPoint).subset (Set.image_subset_range _ _)

theorem childAttachPoints_changeCharts_eq_atoms {B : LiftedPrincipalBundle P 𝒜} {p : ThickeningChoice 𝒜 r s V} {k : ℕ} (T : BubbleTree B p.numWords k) (ch' : Fin T.numVertices → Fin 𝒜.numCharts)
    (a : Fin 𝒜.numCharts) (v : Fin T.numVertices) :
    (T.changeCharts ch').childAttachPoints v = T.atoms a (some v) := by
  ext w; constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨c, hc, ?_⟩
    have : T.parent c ≠ none := by rw [show T.parent c = some v from hc]; simp
    simp [BubbleTree.changeCharts, this]
  · rintro ⟨c, hc, rfl⟩
    refine ⟨c, hc, ?_⟩
    have : T.parent c ≠ none := by rw [show T.parent c = some v from hc]; simp
    simp [BubbleTree.changeCharts, this]

theorem segment_subset_chartTargetOver_compl {B : LiftedPrincipalBundle P 𝒜} {N k : ℕ} (T : BubbleTree B N k) {S : Finset X} (hS : ∀ x, x ∈ S ↔ ∃ v, T.basePoint v = x)
    {a : Fin 𝒜.numCharts} (hc : Convex ℝ (𝒜.chartTarget a)) {x y : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a) (hy : y ∈ 𝒜.chartTarget a)
    (hd : Disjoint (segment ℝ x y) (T.atoms a none)) : segment ℝ x y ⊆ 𝒜.chartTargetOver (↑S)ᶜ a := by
  intro w hw
  have hwU : w ∈ 𝒜.chartTarget a := hc.segment_subset hx hy hw
  refine ⟨hwU, ?_⟩
  intro hS'
  obtain ⟨v, hv⟩ := (hS _).1 hS'
  have : w ∈ T.atoms a none := ⟨v, hv ▸ (𝒜.chart a).map_target hwU, by rw [hv, (𝒜.chart a).right_inv hwU]⟩
  exact Set.disjoint_left.1 hd hw this

end NeckTransitionConvergence
end MonopoleEquations
