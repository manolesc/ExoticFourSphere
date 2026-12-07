import MonopoleEquations.BubbleTreeModels.SpanningZeroParamsNull
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace EndZerosCompactness

variable {r : ℕ} {Y : Type} [TopologicalSpace Y] {K : FibredBundleSection r Y} {α : Type} {E : α → Type}
  [∀ a, NormedAddCommGroup (E a)] [∀ a, InnerProductSpace ℝ (E a)] {R : ∀ a, OrthogonalRep r (E a)}
  {ι : ∀ a, K.chartIndexType → Y → E a} {ε : ℝ} {Λ : Set (ℝ × StandardInnerSpace r × ∀ a, E a)}

theorem mem_chart_chartIndex_source (K : FibredBundleSection r Y) (y : Y) : y ∈ (K.chart (K.chartIndexAt y)).source := (K.exists_mem_chart_source y).choose_spec

def frameData (K : FibredBundleSection r Y) (ι : ∀ a, K.chartIndexType → Y → E a) (y : Y) : ℝ × StandardInnerSpace r × ∀ a, E a :=
  (K.time y, K.localSection (K.chartIndexAt y) y, fun a => ι a (K.chartIndexAt y) y)

theorem exists_mem_tendsto_frameData_of_le_cocompact (hD : EndConditions K α E R ι ε Λ) (𝒰 : Ultrafilter Y) (hc : ↑𝒰 ≤ cocompact Y)
    (he : ∀ᶠ y in (𝒰 : Filter Y), K.time y ∈ Icc (0 : ℝ) 1 ∧ ‖K.localSection (K.chartIndexAt y) y‖ ≤ ε) :
    ∃ l ∈ Λ, Tendsto (frameData K ι) 𝒰 (𝓝 l) := by
  let F : Y → K.chartIndexType × Y := fun y => (K.chartIndexAt y, y)
  obtain ⟨l, hl, ht⟩ := hD.exists_tendsto_limit (𝒰.map F) (by
      rw [Ultrafilter.coe_map]; exact tendsto_map'_iff.2 hc)
    (by rw [Ultrafilter.coe_map, Filter.eventually_map]
        exact he.mono fun y hy => ⟨mem_chart_chartIndex_source K y, hy⟩)
  rw [Ultrafilter.coe_map] at ht
  exact ⟨l, hl, tendsto_map'_iff.1 ht⟩

theorem tendsto_time_of_tendsto_frameData {f : Filter Y} {l : ℝ × StandardInnerSpace r × ∀ a, E a} (h : Tendsto (frameData K ι) f (𝓝 l)) :
    Tendsto K.time f (𝓝 l.1) := (continuous_fst.tendsto l).comp h

theorem tendsto_localSection_of_tendsto_frameData {f : Filter Y} {l : ℝ × StandardInnerSpace r × ∀ a, E a} (h : Tendsto (frameData K ι) f (𝓝 l)) :
    Tendsto (fun y => K.localSection (K.chartIndexAt y) y) f (𝓝 l.2.1) :=
  ((continuous_fst.comp continuous_snd).tendsto l).comp h

theorem tendsto_component_of_tendsto_frameData {f : Filter Y} {l : ℝ × StandardInnerSpace r × ∀ a, E a} (h : Tendsto (frameData K ι) f (𝓝 l)) (a : α) :
    Tendsto (fun y => ι a (K.chartIndexAt y) y) f (𝓝 (l.2.2 a)) :=
  (((continuous_apply a).comp (continuous_snd.comp continuous_snd)).tendsto l).comp h

theorem exists_spanning_multisections_of_section_eq_zero [Fact ExistsSpanningMultisections] [∀ a, FiniteDimensional ℝ (E a)] (hD : EndConditions K α E R ι ε Λ)
    (l : ℝ × StandardInnerSpace r × ∀ a, E a) (hl : l ∈ Λ) (hs : l.2.1 = 0) (ht : l.1 ∈ Icc (0 : ℝ) 1) :
    ∃ (a : α) (n : ℕ) (Ms : Fin n → EquivariantMultisection (R a)) (O : Set (E a)) (ρ η : ℝ), 0 < ρ ∧
      closedBall (l.2.2 a) ρ ⊆ O ∧
      (∀ e ∈ O, ∀ v : Fin n → StandardInnerSpace r, (∀ i, v i ∈ (Ms i).values e) → Submodule.span ℝ (range v) = ⊤) ∧
      0 < η ∧ η < 1 / 2 ∧ l.1 ∈ Ioo η (1 - η) := by
  obtain ⟨h0, h1, a, hfree⟩ := hD.limit_hasDiscreteStabilizer l hl hs
  obtain ⟨n, Ms, O, hO, hmem, -, hspan⟩ := (Fact.out : ExistsSpanningMultisections) r (E a) (R a) (l.2.2 a) hfree
  obtain ⟨ρ', hρ', hball⟩ := Metric.isOpen_iff.1 hO _ hmem
  have hpos : 0 < l.1 := lt_of_le_of_ne ht.1 (Ne.symm h0)
  have hlt : l.1 < 1 := lt_of_le_of_ne ht.2 h1
  refine ⟨a, n, Ms, O, ρ' / 2, min l.1 (1 - l.1) / 2, by positivity,
    (closedBall_subset_ball (by linarith)).trans hball, hspan, ?_, ?_, ?_, ?_⟩
  · have : 0 < min l.1 (1 - l.1) := lt_min hpos (by linarith)
    linarith
  · have := min_le_left l.1 (1 - l.1); have := min_le_right l.1 (1 - l.1); linarith
  · have := min_le_left l.1 (1 - l.1); linarith
  · have := min_le_right l.1 (1 - l.1); linarith

theorem exists_pos_lt_half_le_of_finset {β : Type} (s : Finset β) (f : β → ℝ) (hf : ∀ b, 0 < f b ∧ f b < 1 / 2) :
    ∃ η, 0 < η ∧ η < 1 / 2 ∧ ∀ b ∈ s, η ≤ f b := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1 / 4, by norm_num, by norm_num, by simp⟩
  | insert b s _ ih =>
    obtain ⟨η, h0, h1, h2⟩ := ih
    refine ⟨min η (f b), lt_min h0 (hf b).1, lt_of_le_of_lt (min_le_left _ _) h1, ?_⟩
    intro b' hb'
    rcases Finset.mem_insert.1 hb' with rfl | hb'
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (h2 b' hb')

theorem span_range_eq_top_of_unitary_comp {J : Type} (g : StandardInnerSpaceEnd r) (hg : g ∈ unitary (StandardInnerSpaceEnd r)) (u : J → StandardInnerSpace r)
    (h : Submodule.span ℝ (range fun j => g (u j)) = ⊤) : Submodule.span ℝ (range u) = ⊤ := by
  have hinj : Function.Injective g := fun y z hyz => by
    have h1 : star g * g = 1 := hg.1
    have h2 : (star g * g) y = (star g * g) z := congrArg (fun v => (star g : StandardInnerSpaceEnd r) v) hyz
    rw [h1] at h2
    simpa using h2
  have hmap : (Submodule.span ℝ (range u)).map (g : StandardInnerSpace r →ₗ[ℝ] StandardInnerSpace r) = ⊤ := by
    rw [Submodule.map_span, ← h, ← range_comp]; rfl
  rw [eq_top_iff]
  intro x _
  have : g x ∈ (Submodule.span ℝ (range u)).map (g : StandardInnerSpace r →ₗ[ℝ] StandardInnerSpace r) := by rw [hmap]; trivial
  obtain ⟨y, hy, hyx⟩ := this
  rwa [hinj hyx] at hy

end EndZerosCompactness
end MonopoleEquations
