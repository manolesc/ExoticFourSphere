import MonopoleEquations.BubbleTreeModels.RescalingMapDifference
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BubbleTreeSeparation
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜} {hB : GaugeEquivalentOffFinite B B} {𝒟 : DeformationPath B} {p : ThickeningChoice 𝒜 r s V} {ε₀ : ℝ} {k : ℕ} {ι : Type}
  {l : Filter ι} {z : ι → StabilizedConfiguration 𝒜 r s V p.numWords} {χ : ι → Fin k → ThickenedTargetSpace 𝒜 V p.numWords} {T : BubbleTree B p.numWords k} {S : Finset X}
  {g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} {m : X → GaugeFactor r s → ℕ} {lam : Fin T.numVertices → ι → ℝ} {ch : Fin 𝒜.numCharts → Fin T.numVertices → Fin 𝒜.numCharts}
  {zv : Fin 𝒜.numCharts → Fin T.numVertices → ι → RealFourSpace} {gv : Fin 𝒜.numCharts → Fin T.numVertices → ι → RealFourSpace → GaugeAmbientAlgebra r s}

theorem exists_root_descendsFrom (hT : T.IsAdmissible 𝒟 ε₀) (v : Fin T.numVertices) : ∃ ρ, T.parent ρ = none ∧ T.DescendsFrom v ρ := by
  induction v using WellFoundedLT.induction with
  | _ v ih =>
    cases hp : T.parent v with
    | none => exact ⟨v, hp, Relation.ReflTransGen.refl⟩
    | some u =>
      obtain ⟨ρ, hρ, huρ⟩ := ih u (hT.parent_lt_and_basePoint_eq v u hp).1
      exact ⟨ρ, hρ, Relation.ReflTransGen.head hp huρ⟩

theorem exists_distinct_children_of_not_descendsFrom (hT : T.IsAdmissible 𝒟 ε₀) {v w : Fin T.numVertices} (hpt : T.basePoint v = T.basePoint w) (h1 : ¬ T.DescendsFrom v w)
    (h2 : ¬ T.DescendsFrom w v) : ∃ j cv cw, cv ≠ cw ∧ T.parent cv = some j ∧ T.parent cw = some j ∧
      T.DescendsFrom v cv ∧ T.DescendsFrom w cw := by
  classical
  obtain ⟨ρv, hρv, hvρ⟩ := exists_root_descendsFrom hT v
  obtain ⟨ρw, hρw, hwρ⟩ := exists_root_descendsFrom hT w
  have hρ : ρv = ρw := by
    by_contra hne
    have := (hT.siblings_separated ρv ρw hne (by rw [hρv, hρw])).1 hρv
    exact this (by rw [← basePoint_eq_of_descendsFrom hT hvρ, ← basePoint_eq_of_descendsFrom hT hwρ, hpt])
  subst hρ
  let Cm := Finset.univ.filter (fun u => T.DescendsFrom v u ∧ T.DescendsFrom w u)
  have hne : Cm.Nonempty := ⟨ρv, by simp [Cm, hvρ, hwρ]⟩
  have hj := Cm.max'_mem hne
  simp only [Cm, Finset.mem_filter, Finset.mem_univ, true_and] at hj
  set j := Cm.max' hne with hjdef
  rcases Relation.ReflTransGen.cases_tail hj.1 with hjv | ⟨cv, hvc, hcv⟩
  · exact absurd (hjv ▸ hj.2) h2
  rcases Relation.ReflTransGen.cases_tail hj.2 with hjw | ⟨cw, hwc, hcw⟩
  · exact absurd (hjw ▸ hj.1) h1
  refine ⟨j, cv, cw, ?_, hcv, hcw, hvc, hwc⟩
  rintro rfl
  have hmem : cv ∈ Cm := Finset.mem_filter.2 ⟨Finset.mem_univ _, hvc, hwc⟩
  have := Cm.le_max' cv hmem
  have := (hT.parent_lt_and_basePoint_eq cv j hcv).1
  rw [← hjdef] at *
  exact absurd this (not_lt.2 ‹_›)

theorem norm_eq_one_of_star_mul_self_eq_one {q : ℍ} (h : star q * q = 1) : ‖q‖ = 1 := by
  have e := Quaternion.star_mul_self q
  rw [h] at e
  have e' : Quaternion.normSq q = 1 := Quaternion.coe_injective (by rw [Quaternion.coe_one]; exact e.symm)
  rw [Quaternion.normSq_eq_norm_mul_self] at e'
  nlinarith [norm_nonneg q]

theorem norm_eq_one_of_mem_unitary {κ : SpinGaugeMonoid r s} (h : κ ∈ unitary (SpinGaugeMonoid r s)) : ‖κ.1‖ = 1 ∧ ‖κ.2.1‖ = 1 := by
  have e : star κ * κ = 1 := h.1
  exact ⟨norm_eq_one_of_star_mul_self_eq_one (congrArg Prod.fst e), norm_eq_one_of_star_mul_self_eq_one (congrArg (fun x => x.2.1) e)⟩

theorem leftRightMulCLM_spinFrame_injective [Fact LeftRightMulIsDoubleCover] (H : TendstoBubbleTreeInAllCharts (P := P) l hB 𝒟 p ε₀ z χ T S g m lam ch zv gv) (a : Fin 𝒜.numCharts)
    (j : Fin T.numVertices) : Function.Injective
      (leftRightMulCLM (star ((T.changeCharts (ch a)).spinFrame j).1) (star ((T.changeCharts (ch a)).spinFrame j).2)) := by
  have hu := H.tree_isAdmissible.norm_spinFrame_eq_one_and_unitary j
  have hs := (H.tree_isAdmissible.basePoint_mem_chart_source j).1
  have hc := ((H.chartChoice_spec a).1 j).1
  have hx : 𝒜.chart (T.chartIndex j) (T.basePoint j) ∈ 𝒜.overlap (T.chartIndex j) (ch a j) :=
    ⟨(𝒜.chart (T.chartIndex j)).map_source hs, by simpa [(𝒜.chart (T.chartIndex j)).left_inv hs] using hc⟩
  have hk := norm_eq_one_of_mem_unitary (T.bundle.1.liftedTransition_mem_unitary _ _ _ hx)
  have n1 : ‖star ((T.changeCharts (ch a)).spinFrame j).1‖ = 1 := by
    simp only [BubbleTree.changeCharts, norm_star, norm_mul, hu.1, hk.1, one_mul]
  have n2 : ‖star ((T.changeCharts (ch a)).spinFrame j).2‖ = 1 := by
    simp only [BubbleTree.changeCharts, norm_star, norm_mul, hu.2.1, hk.2, one_mul]
  have hn := ((Fact.out : LeftRightMulIsDoubleCover).2.2.1 _ _ n1 n2).1
  intro x y hxy
  have : ‖x - y‖ = 0 := by rw [← hn, map_sub, hxy, sub_self, norm_zero]
  exact sub_eq_zero.1 (norm_eq_zero.1 this)

end BubbleTreeSeparation
end MonopoleEquations
