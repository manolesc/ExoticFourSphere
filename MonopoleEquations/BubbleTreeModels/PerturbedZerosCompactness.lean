import MonopoleEquations.BubbleTreeModels.EndZerosFiniteCover
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace EndZerosCompactness

variable {r : ℕ} {Y : Type} [TopologicalSpace Y] {K : FibredBundleSection r Y} {α : Type} {E : α → Type}
  [∀ a, NormedAddCommGroup (E a)] [∀ a, InnerProductSpace ℝ (E a)] {R : ∀ a, OrthogonalRep r (E a)}
  {ι : ∀ a, K.chartIndexType → Y → E a} {ε : ℝ} {Λ : Set (ℝ × StandardInnerSpace r × ∀ a, E a)}

theorem isCompact_perturbedZeros_of_not_mem_spanningZeroParams [Fact ChartIndependentSignAndContinuity] (hD : EndConditions K α E R ι ε Λ)
    {L0 : Type} (lv : L0 → ℝ × StandardInnerSpace r × ∀ a, E a) (a : L0 → α) (n : L0 → ℕ)
    (Ms : ∀ l, Fin (n l) → EquivariantMultisection (R (a l))) (O : ∀ l, Set (E (a l))) (ρ η : L0 → ℝ)
    (hspan : ∀ l, ∀ e ∈ O l, ∀ v : Fin (n l) → StandardInnerSpace r, (∀ i, v i ∈ (Ms l i).values e) →
      Submodule.span ℝ (range v) = ⊤)
    (hO : ∀ l, closedBall ((lv l).2.2 (a l)) (ρ l) ⊆ O l)
    (s : Finset L0) (c : ℝ)
    (hcov : ∀ᶠ y in cocompact Y ⊓ 𝓟 {y | K.time y ∈ Icc (0 : ℝ) 1}, ‖K.localSection (K.chartIndexAt y) y‖ < c →
      ∃ l ∈ s, K.time y ∈ Ioo (η l) (1 - η l) ∧ ι (a l) (K.chartIndexAt y) y ∈ ball ((lv l).2.2 (a l)) (ρ l))
    (gs : ∀ a, K.chartIndexType → Y → E a) (δ : α → Y → ℝ) (hδ : ∀ a, Tendsto (δ a) (cocompact Y) (𝓝 0))
    (hgδ : ∀ a i, ∀ y ∈ (K.chart i).source, ‖gs a i y - ι a i y‖ ≤ δ a y)
    (N : Type) (d : N → ℕ) (A : ∀ n, Set (StandardInnerSpace (d n))) (cs : ∀ n, StandardInnerSpace (d n) → StandardInnerSpace r)
    (cc : ∀ n, StandardInnerSpace (d n) → ∀ a, E a)
    (hdimΛ : ∀ l ∈ Λ, ∃ n, ∃ x ∈ A n, ∃ g ∈ unitary (StandardInnerSpaceEnd r),
      l.2.1 = g (cs n x) ∧ ∀ a, l.2.2 a = (R a).toFun g (cc n x a))
    (w : EuclideanSpace ℝ (Σ l : s, Fin (n l.1)))
    (hwbad : w ∉ {w : EuclideanSpace ℝ (Σ l : s, Fin (n l.1)) | ∃ n', ∃ x ∈ A n',
      ∃ v : (Σ l : s, Fin (n l.1)) → StandardInnerSpace r, (∀ j, v j ∈ (Ms j.1.1 j.2).values (cc n' x (a j.1.1))) ∧
      Submodule.span ℝ (range v) = ⊤ ∧ cs n' x + ∑ j, w j • v j = 0})
    (hw : ∑ j, |w j| < min c ε)
    (η' : ℝ) (hη'le : ∀ l ∈ s, η' ≤ η l) (χ : ℝ → ℝ) (hχc : Continuous χ)
    (hχ01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) (hχη : ∀ x ∈ Icc η' (1 - η'), χ x = 1)
    (ms : K.Multisection) (hms : ∀ i y u, u ∈ ms.values i y ↔ ∃ v : (Σ l : s, Fin (n l.1)) → StandardInnerSpace r,
      (∀ j, v j ∈ (Ms j.1.1 j.2).values (gs (a j.1.1) i y)) ∧ u = ∑ j, (χ (K.time y) * w j) • v j) :
    IsCompact ms.perturbedZeros := by
  classical
  have hZc : IsClosed ms.perturbedZeros := ((Fact.out : ChartIndependentSignAndContinuity) r Y K).2.2.2.2 ms
  by_contra hnc
  have hne : (cocompact Y ⊓ 𝓟 ms.perturbedZeros).NeBot := by
    refine Filter.neBot_iff.2 fun h => hnc ?_
    obtain ⟨C, hC, hsub⟩ := mem_cocompact.1 (inf_principal_eq_bot.1 h)
    exact hC.of_isClosed_subset hZc fun y hy => by_contra fun hyC => hsub hyC hy
  obtain ⟨𝒰, h𝒰⟩ : ∃ 𝒰 : Ultrafilter Y, (𝒰 : Filter Y) ≤ cocompact Y ⊓ 𝓟 ms.perturbedZeros :=
    ⟨Ultrafilter.of _, Ultrafilter.of_le _⟩
  have hcc : (𝒰 : Filter Y) ≤ cocompact Y := h𝒰.trans inf_le_left
  have hZ : ms.perturbedZeros ∈ (𝒰 : Filter Y) := le_principal_iff.1 (h𝒰.trans inf_le_right)
  have hpt : ∀ y ∈ ms.perturbedZeros, K.time y ∈ Icc (0 : ℝ) 1 ∧ ∃ v : (Σ l : s, Fin (n l.1)) → StandardInnerSpace r,
      (∀ j, v j ∈ (Ms j.1.1 j.2).values (gs (a j.1.1) (K.chartIndexAt y) y)) ∧
      K.localSection (K.chartIndexAt y) y + ∑ j, (χ (K.time y) * w j) • v j = 0 := by
    rintro y ⟨ht, u, hu, hsu⟩
    obtain ⟨v, hv, rfl⟩ := (hms _ _ _).1 hu
    exact ⟨ht, v, hv, hsu⟩
  have hnorm : ∀ y ∈ ms.perturbedZeros, ‖K.localSection (K.chartIndexAt y) y‖ < min c ε := by
    intro y hy
    obtain ⟨-, v, hv, hsv⟩ := hpt y hy
    rw [eq_neg_of_add_eq_zero_left hsv, norm_neg]
    refine lt_of_le_of_lt ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)) hw
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hχ01 _).1]
    have h1 := (Ms j.1.1 j.2).norm_le_one_of_mem_values _ _ (hv j)
    have h2 := (hχ01 (K.time y)).2
    have h3 := abs_nonneg (w j)
    calc χ (K.time y) * |w j| * ‖v j‖ ≤ 1 * |w j| * 1 := by gcongr
      _ = |w j| := by ring
  have hev : ∀ᶠ y in (𝒰 : Filter Y), K.time y ∈ Icc (0 : ℝ) 1 ∧ ‖K.localSection (K.chartIndexAt y) y‖ ≤ ε :=
    Filter.mem_of_superset hZ fun y hy => ⟨(hpt y hy).1, ((hnorm y hy).trans_le (min_le_right _ _)).le⟩
  obtain ⟨l, hlΛ, hq⟩ := exists_mem_tendsto_frameData_of_le_cocompact hD 𝒰 hcc hev
  have h𝒰T : (𝒰 : Filter Y) ≤ cocompact Y ⊓ 𝓟 {y | K.time y ∈ Icc (0 : ℝ) 1} :=
    le_inf hcc (le_principal_iff.2 (Filter.mem_of_superset hZ fun y hy => (hpt y hy).1))
  have hW : ∀ᶠ y in (𝒰 : Filter Y), ∃ l0 ∈ (s : Set L0), K.time y ∈ Ioo (η l0) (1 - η l0) ∧
      ι (a l0) (K.chartIndexAt y) y ∈ ball ((lv l0).2.2 (a l0)) (ρ l0) :=
    Filter.Eventually.mono (Filter.Eventually.mp (Filter.mem_of_superset hZ fun y hy =>
      (hnorm y hy).trans_le (min_le_left _ _) : ∀ᶠ y in (𝒰 : Filter Y), ‖K.localSection (K.chartIndexAt y) y‖ < c)
      (h𝒰T hcov)) fun y ⟨l', h1, h2⟩ => ⟨l', Finset.mem_coe.2 h1, h2⟩
  obtain ⟨l0, hl0s, hl0⟩ := (Ultrafilter.eventually_exists_mem_iff s.finite_toSet).1 hW
  have hl0s' : l0 ∈ s := Finset.mem_coe.1 hl0s
  have hl1 : l.1 ∈ Icc (η l0) (1 - η l0) :=
    isClosed_Icc.mem_of_tendsto (tendsto_time_of_tendsto_frameData hq) (hl0.mono fun y h => Ioo_subset_Icc_self h.1)
  have hl2 : l.2.2 (a l0) ∈ O l0 := hO l0 (isClosed_closedBall.mem_of_tendsto (tendsto_component_of_tendsto_frameData hq (a l0))
    (hl0.mono fun y h => ball_subset_closedBall h.2))
  have hχl : χ l.1 = 1 := hχη _ ⟨(hη'le l0 hl0s').trans hl1.1, by linarith [hη'le l0 hl0s', hl1.2]⟩
  have hg : ∀ a', Tendsto (fun y => gs a' (K.chartIndexAt y) y) 𝒰 (𝓝 (l.2.2 a')) := fun a' =>
    (tendsto_component_of_tendsto_frameData hq a').congr_dist (squeeze_zero' (Filter.Eventually.of_forall fun y => dist_nonneg)
      (Filter.Eventually.of_forall fun y => by
        rw [dist_comm, dist_eq_norm]; exact hgδ a' _ y (mem_chart_chartIndex_source K y)) ((hδ a').mono_left hcc))
  choose U b hUo hUm hbsm hbeq using fun j : (Σ l : s, Fin (n l.1)) =>
    (Ms j.1.1 j.2).exists_smooth_local_branches (l.2.2 (a j.1.1))
  have hgU : ∀ᶠ y in (𝒰 : Filter Y), ∀ j, gs (a j.1.1) (K.chartIndexAt y) y ∈ U j :=
    Filter.eventually_all.2 fun j => hg _ ((hUo j).mem_nhds (hUm j))
  have hκ : ∀ᶠ y in (𝒰 : Filter Y), ∃ κ : (∀ j : (Σ l : s, Fin (n l.1)), Fin (Ms j.1.1 j.2).numBranches),
      K.localSection (K.chartIndexAt y) y + ∑ j, (χ (K.time y) * w j) • b j (κ j) (gs (a j.1.1) (K.chartIndexAt y) y) = 0 :=
    (hgU.and hZ).mono fun y ⟨hU, hy⟩ => by
      obtain ⟨-, v, hv, hsv⟩ := hpt y hy
      choose κ hκ using fun j => exists_branch_eq_of_mem (hbeq j) (hU j) (hv j)
      exact ⟨κ, by simpa only [hκ] using hsv⟩
  obtain ⟨κ, hκ⟩ := Ultrafilter.eventually_exists_iff.1 hκ
  have hlim : Tendsto (fun y => K.localSection (K.chartIndexAt y) y +
      ∑ j, (χ (K.time y) * w j) • b j (κ j) (gs (a j.1.1) (K.chartIndexAt y) y)) 𝒰
      (𝓝 (l.2.1 + ∑ j, (χ l.1 * w j) • b j (κ j) (l.2.2 (a j.1.1)))) :=
    (tendsto_localSection_of_tendsto_frameData hq).add (tendsto_finsetSum _ fun j _ =>
      (((hχc.tendsto _).comp (tendsto_time_of_tendsto_frameData hq)).mul_const (w j)).smul
      ((((hbsm j (κ j)).continuousOn.continuousAt ((hUo j).mem_nhds (hUm j))).tendsto).comp (hg _)))
  have hzero : l.2.1 + ∑ j, (χ l.1 * w j) • b j (κ j) (l.2.2 (a j.1.1)) = 0 :=
    tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hκ.mono fun y h => h.symm))
  rw [hχl] at hzero
  simp only [one_mul] at hzero
  set v' : (Σ l : s, Fin (n l.1)) → StandardInnerSpace r := fun j => b j (κ j) (l.2.2 (a j.1.1)) with hv'def
  have hv'mem : ∀ j, v' j ∈ (Ms j.1.1 j.2).values (l.2.2 (a j.1.1)) := fun j =>
    apply_mem_of_eq_map_univ (hbeq j) (hUm j) (κ j)
  have hv'span : Submodule.span ℝ (range v') = ⊤ := by
    have hb := hspan l0 _ hl2 (fun i => v' ⟨⟨l0, hl0s'⟩, i⟩) (fun i => hv'mem ⟨⟨l0, hl0s'⟩, i⟩)
    refine eq_top_iff.2 (hb ▸ Submodule.span_mono (range_subset_iff.2 fun i => mem_range_self _))
  obtain ⟨n', x, hx, g0, hg0, hl21, hl22⟩ := hdimΛ l hlΛ
  have hv'' : ∀ j, ∃ u ∈ (Ms j.1.1 j.2).values (cc n' x (a j.1.1)), g0 u = v' j := fun j => by
    have := hv'mem j
    rw [hl22, (Ms j.1.1 j.2).values_map_eq_map_values g0 hg0] at this
    obtain ⟨u, hu, he⟩ := Multiset.mem_map.1 this
    exact ⟨u, hu, he⟩
  choose u hu hgu using hv''
  apply hwbad
  refine ⟨n', x, hx, u, hu, span_range_eq_top_of_unitary_comp g0 hg0 u ?_, ?_⟩
  · have : (fun j => g0 (u j)) = v' := funext hgu
    rw [this]; exact hv'span
  · apply injective_of_mem_unitary g0 hg0
    rw [map_add, map_sum, ← hl21, map_zero]
    simp only [map_smul, hgu]
    exact hzero

end EndZerosCompactness
end MonopoleEquations
