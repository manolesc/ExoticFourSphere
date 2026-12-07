import MonopoleEquations.BubbleTreeModels.EndZerosFrameDataLimits
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace EndZerosCompactness

variable {r : ℕ} {Y : Type} [TopologicalSpace Y] {K : FibredBundleSection r Y} {α : Type} {E : α → Type}
  [∀ a, NormedAddCommGroup (E a)] [∀ a, InnerProductSpace ℝ (E a)] {R : ∀ a, OrthogonalRep r (E a)}
  {ι : ∀ a, K.chartIndexType → Y → E a} {ε : ℝ} {Λ : Set (ℝ × StandardInnerSpace r × ∀ a, E a)}

theorem exists_finset_cover_of_norm_section_lt (hD : EndConditions K α E R ι ε Λ) {L0 : Type} (lv : L0 → ℝ × StandardInnerSpace r × ∀ a, E a)
    (hsurj : ∀ l ∈ Λ, l.2.1 = 0 → l.1 ∈ Icc (0 : ℝ) 1 → ∃ l0, lv l0 = l) (a : L0 → α) (ρ η : L0 → ℝ)
    (hρ : ∀ l, 0 < ρ l) (hη : ∀ l, (lv l).1 ∈ Ioo (η l) (1 - η l)) :
    ∃ s : Finset L0, ∃ c > 0, ∀ᶠ y in cocompact Y ⊓ 𝓟 {y | K.time y ∈ Icc (0 : ℝ) 1},
      ‖K.localSection (K.chartIndexAt y) y‖ < c → ∃ l ∈ s, K.time y ∈ Ioo (η l) (1 - η l) ∧
        ι (a l) (K.chartIndexAt y) y ∈ ball ((lv l).2.2 (a l)) (ρ l) := by
  set T : Set Y := {y | K.time y ∈ Icc (0 : ℝ) 1}
  let W : L0 → Set Y := fun l => {y | K.time y ∈ Ioo (η l) (1 - η l) ∧
        ι (a l) (K.chartIndexAt y) y ∈ ball ((lv l).2.2 (a l)) (ρ l)}
  obtain ⟨s, hs⟩ := exists_finset_biUnion_mem_of_ultrafilter ((cocompact Y ⊓ 𝓟 T) ⊓
      comap (fun y => ‖K.localSection (K.chartIndexAt y) y‖) (𝓝 0)) W (fun 𝒰 h𝒰 => by
    obtain ⟨h1, h2⟩ := le_inf_iff.1 h𝒰
    obtain ⟨hcc, hT⟩ := le_inf_iff.1 h1
    have hT' : T ∈ (𝒰 : Filter Y) := le_principal_iff.1 hT
    have htend : Tendsto (fun y => ‖K.localSection (K.chartIndexAt y) y‖) 𝒰 (𝓝 0) := tendsto_iff_comap.2 h2
    have hle : ∀ᶠ y in (𝒰 : Filter Y), ‖K.localSection (K.chartIndexAt y) y‖ ≤ ε := htend (Iic_mem_nhds hD.threshold_pos)
    obtain ⟨l, hl, hq⟩ := exists_mem_tendsto_frameData_of_le_cocompact hD 𝒰 hcc ((Filter.Eventually.and hT' hle).mono fun y h => h)
    have h0 : l.2.1 = 0 := norm_eq_zero.1 (tendsto_nhds_unique (tendsto_localSection_of_tendsto_frameData hq).norm htend)
    have hI : l.1 ∈ Icc (0 : ℝ) 1 := isClosed_Icc.mem_of_tendsto (tendsto_time_of_tendsto_frameData hq) hT'
    obtain ⟨l0, rfl⟩ := hsurj l hl h0 hI
    refine ⟨l0, ?_⟩
    have hV : IsOpen ((Prod.fst ⁻¹' Ioo (η l0) (1 - η l0)) ∩
        ((fun p : ℝ × StandardInnerSpace r × (∀ a, E a) => p.2.2 (a l0)) ⁻¹' ball ((lv l0).2.2 (a l0)) (ρ l0))) :=
      (isOpen_Ioo.preimage continuous_fst).inter (isOpen_ball.preimage
        ((continuous_apply (a l0)).comp (continuous_snd.comp continuous_snd)))
    exact hq (hV.mem_nhds ⟨hη l0, mem_ball_self (hρ l0)⟩))
  obtain ⟨t1, ht1, t2, ht2, hsub⟩ := Filter.mem_inf_iff_superset.1 hs
  obtain ⟨t3, ht3, ht32⟩ := Filter.mem_comap.1 ht2
  obtain ⟨c, hc, hball⟩ := Metric.mem_nhds_iff.1 ht3
  refine ⟨s, c, hc, Filter.mem_of_superset ht1 fun y hy hlt => ?_⟩
  have hy2 : y ∈ t2 := ht32 (hball (by rw [mem_ball, Real.dist_eq, sub_zero, abs_norm]; exact hlt))
  obtain ⟨l, hl, hyl⟩ := mem_iUnion₂.1 (hsub ⟨hy, hy2⟩)
  exact ⟨l, hl, hyl⟩

theorem isSmoothFamily_comp_time (K : FibredBundleSection r Y) (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) : K.IsSmoothFamily fun _ => fun y => f (K.time y) := by
  intro i
  refine (hf.comp contDiff_fst).contDiffOn.congr fun x hx => ?_
  simp only [Function.comp]
  rw [← K.chart_fst_eq_time i _ ((K.chart i).map_target hx), (K.chart i).right_inv hx]

theorem injective_of_mem_unitary (g : StandardInnerSpaceEnd r) (hg : g ∈ unitary (StandardInnerSpaceEnd r)) : Function.Injective g := fun y z hyz => by
  have h1 : star g * g = 1 := hg.1
  have h2 : (star g * g) y = (star g * g) z := congrArg (fun v => (star g : StandardInnerSpaceEnd r) v) hyz
  rw [h1] at h2
  simpa using h2

end EndZerosCompactness
end MonopoleEquations
