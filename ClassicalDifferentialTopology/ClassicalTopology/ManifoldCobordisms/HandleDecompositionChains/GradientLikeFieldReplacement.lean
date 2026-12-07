import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.SphereTransversality

open scoped Manifold Topology ContDiff
open Set Function Filter

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement

namespace GradientSlabData

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M]
  [IsManifold (𝓡 (n + 1)) ∞ M] [T2Space M]

lemma mem_sat_and_proj_eq_of_cutoffField_eqOn_Ioo (S₁ S₂ : GradientSlabData (𝓡 (n + 1)) M) (hF : S₂.heightFunction = S₁.heightFunction) {lo hi s : ℝ} (hs : s ∈ Ioo lo hi)
    (hY : ∀ y, S₁.heightFunction y ∈ Ioo lo hi → S₂.cutoffField y = S₁.cutoffField y) (hreg₂ : S₂.RegularInteriorLevel s) {x : M}
    (hx : S₁.heightFunction x ∈ Ioo lo hi) (hxS : x ∈ S₁.orbitsMeetingLevel s) : x ∈ S₂.orbitsMeetingLevel s ∧ S₂.levelProjection s x = S₁.levelProjection s x := by
  set τ := S₁.crossingTime s x with hτ
  have hFτ : S₁.heightFunction (S₁.cutoffFlow τ x) = s := heightFunction_flow_crossingTime hxS
  have hseg : ∀ t, min 0 τ ≤ t → t ≤ max 0 τ → S₁.heightFunction (S₁.cutoffFlow t x) ∈ Ioo lo hi := by
    intro t h1 h2
    have hτs : S₁.heightFunction (S₁.cutoffFlow τ x) < hi := by rw [hFτ]; exact hs.2
    have hτs' : lo < S₁.heightFunction (S₁.cutoffFlow τ x) := by rw [hFτ]; exact hs.1
    have h0 : S₁.heightFunction (S₁.cutoffFlow 0 x) = S₁.heightFunction x := by rw [S₁.cutoffFlow_zero]
    rcases le_total 0 τ with hτ0 | hτ0
    · rw [min_eq_left hτ0] at h1; rw [max_eq_right hτ0] at h2
      have m1 : S₁.heightFunction (S₁.cutoffFlow 0 x) ≤ S₁.heightFunction (S₁.cutoffFlow t x) := S₁.monotone_heightFunction_flow x h1
      have m2 : S₁.heightFunction (S₁.cutoffFlow t x) ≤ S₁.heightFunction (S₁.cutoffFlow τ x) := S₁.monotone_heightFunction_flow x h2
      exact ⟨by linarith [hx.1], by linarith⟩
    · rw [min_eq_right hτ0] at h1; rw [max_eq_left hτ0] at h2
      have m1 : S₁.heightFunction (S₁.cutoffFlow τ x) ≤ S₁.heightFunction (S₁.cutoffFlow t x) := S₁.monotone_heightFunction_flow x h1
      have m2 : S₁.heightFunction (S₁.cutoffFlow t x) ≤ S₁.heightFunction (S₁.cutoffFlow 0 x) := S₁.monotone_heightFunction_flow x h2
      exact ⟨by linarith, by linarith [hx.2]⟩
  obtain ⟨η, hη, hball⟩ : ∃ η > 0, (∀ t, |t - τ| < η → S₁.heightFunction (S₁.cutoffFlow t x) ∈ Ioo lo hi) ∧ ∀ t, |t| < η → S₁.heightFunction (S₁.cutoffFlow t x) ∈ Ioo lo hi := by
    have hc1 : ContinuousAt (fun t => S₁.heightFunction (S₁.cutoffFlow t x)) τ := (S₁.continuous_heightFunction_flow x).continuousAt
    have hc0 : ContinuousAt (fun t => S₁.heightFunction (S₁.cutoffFlow t x)) 0 := (S₁.continuous_heightFunction_flow x).continuousAt
    have e1 := hc1.eventually (isOpen_Ioo.mem_nhds (show S₁.heightFunction (S₁.cutoffFlow τ x) ∈ Ioo lo hi by rw [hFτ]; exact hs))
    have e0 := hc0.eventually (isOpen_Ioo.mem_nhds (show S₁.heightFunction (S₁.cutoffFlow 0 x) ∈ Ioo lo hi by rw [S₁.cutoffFlow_zero]; exact hx))
    obtain ⟨η₁, hη₁, h₁⟩ := Metric.eventually_nhds_iff.1 e1
    obtain ⟨η₀, hη₀, h₀⟩ := Metric.eventually_nhds_iff.1 e0
    refine ⟨min η₁ η₀, lt_min hη₁ hη₀, fun t ht => h₁ (by simpa [Real.dist_eq] using ht.trans_le (min_le_left _ _)),
      fun t ht => h₀ (by simpa [Real.dist_eq, sub_zero] using ht.trans_le (min_le_right _ _))⟩
  have key : S₂.cutoffFlow τ x = S₁.cutoffFlow τ x := by
    refine flow_eq_of_cutoffField_eq S₁ S₂ (O := S₁.heightFunction ⁻¹' Ioo lo hi) (fun y hy => hY y hy) (t₁ := min 0 τ - η) (t₂ := max 0 τ + η)
      ⟨by have := min_le_left (0:ℝ) τ; linarith, by have := le_max_left (0:ℝ) τ; linarith⟩ (fun t ht => ?_)
      ⟨by have := min_le_right (0:ℝ) τ; linarith, by have := le_max_right (0:ℝ) τ; linarith⟩
    show S₁.heightFunction (S₁.cutoffFlow t x) ∈ Ioo lo hi
    by_cases h1 : min 0 τ ≤ t
    · by_cases h2 : t ≤ max 0 τ
      · exact hseg t h1 h2
      · push Not at h2
        rcases le_total 0 τ with hτ0 | hτ0
        · rw [max_eq_right hτ0] at h2 ht; exact hball.1 t (by rw [abs_of_pos (by linarith)]; linarith [ht.2])
        · rw [max_eq_left hτ0] at h2 ht; exact hball.2 t (by rw [abs_of_pos h2]; linarith [ht.2])
    · push Not at h1
      rcases le_total 0 τ with hτ0 | hτ0
      · rw [min_eq_left hτ0] at h1 ht; exact hball.2 t (by rw [abs_of_neg h1]; linarith [ht.1])
      · rw [min_eq_right hτ0] at h1 ht; exact hball.1 t (by rw [abs_of_neg (by linarith)]; linarith [ht.1])
  have hxS₂ : x ∈ S₂.orbitsMeetingLevel s := ⟨τ, by rw [key, hF]; exact hFτ⟩
  refine ⟨hxS₂, ?_⟩
  have hτ₂ : S₂.crossingTime s x = τ := hreg₂.crossingTime_eq_of_heightFunction_flow_eq (by rw [key, hF]; exact hFτ)
  show S₂.cutoffFlow (S₂.crossingTime s x) x = S₁.cutoffFlow (S₁.crossingTime s x) x
  rw [hτ₂, key]

section

variable (S : GradientSlabData (𝓡 (n + 1)) M) (ξ' : (x : M) → TangentSpace (𝓡 (n + 1)) x)
  (hξ' : ContMDiff (𝓡 (n + 1)) (𝓡 (n + 1)).tangent ∞ (fun x => (⟨x, ξ' x⟩ : TangentBundle (𝓡 (n + 1)) M)))
  (hgl : IsGradientAdaptedField (𝓡 (n + 1)) S.heightFunction ξ') {lo hi : ℝ} (hagree : ∀ y, S.heightFunction y ∈ Ioo lo hi → ξ' y = S.vectorField y)

omit [T2Space M] in
lemma withGradientLikeField_cutoffField_eq {y : M} (h : ξ' y = S.vectorField y) : (S.withGradientLikeField ξ' hξ' hgl).cutoffField y = S.cutoffField y := by
  show S.cutoff (S.heightFunction y) • ξ' y = S.cutoff (S.heightFunction y) • S.vectorField y; rw [h]

omit [T2Space M] in
include hagree in
lemma withGradientLikeField_cutoffField_eq_of_mem_Ioo {y : M} (hy : S.heightFunction y ∈ Ioo lo hi) : (S.withGradientLikeField ξ' hξ' hgl).cutoffField y = S.cutoffField y :=
  S.withGradientLikeField_cutoffField_eq ξ' hξ' hgl (hagree y hy)

omit [T2Space M] in
lemma withGradientLikeField_regularInteriorLevel_iff {s : ℝ} : (S.withGradientLikeField ξ' hξ' hgl).RegularInteriorLevel s ↔ S.RegularInteriorLevel s :=
  ⟨fun h => ⟨h.level_mem_Ioo, h.not_isCriticalPoint⟩, fun h => ⟨h.level_mem_Ioo, h.not_isCriticalPoint⟩⟩

include hagree in
lemma tendsto_backwardFlow_of_withGradientLikeField [SigmaCompactSpace M] {p z : M} (hp : lo < S.heightFunction p) (hz : S.heightFunction z < hi)
    (h : Tendsto (fun t => (S.withGradientLikeField ξ' hξ' hgl).cutoffFlow t z) atBot (𝓝 p)) : Tendsto (fun t => S.cutoffFlow t z) atBot (𝓝 p) := by
  set S' := S.withGradientLikeField ξ' hξ' hgl
  have hlim : Tendsto (fun t => S.heightFunction (S'.cutoffFlow t z)) atBot (𝓝 (S.heightFunction p)) := (S.contMDiff_heightFunction.continuous.tendsto p).comp h
  have hge : ∀ t, S.heightFunction p ≤ S.heightFunction (S'.cutoffFlow t z) := fun t => (S'.monotone_heightFunction_flow z).le_of_tendsto hlim t
  obtain ⟨η, hη, hball⟩ : ∃ η > 0, ∀ t, |t| < η → S.heightFunction (S'.cutoffFlow t z) < hi := by
    have hc : ContinuousAt (fun t => S.heightFunction (S'.cutoffFlow t z)) 0 := (S'.continuous_heightFunction_flow z).continuousAt
    have := hc.eventually (Iio_mem_nhds (show S.heightFunction (S'.cutoffFlow 0 z) < hi by rw [S'.cutoffFlow_zero]; exact hz))
    obtain ⟨η, hη, h'⟩ := Metric.eventually_nhds_iff.1 this
    exact ⟨η, hη, fun t ht => h' (by simpa [Real.dist_eq] using ht)⟩
  have key : ∀ t ≤ 0, S.cutoffFlow t z = S'.cutoffFlow t z := fun t ht => by
    refine flow_eq_of_cutoffField_eq S' S (O := S.heightFunction ⁻¹' Ioo lo hi) (fun y hy => (S.withGradientLikeField_cutoffField_eq_of_mem_Ioo ξ' hξ' hgl hagree hy).symm)
      (t₁ := t - 1) (t₂ := η) ⟨by linarith, hη⟩ (fun s hs => ⟨hp.trans_le (hge s), ?_⟩) ⟨by linarith, by linarith⟩
    by_cases hs0 : s ≤ 0
    · exact ((S'.monotone_heightFunction_flow z) hs0).trans_lt (by simpa [S'.cutoffFlow_zero] using hz)
    · exact hball s (by rw [abs_of_pos (by linarith)]; exact hs.2)
  refine (Filter.tendsto_congr' ?_).1 h
  filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht using (key t ht).symm

include hagree in
lemma tendsto_flow_atTop_of_withGradientLikeField [SigmaCompactSpace M] {q z : M} (hq : S.heightFunction q < hi) (hz : lo < S.heightFunction z)
    (h : Tendsto (fun t => (S.withGradientLikeField ξ' hξ' hgl).cutoffFlow t z) atTop (𝓝 q)) : Tendsto (fun t => S.cutoffFlow t z) atTop (𝓝 q) := by
  set S' := S.withGradientLikeField ξ' hξ' hgl
  have hlim : Tendsto (fun t => S.heightFunction (S'.cutoffFlow t z)) atTop (𝓝 (S.heightFunction q)) := (S.contMDiff_heightFunction.continuous.tendsto q).comp h
  have hle : ∀ t, S.heightFunction (S'.cutoffFlow t z) ≤ S.heightFunction q := fun t => (S'.monotone_heightFunction_flow z).ge_of_tendsto hlim t
  obtain ⟨η, hη, hball⟩ : ∃ η > 0, ∀ t, |t| < η → lo < S.heightFunction (S'.cutoffFlow t z) := by
    have hc : ContinuousAt (fun t => S.heightFunction (S'.cutoffFlow t z)) 0 := (S'.continuous_heightFunction_flow z).continuousAt
    have := hc.eventually (Ioi_mem_nhds (show lo < S.heightFunction (S'.cutoffFlow 0 z) by rw [S'.cutoffFlow_zero]; exact hz))
    obtain ⟨η, hη, h'⟩ := Metric.eventually_nhds_iff.1 this
    exact ⟨η, hη, fun t ht => h' (by simpa [Real.dist_eq] using ht)⟩
  have key : ∀ t, 0 ≤ t → S.cutoffFlow t z = S'.cutoffFlow t z := fun t ht => by
    refine flow_eq_of_cutoffField_eq S' S (O := S.heightFunction ⁻¹' Ioo lo hi) (fun y hy => (S.withGradientLikeField_cutoffField_eq_of_mem_Ioo ξ' hξ' hgl hagree hy).symm)
      (t₁ := -η) (t₂ := t + 1) ⟨by linarith, by linarith⟩ (fun s hs => ⟨?_, (hle s).trans_lt hq⟩) ⟨by linarith, by linarith⟩
    by_cases hs0 : 0 ≤ s
    · exact hz.trans_le (by simpa [S'.cutoffFlow_zero] using (S'.monotone_heightFunction_flow z) hs0)
    · exact hball s (by rw [abs_of_neg (by linarith)]; linarith [hs.1])
  refine (Filter.tendsto_congr' ?_).1 h
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using (key t ht).symm

include hagree in
theorem CriticalPointBelowLevel.withGradientLikeField [SigmaCompactSpace M] {p : M} {b : ℝ} (C : S.CriticalPointBelowLevel p b) (hp : lo < S.heightFunction p)
    (hb : b < hi) : (S.withGradientLikeField ξ' hξ' hgl).CriticalPointBelowLevel p b where
  isCriticalPoint := C.isCriticalPoint
  value_mem_Ioo := C.value_mem_Ioo
  value_lt_level := C.value_lt_level
  level_lt_upper_sub_margin := C.level_lt_upper_sub_margin
  not_isCriticalPoint_of_eq_level := C.not_isCriticalPoint_of_eq_level
  mem_orbitsMeetingLevel_of_backward_limit z hz hzp := by
    set S' := S.withGradientLikeField ξ' hξ' hgl
    have hlim : Tendsto (fun t => S.heightFunction (S'.cutoffFlow t z)) atBot (𝓝 (S.heightFunction p)) := (S.contMDiff_heightFunction.continuous.tendsto p).comp hz
    obtain ⟨t₀, ht₀⟩ := ((hlim.eventually (Iio_mem_nhds C.value_lt_level)).and (Filter.eventually_le_atBot (0 : ℝ))).exists
    set z' := S'.cutoffFlow t₀ z with hz'
    have hFz' : S.heightFunction z' < b := ht₀.1
    have hz'S' : Tendsto (fun t => S'.cutoffFlow t z') atBot (𝓝 p) := by rw [hz']; exact (S'.tendsto_flow_flow_backward_iff z t₀).2 hz
    have hz'S : Tendsto (fun t => S.cutoffFlow t z') atBot (𝓝 p) :=
      S.tendsto_backwardFlow_of_withGradientLikeField ξ' hξ' hgl hagree hp (hFz'.trans hb) hz'S'
    have hz'p : z' ≠ p := by
      intro h'
      apply hzp
      have : z = S'.cutoffFlow (-t₀) z' := by rw [hz', S'.flow_neg_flow]
      rw [this, h']; exact S'.flow_eq_self_of_isCriticalPoint C.isCriticalPoint _
    have hz'Sat : z' ∈ S.orbitsMeetingLevel b := C.mem_orbitsMeetingLevel_of_backward_limit z' hz'S hz'p
    have hbreg : S.RegularInteriorLevel b := ⟨C.level_mem_Ioo, C.not_isCriticalPoint_of_eq_level⟩
    have hFz'lo : lo < S.heightFunction z' := hp.trans_le ((S'.monotone_heightFunction_flow z').le_of_tendsto
      ((S.contMDiff_heightFunction.continuous.tendsto p).comp hz'S') 0 |>.trans_eq (by rw [S'.cutoffFlow_zero]))
    have h2 := (mem_sat_and_proj_eq_of_cutoffField_eqOn_Ioo S S' rfl ⟨hp.trans C.value_lt_level, hb⟩
      (fun y hy => S.withGradientLikeField_cutoffField_eq_of_mem_Ioo ξ' hξ' hgl hagree hy) ((S.withGradientLikeField_regularInteriorLevel_iff ξ' hξ' hgl).2 hbreg)
      ⟨hFz'lo, hFz'.trans hb⟩ hz'Sat).1
    rw [hz', flow_mem_orbitsMeetingLevel_iff] at h2
    exact h2

include hagree in
theorem CriticalPointAboveLevel.withGradientLikeField [SigmaCompactSpace M] {q : M} {b : ℝ} (A : S.CriticalPointAboveLevel q b) (hb : lo < b)
    (hq : S.heightFunction q < hi) : (S.withGradientLikeField ξ' hξ' hgl).CriticalPointAboveLevel q b where
  isCriticalPoint := A.isCriticalPoint
  value_mem_Ioo := A.value_mem_Ioo
  level_lt_value := A.level_lt_value
  lower_add_margin_lt_level := A.lower_add_margin_lt_level
  not_isCriticalPoint_of_eq_level := A.not_isCriticalPoint_of_eq_level
  mem_orbitsMeetingLevel_of_tendsto_atTop z hz hzq := by
    set S' := S.withGradientLikeField ξ' hξ' hgl
    have hlim : Tendsto (fun t => S.heightFunction (S'.cutoffFlow t z)) atTop (𝓝 (S.heightFunction q)) := (S.contMDiff_heightFunction.continuous.tendsto q).comp hz
    obtain ⟨t₀, ht₀⟩ := ((hlim.eventually (Ioi_mem_nhds A.level_lt_value)).and (Filter.eventually_ge_atTop (0 : ℝ))).exists
    set z' := S'.cutoffFlow t₀ z with hz'
    have hFz' : b < S.heightFunction z' := ht₀.1
    have hz'S' : Tendsto (fun t => S'.cutoffFlow t z') atTop (𝓝 q) := by rw [hz']; exact (S'.tendsto_flow_flow_atTop_iff z t₀).2 hz
    have hz'S : Tendsto (fun t => S.cutoffFlow t z') atTop (𝓝 q) :=
      S.tendsto_flow_atTop_of_withGradientLikeField ξ' hξ' hgl hagree hq (hb.trans hFz') hz'S'
    have hz'q : z' ≠ q := by
      intro h'
      apply hzq
      have : z = S'.cutoffFlow (-t₀) z' := by rw [hz', S'.flow_neg_flow]
      rw [this, h']; exact S'.flow_eq_self_of_isCriticalPoint A.isCriticalPoint _
    have hz'Sat : z' ∈ S.orbitsMeetingLevel b := A.mem_orbitsMeetingLevel_of_tendsto_atTop z' hz'S hz'q
    have hbreg : S.RegularInteriorLevel b := ⟨A.level_mem_Ioo, A.not_isCriticalPoint_of_eq_level⟩
    have hFz'hi : S.heightFunction z' < hi := lt_of_le_of_lt ((S'.monotone_heightFunction_flow z').ge_of_tendsto
      ((S.contMDiff_heightFunction.continuous.tendsto q).comp hz'S') 0 |> fun h => by rw [S'.cutoffFlow_zero] at h; exact h) hq
    have h2 := (mem_sat_and_proj_eq_of_cutoffField_eqOn_Ioo S S' rfl ⟨hb, A.level_lt_value.trans hq⟩
      (fun y hy => S.withGradientLikeField_cutoffField_eq_of_mem_Ioo ξ' hξ' hgl hagree hy) ((S.withGradientLikeField_regularInteriorLevel_iff ξ' hξ' hgl).2 hbreg)
      ⟨hb.trans hFz', hFz'hi⟩ hz'Sat).1
    rw [hz', flow_mem_orbitsMeetingLevel_iff] at h2
    exact h2

end

section

variable [SigmaCompactSpace M] (S : GradientSlabData (𝓡 (n + 1)) M) (ξ' : (x : M) → TangentSpace (𝓡 (n + 1)) x)
  (hξ' : ContMDiff (𝓡 (n + 1)) (𝓡 (n + 1)).tangent ∞ (fun x => (⟨x, ξ' x⟩ : TangentBundle (𝓡 (n + 1)) M)))
  (hgl : IsGradientAdaptedField (𝓡 (n + 1)) S.heightFunction ξ') {lo hi : ℝ} (hagree : ∀ y, S.heightFunction y ∈ Ioo lo hi → ξ' y = S.vectorField y)

omit [SigmaCompactSpace M] in
include hagree in
theorem CriticalPointBelowLevel.unstableSphere_withGradientLikeField {p : M} {b : ℝ} {lam m : ℕ} (C : S.CriticalPointBelowLevel p b) {Ψ : S.AdaptedChart p lam} {R ε : ℝ}
    (hk : lam + (m + 1) = Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) (h : Ψ.UnstableSphereRadii b R ε)
    (hp : lo < S.heightFunction p) (hb : b < hi) (C₂ : (S.withGradientLikeField ξ' hξ' hgl).CriticalPointBelowLevel p b) (Ψ₂ : (S.withGradientLikeField ξ' hξ' hgl).AdaptedChart p lam)
    (hΨ : ⇑Ψ₂.chart.symm = ⇑Ψ.chart.symm) (h₂ : Ψ₂.UnstableSphereRadii b R ε) :
    C₂.unstableSphere Ψ₂ hk h₂ = C.unstableSphere Ψ hk h := by
  funext u
  apply Subtype.ext
  show (S.withGradientLikeField ξ' hξ' hgl).levelProjection b (Ψ₂.unstableChartMap hk ε u) = S.levelProjection b (Ψ.unstableChartMap hk ε u)
  rw [show Ψ₂.unstableChartMap hk ε u = Ψ.unstableChartMap hk ε u from by simp only [AdaptedChart.unstableChartMap, hΨ]]
  have hx : Ψ.unstableChartMap hk ε u ∈ S.orbitsMeetingLevel b := C.unstableChartMap_mem_orbitsMeetingLevel hk h u
  have hFx : S.heightFunction (Ψ.unstableChartMap hk ε u) = S.heightFunction p + ε ^ 2 := (CriticalPointBelowLevel.unstableChartMap_mem_levelSetFlowAbove hk h u).1
  have hbreg : S.RegularInteriorLevel b := ⟨C.level_mem_Ioo, C.not_isCriticalPoint_of_eq_level⟩
  exact (mem_sat_and_proj_eq_of_cutoffField_eqOn_Ioo S (S.withGradientLikeField ξ' hξ' hgl) rfl ⟨hp.trans C.value_lt_level, hb⟩
    (fun y hy => S.withGradientLikeField_cutoffField_eq_of_mem_Ioo ξ' hξ' hgl hagree hy) ((S.withGradientLikeField_regularInteriorLevel_iff ξ' hξ' hgl).2 hbreg)
    (by rw [hFx]; exact ⟨by nlinarith [h.radius_pos], h.value_add_sq_lt_level.trans hb⟩) hx).2

omit [SigmaCompactSpace M] in
include hagree in
theorem CriticalPointAboveLevel.stableSphere_withGradientLikeField {q : M} {b : ℝ} {l k : ℕ} (A : S.CriticalPointAboveLevel q b) {Ψ' : S.AdaptedChart q (l + 1)} {R ε : ℝ}
    (hk : (l + 1) + k = Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) (h : Ψ'.StableSphereRadii b R ε)
    (hb : lo < b) (hq : S.heightFunction q < hi) (A₂ : (S.withGradientLikeField ξ' hξ' hgl).CriticalPointAboveLevel q b) (Ψ₂ : (S.withGradientLikeField ξ' hξ' hgl).AdaptedChart q (l + 1))
    (hΨ : ⇑Ψ₂.chart.symm = ⇑Ψ'.chart.symm) (h₂ : Ψ₂.StableSphereRadii b R ε) :
    A₂.stableSphere Ψ₂ hk h₂ = A.stableSphere Ψ' hk h := by
  funext u
  apply Subtype.ext
  show (S.withGradientLikeField ξ' hξ' hgl).levelProjection b (Ψ₂.stableChartMap hk ε u) = S.levelProjection b (Ψ'.stableChartMap hk ε u)
  rw [show Ψ₂.stableChartMap hk ε u = Ψ'.stableChartMap hk ε u from by simp only [AdaptedChart.stableChartMap, hΨ]]
  have hx : Ψ'.stableChartMap hk ε u ∈ S.orbitsMeetingLevel b := A.stableChartMap_mem_orbitsMeetingLevel hk h u
  have hFx : S.heightFunction (Ψ'.stableChartMap hk ε u) = S.heightFunction q - ε ^ 2 := (CriticalPointAboveLevel.stableChartMap_mem_levelSetFlowBelow hk h u).1
  have hbreg : S.RegularInteriorLevel b := ⟨A.level_mem_Ioo, A.not_isCriticalPoint_of_eq_level⟩
  exact (mem_sat_and_proj_eq_of_cutoffField_eqOn_Ioo S (S.withGradientLikeField ξ' hξ' hgl) rfl ⟨hb, A.level_lt_value.trans hq⟩
    (fun y hy => S.withGradientLikeField_cutoffField_eq_of_mem_Ioo ξ' hξ' hgl hagree hy) ((S.withGradientLikeField_regularInteriorLevel_iff ξ' hξ' hgl).2 hbreg)
    (by rw [hFx]; exact ⟨hb.trans h.level_lt_value_sub_sq, by nlinarith [h.radius_pos]⟩) hx).2

end

end GradientSlabData

end ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement

end
