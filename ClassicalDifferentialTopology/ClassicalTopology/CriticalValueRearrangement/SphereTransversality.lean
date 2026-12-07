import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.IndexOrderedField
set_option backward.isDefEq.respectTransparency false

open scoped Manifold Topology ContDiff Bundle
open Set Function Filter Metric

noncomputable section

universe u

namespace ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement

open ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.RegularValuePreimage

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M]
  [IsManifold (𝓡 (n + 1)) ∞ M]

namespace GradientSlabData

variable {S : GradientSlabData (𝓡 (n + 1)) M} {b : ℝ}

omit [IsManifold (𝓡 (n + 1)) ∞ M] in
lemma normalFormQuadratic_le_of_mem_closedBall {d lam : ℕ} {R : ℝ} {y : Fin d → ℝ} (hy : y ∈ closedBall (0 : Fin d → ℝ) R) :
    normalFormQuadratic lam y ≤ d * R ^ 2 := by
  have hyi : ∀ i, (y i) ^ 2 ≤ R ^ 2 := fun i => by
    have h := (mem_closedBall_zero_iff.1 hy)
    have : |y i| ≤ R := (norm_le_pi_norm y i).trans h
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
  calc normalFormQuadratic lam y = ∑ i, normalFormSign lam i * y i ^ 2 := rfl
    _ ≤ ∑ _i : Fin d, R ^ 2 := Finset.sum_le_sum fun i _ => by
        have := hyi i; unfold normalFormSign; split_ifs <;> nlinarith [sq_nonneg (y i)]
    _ = d * R ^ 2 := by simp

omit [IsManifold (𝓡 (n + 1)) ∞ M] in
lemma neg_le_normalFormQuadratic_of_mem_closedBall {d lam : ℕ} {R : ℝ} {y : Fin d → ℝ}
    (hy : y ∈ closedBall (0 : Fin d → ℝ) R) : -(d * R ^ 2) ≤ normalFormQuadratic lam y := by
  have hyi : ∀ i, (y i) ^ 2 ≤ R ^ 2 := fun i => by
    have h := (mem_closedBall_zero_iff.1 hy)
    have : |y i| ≤ R := (norm_le_pi_norm y i).trans h
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
  calc -(d * R ^ 2) = ∑ _i : Fin d, -R ^ 2 := by simp
    _ ≤ ∑ i, normalFormSign lam i * y i ^ 2 := Finset.sum_le_sum fun i _ => by
        have := hyi i; unfold normalFormSign; split_ifs <;> nlinarith [sq_nonneg (y i)]
    _ = normalFormQuadratic lam y := rfl

lemma AdaptedChart.heightFunction_chart_symm_le {p : M} {lam : ℕ} (Ψ : S.AdaptedChart p lam) {R : ℝ}
    (hball : closedBall (0 : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ) R ⊆ Ψ.chart.target)
    {y : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ}
    (hy : y ∈ closedBall (0 : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ) R) :
    S.heightFunction (Ψ.chart.symm y) ≤ S.heightFunction p + (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) : ℕ) * R ^ 2 := by
  rw [Ψ.eq_add_normalFormQuadratic _ (Ψ.chart.map_target (hball hy)), Ψ.chart.right_inv (hball hy)]
  linarith [normalFormQuadratic_le_of_mem_closedBall (lam := lam) hy]

lemma AdaptedChart.le_heightFunction_chart_symm {q : M} {lam : ℕ} (Ψ : S.AdaptedChart q lam) {R : ℝ}
    (hball : closedBall (0 : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ) R ⊆ Ψ.chart.target)
    {y : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ}
    (hy : y ∈ closedBall (0 : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ) R) :
    S.heightFunction q - (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) : ℕ) * R ^ 2 ≤ S.heightFunction (Ψ.chart.symm y) := by
  rw [Ψ.eq_add_normalFormQuadratic _ (Ψ.chart.map_target (hball hy)), Ψ.chart.right_inv (hball hy)]
  linarith [neg_le_normalFormQuadratic_of_mem_closedBall (lam := lam) hy]

def AdaptedChart.restrOpen {p : M} {lam : ℕ} (Ψ : S.AdaptedChart p lam) (U : Set M) (hU : IsOpen U) (hpU : p ∈ U) :
    S.AdaptedChart p lam :=
  { Ψ.toQuadraticFormChart.restrOpen U hU hpU with
    mfderiv_vectorField_eq := fun x hx => by
      rw [QuadraticFormChart.restrOpen_chart_source] at hx
      rw [QuadraticFormChart.restrOpen_chart_coe]; exact Ψ.mfderiv_vectorField_eq x hx.1
    source_subset_preimage_Icc := fun x hx => by
      rw [QuadraticFormChart.restrOpen_chart_source] at hx; exact Ψ.source_subset_preimage_Icc hx.1 }

@[simp] lemma AdaptedChart.restrOpen_coe {p : M} {lam : ℕ} (Ψ : S.AdaptedChart p lam) (U : Set M) (hU : IsOpen U) (hpU : p ∈ U) :
    ⇑(Ψ.restrOpen U hU hpU).chart = Ψ.chart := rfl

lemma AdaptedChart.restrOpen_source {p : M} {lam : ℕ} (Ψ : S.AdaptedChart p lam) (U : Set M) (hU : IsOpen U) (hpU : p ∈ U) :
    (Ψ.restrOpen U hU hpU).chart.source = Ψ.chart.source ∩ U := QuadraticFormChart.restrOpen_chart_source _ U hU hpU

lemma AdaptedChart.restrOpen_symm {p : M} {lam : ℕ} (Ψ : S.AdaptedChart p lam) (U : Set M) (hU : IsOpen U) (hpU : p ∈ U) :
    ⇑(Ψ.restrOpen U hU hpU).chart.symm = Ψ.chart.symm := rfl

lemma AdaptedChart.restrOpen_target {p : M} {lam : ℕ} (Ψ : S.AdaptedChart p lam) (U : Set M) (hU : IsOpen U) (hpU : p ∈ U) :
    (Ψ.restrOpen U hU hpU).chart.target = Ψ.chart.target ∩ Ψ.chart.symm ⁻¹' U := rfl

def AdaptedChart.withFieldOfEqOnSource {p : M} {lam : ℕ} (Ψ : S.AdaptedChart p lam) (ξ' : (x : M) → TangentSpace (𝓡 (n + 1)) x)
    (hξ' : ContMDiff (𝓡 (n + 1)) (𝓡 (n + 1)).tangent ∞ (fun x => (⟨x, ξ' x⟩ : TangentBundle (𝓡 (n + 1)) M)))
    (hgl : IsGradientAdaptedField (𝓡 (n + 1)) S.heightFunction ξ') (h : ∀ x ∈ Ψ.chart.source, ξ' x = S.vectorField x) :
    (S.withGradientLikeField ξ' hξ' hgl).AdaptedChart p lam :=
  { Ψ.toQuadraticFormChart with
    mfderiv_vectorField_eq := fun x hx => by show mfderiv _ _ Ψ.chart x (ξ' x) = _; rw [h x hx]; exact Ψ.mfderiv_vectorField_eq x hx
    source_subset_preimage_Icc := Ψ.source_subset_preimage_Icc }

@[simp] lemma AdaptedChart.withFieldOfEqOnSource_coe {p : M} {lam : ℕ} (Ψ : S.AdaptedChart p lam) (ξ' : (x : M) → TangentSpace (𝓡 (n + 1)) x)
    (hξ') (hgl) (h) : ⇑(Ψ.withFieldOfEqOnSource ξ' hξ' hgl h).chart = Ψ.chart := rfl

@[simp] lemma AdaptedChart.withFieldOfEqOnSource_symm {p : M} {lam : ℕ} (Ψ : S.AdaptedChart p lam) (ξ' : (x : M) → TangentSpace (𝓡 (n + 1)) x)
    (hξ') (hgl) (h) : ⇑(Ψ.withFieldOfEqOnSource ξ' hξ' hgl h).chart.symm = Ψ.chart.symm := rfl

lemma AdaptedChart.withFieldOfEqOnSource_target {p : M} {lam : ℕ} (Ψ : S.AdaptedChart p lam) (ξ' : (x : M) → TangentSpace (𝓡 (n + 1)) x)
    (hξ') (hgl) (h) : (Ψ.withFieldOfEqOnSource ξ' hξ' hgl h).chart.target = Ψ.chart.target := rfl

end GradientSlabData

namespace GradientSlabData

variable {S : GradientSlabData (𝓡 (n + 1)) M} {b : ℝ} [T2Space M]

lemma levelProjection_eq_of_cutoffField_eqOn_below (S₁ S₂ : GradientSlabData (𝓡 (n + 1)) M) (hF : S₂.heightFunction = S₁.heightFunction) {c s : ℝ} (hsc : s < c)
    (hY : ∀ y, S₁.heightFunction y < c → S₂.cutoffField y = S₁.cutoffField y) (hreg₁ : S₁.RegularInteriorLevel s) (hreg₂ : S₂.RegularInteriorLevel s) {x : M}
    (hxs : S₁.heightFunction x ≤ s) (hxS : x ∈ S₁.orbitsMeetingLevel s) : x ∈ S₂.orbitsMeetingLevel s ∧ S₂.levelProjection s x = S₁.levelProjection s x := by
  set τ := S₁.crossingTime s x with hτ
  have hτ0 : 0 ≤ τ := by
    by_contra h; push Not at h
    have hmono : S₁.heightFunction (S₁.cutoffFlow τ x) ≤ S₁.heightFunction (S₁.cutoffFlow 0 x) := S₁.monotone_heightFunction_flow x h.le
    rw [S₁.cutoffFlow_zero, heightFunction_flow_crossingTime hxS] at hmono
    rcases hxs.eq_or_lt with heq | hlt
    · have := hreg₁.crossingTime_eq_of_heightFunction_flow_eq (x := x) (t := 0) (by rw [S₁.cutoffFlow_zero]; exact heq)
      rw [← hτ] at this; linarith
    · exact absurd hmono (not_le.2 hlt)
  obtain ⟨η, hη, hball⟩ : ∃ η > 0, ∀ t, |t - τ| < η → S₁.heightFunction (S₁.cutoffFlow t x) < c := by
    have hc' : ContinuousAt (fun t => S₁.heightFunction (S₁.cutoffFlow t x)) τ := (S₁.continuous_heightFunction_flow x).continuousAt
    have := hc'.eventually (Iio_mem_nhds (show S₁.heightFunction (S₁.cutoffFlow τ x) < c by rw [heightFunction_flow_crossingTime hxS]; exact hsc))
    obtain ⟨η, hη, h⟩ := Metric.eventually_nhds_iff.1 this
    exact ⟨η, hη, fun t ht => h (by simpa [Real.dist_eq] using ht)⟩
  have key : S₂.cutoffFlow τ x = S₁.cutoffFlow τ x := by
    refine flow_eq_of_cutoffField_eq S₁ S₂ (O := S₁.heightFunction ⁻¹' Iio c) (fun y hy => hY y hy) (t₁ := -1) (t₂ := τ + η)
      ⟨by linarith, by linarith⟩ (fun t ht => ?_) ⟨by linarith, by linarith⟩
    show S₁.heightFunction (S₁.cutoffFlow t x) < c
    by_cases htτ : τ < t
    · exact hball t (by rw [abs_of_pos (by linarith)]; linarith [ht.2])
    · push Not at htτ
      have hmono := S₁.monotone_heightFunction_flow x htτ
      have h2 : S₁.heightFunction (S₁.cutoffFlow τ x) = s := heightFunction_flow_crossingTime hxS
      exact lt_of_le_of_lt (hmono.trans h2.le) hsc
  have hxS₂ : x ∈ S₂.orbitsMeetingLevel s := ⟨τ, by rw [key, hF]; exact heightFunction_flow_crossingTime hxS⟩
  refine ⟨hxS₂, ?_⟩
  have hτ₂ : S₂.crossingTime s x = τ := hreg₂.crossingTime_eq_of_heightFunction_flow_eq (by rw [key, hF]; exact heightFunction_flow_crossingTime hxS)
  show S₂.cutoffFlow (S₂.crossingTime s x) x = S₁.cutoffFlow (S₁.crossingTime s x) x
  rw [hτ₂, key]

namespace SlabIsotopyData

variable (A : S.SlabIsotopyData b)

lemma mem_alteredData_orbitsMeetingLevel_of_le_slabLower_add [SigmaCompactSpace M] {y : M} (hyS : y ∈ S.orbitsMeetingLevel b) (hy : S.heightFunction y ≤ A.slabLower + A.cutoffMargin / 2) :
    y ∈ (A.alteredData).orbitsMeetingLevel b := by
  set s₁ := A.slabLower + A.cutoffMargin / 2 with hs₁
  have hs₁I : s₁ ∈ Ioo A.regularLower A.regularUpper := ⟨by rw [hs₁]; linarith [A.regularLower_lt_slabLower, A.cutoffMargin_pos], by rw [hs₁]; linarith [A.slabLower_add_cutoffMargin_lt_sub_cutoffMargin, A.lt_regularUpper, A.cutoffMargin_pos]⟩
  have hs₁b : s₁ < b := by rw [hs₁]; linarith [A.slabLower_add_cutoffMargin_lt_sub_cutoffMargin, A.cutoffMargin_pos]
  have hyS₁ : y ∈ S.orbitsMeetingLevel s₁ := by
    obtain ⟨t, ht⟩ := hyS
    have ht0 : 0 ≤ t := by
      by_contra h; push Not at h
      have := S.monotone_heightFunction_flow y h.le; simp only [S.cutoffFlow_zero] at this
      rw [ht] at this; linarith
    have hcont : ContinuousOn (fun s => S.heightFunction (S.cutoffFlow s y)) (Icc 0 t) := (S.continuous_heightFunction_flow y).continuousOn
    have hmem : s₁ ∈ Icc ((fun s => S.heightFunction (S.cutoffFlow s y)) 0) ((fun s => S.heightFunction (S.cutoffFlow s y)) t) := by
      simp only [S.cutoffFlow_zero, ht]; exact ⟨hy, hs₁b.le⟩
    obtain ⟨s, -, hs⟩ := intermediate_value_Icc ht0 hcont hmem
    exact ⟨s, hs⟩
  obtain ⟨hyS₁', -⟩ := levelProjection_eq_of_cutoffField_eqOn_below S (A.alteredData) rfl (c := A.slabLower + A.cutoffMargin) (by rw [hs₁]; linarith [A.cutoffMargin_pos])
    (fun z hz => A.cutoffField_alteredData_eq_of_lt hz) (A.regularInteriorLevel_of_mem hs₁I) (A.alteredData_regularInteriorLevel_of_mem_Ioo _ hs₁I) hy hyS₁
  have hw : (A.alteredData).levelProjection s₁ y ∈ (A.alteredData).orbitsMeetingLevel b :=
    (A.alteredData).mem_orbitsMeetingLevel_of_regular A.alteredData_regularInteriorLevel_of_mem_Ioo (by rw [heightFunction_levelProjection hyS₁']; exact hs₁I) A.slabUpper_mem_Ioo
  rwa [GradientSlabData.levelProjection, flow_mem_orbitsMeetingLevel_iff] at hw

lemma mem_alteredData_orbitsMeetingLevel_of_level_le {x : M} (hbx : b ≤ S.heightFunction x) (hxS : x ∈ S.orbitsMeetingLevel b) : x ∈ (A.alteredData).orbitsMeetingLevel b := by
  have h := A.levelProjection_alteredData_eq_of_ge hbx hxS
  by_contra hnot
  rcases (A.alteredData).mem_orbitsMeetingLevel_or_below_or_above (b := b) x with hS | hB | hA
  · exact hnot hS
  · exact absurd (heightFunction_lt_of_mem_orbitsBelowLevel hB) (not_lt.2 hbx)
  · have hmem : b < (A.alteredData).heightFunction ((A.alteredData).cutoffFlow ((A.alteredData).crossingTime b x) x) := hA _
    have : (A.alteredData).heightFunction ((A.alteredData).levelProjection b x) = b := by rw [h]; exact heightFunction_levelProjection hxS
    exact absurd this (ne_of_gt hmem)

theorem criticalPointBelowLevel_alteredData [SigmaCompactSpace M] {p : M} (C : S.CriticalPointBelowLevel p b) (hp : S.heightFunction p < A.slabLower) :
    (A.alteredData).CriticalPointBelowLevel p b where
  isCriticalPoint := C.isCriticalPoint
  value_mem_Ioo := C.value_mem_Ioo
  value_lt_level := C.value_lt_level
  level_lt_upper_sub_margin := C.level_lt_upper_sub_margin
  not_isCriticalPoint_of_eq_level := C.not_isCriticalPoint_of_eq_level
  mem_orbitsMeetingLevel_of_backward_limit z hz hzp := by
    have hlim : Tendsto (fun t => S.heightFunction ((A.alteredData).cutoffFlow t z)) atBot (𝓝 (S.heightFunction p)) :=
      (S.contMDiff_heightFunction.continuous.tendsto p).comp hz
    obtain ⟨t₀, ht₀⟩ := ((hlim.eventually (Iio_mem_nhds (show S.heightFunction p < A.slabLower by exact hp))).and
      (Filter.eventually_le_atBot (0 : ℝ))).exists
    set z' := (A.alteredData).cutoffFlow t₀ z with hz'
    have hFz' : S.heightFunction z' < A.slabLower + A.cutoffMargin := by rw [hz']; linarith [ht₀.1, A.cutoffMargin_pos]
    have hz'S' : Tendsto (fun t => (A.alteredData).cutoffFlow t z') atBot (𝓝 p) := by
      rw [hz']; exact ((A.alteredData).tendsto_flow_flow_backward_iff z t₀).2 hz
    have hz'S : Tendsto (fun t => S.cutoffFlow t z') atBot (𝓝 p) := by
      refine (Filter.tendsto_congr' ?_).1 hz'S'
      filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht using A.flow_alteredData_eq_of_lt hFz' ht
    have hz'p : z' ≠ p := by
      intro h
      apply hzp
      have : z = (A.alteredData).cutoffFlow (-t₀) z' := by rw [hz', (A.alteredData).flow_neg_flow]
      rw [this, h]; exact (A.alteredData).flow_eq_self_of_isCriticalPoint C.isCriticalPoint _
    have hz'Sat : z' ∈ S.orbitsMeetingLevel b := C.mem_orbitsMeetingLevel_of_backward_limit z' hz'S hz'p
    have hz'Sat' : z' ∈ (A.alteredData).orbitsMeetingLevel b := A.mem_alteredData_orbitsMeetingLevel_of_le_slabLower_add hz'Sat (by linarith [ht₀.1, A.cutoffMargin_pos])
    rw [hz', flow_mem_orbitsMeetingLevel_iff] at hz'Sat'
    exact hz'Sat'

theorem criticalPointAboveLevel_alteredData [SigmaCompactSpace M] {q : M} (Aq : S.CriticalPointAboveLevel q b) : (A.alteredData).CriticalPointAboveLevel q b where
  isCriticalPoint := Aq.isCriticalPoint
  value_mem_Ioo := Aq.value_mem_Ioo
  level_lt_value := Aq.level_lt_value
  lower_add_margin_lt_level := Aq.lower_add_margin_lt_level
  not_isCriticalPoint_of_eq_level := Aq.not_isCriticalPoint_of_eq_level
  mem_orbitsMeetingLevel_of_tendsto_atTop z hz hzq := by
    have hlim : Tendsto (fun t => S.heightFunction ((A.alteredData).cutoffFlow t z)) atTop (𝓝 (S.heightFunction q)) :=
      (S.contMDiff_heightFunction.continuous.tendsto q).comp hz
    obtain ⟨t₀, ht₀⟩ := ((hlim.eventually (Ioi_mem_nhds Aq.level_lt_value)).and (Filter.eventually_ge_atTop (0 : ℝ))).exists
    set z' := (A.alteredData).cutoffFlow t₀ z with hz'
    have hFz' : b < S.heightFunction z' := by rw [hz']; exact ht₀.1
    have hz'S' : Tendsto (fun t => (A.alteredData).cutoffFlow t z') atTop (𝓝 q) := by
      rw [hz']; exact ((A.alteredData).tendsto_flow_flow_atTop_iff z t₀).2 hz
    have hz'S : Tendsto (fun t => S.cutoffFlow t z') atTop (𝓝 q) := by
      refine (Filter.tendsto_congr' ?_).1 hz'S'
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using A.flow_alteredData_eq_of_gt (by linarith [A.cutoffMargin_pos]) ht
    have hz'q : z' ≠ q := by
      intro h
      apply hzq
      have : z = (A.alteredData).cutoffFlow (-t₀) z' := by rw [hz', (A.alteredData).flow_neg_flow]
      rw [this, h]; exact (A.alteredData).flow_eq_self_of_isCriticalPoint Aq.isCriticalPoint _
    have hz'Sat : z' ∈ S.orbitsMeetingLevel b := Aq.mem_orbitsMeetingLevel_of_tendsto_atTop z' hz'S hz'q
    have hz'Sat' : z' ∈ (A.alteredData).orbitsMeetingLevel b := A.mem_alteredData_orbitsMeetingLevel_of_level_le hFz'.le hz'Sat
    rw [hz', flow_mem_orbitsMeetingLevel_iff] at hz'Sat'
    exact hz'Sat'

end SlabIsotopyData

end GradientSlabData

namespace GradientSlabData

variable {S : GradientSlabData (𝓡 (n + 1)) M} {b : ℝ} [T2Space M] [SigmaCompactSpace M]

theorem exists_gradientLikeField_spheres_transverse [IsRegularValue n S.heightFunction b] (htrans : ∀ r s : ℕ, r + s ≤ n → TransversePositionByIsotopy.{0, 0, u} r s n)
    {lo hi : ℝ} (hlo : S.lower + 2 * S.margin ≤ lo) (hhi : hi ≤ S.upper - 2 * S.margin) (hb : b ∈ Ioo lo hi)
    (hreg : ∀ c ∈ Ioo lo hi, S.RegularInteriorLevel c)
    {lam0 m l k : ℕ} (hk : lam0 + (m + 1) = Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))
    (hk' : (l + 1) + k = Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) (hml : m + l ≤ n)
    {ι₀ : Type*} [Fintype ι₀] [Nonempty ι₀] (p : ι₀ → M) (Cp : ∀ i, S.CriticalPointBelowLevel (p i) b) (hpinj : Injective p)
    (Ψp : ∀ i, S.AdaptedChart (p i) lam0) (Rp εp : ι₀ → ℝ) (hRp : ∀ i, (Ψp i).UnstableSphereRadii b (Rp i) (εp i))
    (hsmallp : ∀ i, S.heightFunction (p i) + (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) : ℕ) * Rp i ^ 2 < b)
    {ι₁ : Type*} [Fintype ι₁] [Nonempty ι₁] (q : ι₁ → M) (Aq : ∀ j, S.CriticalPointAboveLevel (q j) b) (hqinj : Injective q)
    (Ψq : ∀ j, S.AdaptedChart (q j) (l + 1)) (Rq εq : ι₁ → ℝ) (hRq : ∀ j, (Ψq j).StableSphereRadii b (Rq j) (εq j))
    (hsmallq : ∀ j, b < S.heightFunction (q j) - (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) : ℕ) * Rq j ^ 2) :
    ∃ (ξ' : (x : M) → TangentSpace (𝓡 (n + 1)) x)
      (hξ' : ContMDiff (𝓡 (n + 1)) (𝓡 (n + 1)).tangent ∞ (fun x => (⟨x, ξ' x⟩ : TangentBundle (𝓡 (n + 1)) M)))
      (hgl : IsGradientAdaptedField (𝓡 (n + 1)) S.heightFunction ξ'),
      (∀ z, S.heightFunction z ∉ Ioo lo b → ξ' z = S.vectorField z) ∧
      ∃ (Cp' : ∀ i, (S.withGradientLikeField ξ' hξ' hgl).CriticalPointBelowLevel (p i) b) (Aq' : ∀ j, (S.withGradientLikeField ξ' hξ' hgl).CriticalPointAboveLevel (q j) b)
        (Ψp' : ∀ i, (S.withGradientLikeField ξ' hξ' hgl).AdaptedChart (p i) lam0) (Ψq' : ∀ j, (S.withGradientLikeField ξ' hξ' hgl).AdaptedChart (q j) (l + 1))
        (hRp' : ∀ i, (Ψp' i).UnstableSphereRadii b (Rp i) (εp i)) (hRq' : ∀ j, (Ψq' j).StableSphereRadii b (Rq j) (εq j)),
        (∀ i, ⇑(Ψp' i).chart = ⇑(Ψp i).chart) ∧ (∀ j, ⇑(Ψq' j).chart = ⇑(Ψq j).chart) ∧
        (∀ i, ⇑(Ψp' i).chart.symm = ⇑(Ψp i).chart.symm) ∧ (∀ j, ⇑(Ψq' j).chart.symm = ⇑(Ψq j).chart.symm) ∧
        ∀ i j, IsTransverse (𝓡 m) (𝓡 l) (𝓡 n) ((Cp' i).unstableSphere (Ψp' i) hk (hRp' i))
          ((Aq' j).stableSphere (Ψq' j) hk' (hRq' j)) := by
  let d : ℕ := Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))
  have hbreg : S.RegularInteriorLevel b := hreg b hb
  have := hbreg.compactSpace_levelSet
  set φ : ι₀ → UnitSphere m → ↥(S.heightFunction ⁻¹' {b}) := fun i => (Cp i).unstableSphere (Ψp i) hk (hRp i) with hφ
  set ψ : ι₁ → UnitSphere l → ↥(S.heightFunction ⁻¹' {b}) := fun j => (Aq j).stableSphere (Ψq j) hk' (hRq j) with hψ
  have hφdis : Pairwise fun i j => Disjoint (range (φ i)) (range (φ j)) := fun i j hij => by
    change Disjoint (range ((Cp i).unstableSphere (Ψp i) hk (hRp i))) (range ((Cp j).unstableSphere (Ψp j) hk (hRp j)))
    rw [(Cp i).range_unstableSphere hk (hRp i), (Cp j).range_unstableSphere hk (hRp j)]
    exact (disjoint_unstableSetInLevel (hpinj.ne hij) b).preimage _
  have hψdis : Pairwise fun i j => Disjoint (range (ψ i)) (range (ψ j)) := fun i j hij => by
    change Disjoint (range ((Aq i).stableSphere (Ψq i) hk' (hRq i))) (range ((Aq j).stableSphere (Ψq j) hk' (hRq j)))
    rw [(Aq i).range_stableSphere hk' (hRq i), (Aq j).range_stableSphere hk' (hRq j)]
    exact (disjoint_stableSetInLevel (hqinj.ne hij) b).preimage _
  obtain ⟨Hd, hH⟩ := exists_diffeotopy_transverse_families (htrans m l hml) φ
    (fun i => (Cp i).contMDiff_unstableSphere hk (hRp i)) (fun i => (Cp i).mfderiv_unstableSphere_injective hk (hRp i))
    (fun i => (Cp i).unstableSphere_injective hk (hRp i)) hφdis ψ
    (fun j => (Aq j).contMDiff_stableSphere hk' (hRq j)) (fun j => (Aq j).mfderiv_stableSphere_injective hk' (hRq j))
    (fun j => (Aq j).stableSphere_injective hk' (hRq j)) hψdis
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i => S.heightFunction (p i) + (d : ℝ) * Rp i ^ 2) Finset.univ_nonempty
  set c₀ := S.heightFunction (p i₀) + (d : ℝ) * Rp i₀ ^ 2 with hc₀
  have hc₀b : c₀ < b := hsmallp i₀
  have hballe : ∀ i, S.heightFunction (p i) + (d : ℝ) * Rp i ^ 2 ≤ c₀ := fun i => hi₀ i (Finset.mem_univ i)
  set base := max lo c₀ with hbase
  have hbaseb : base < b := max_lt hb.1 hc₀b
  set εs := (b - base) / 4 with hεs
  have hεs0 : 0 < εs := by rw [hεs]; linarith
  set a := base + εs with ha
  let A : S.SlabIsotopyData b :=
    { slabLower := a, cutoffMargin := εs, regularLower := lo, regularUpper := hi, lower_add_two_mul_margin_le_regularLower := hlo, regularUpper_le_upper_sub_two_mul_margin := hhi,
      regularLower_lt_slabLower := by rw [ha]; linarith [le_max_left lo c₀], lt_regularUpper := hb.2,
      cutoffMargin_pos := hεs0, slabLower_add_cutoffMargin_lt_sub_cutoffMargin := by rw [ha, hεs]; linarith, regularInteriorLevel_of_mem_Ioo := hreg,
      levelIsotopy := hbreg.levelIsotopyOfDiffeotopy Hd }
  have hc₀a : c₀ < a := by rw [ha]; linarith [le_max_right lo c₀]
  have hc₀a2 : c₀ ≤ A.slabLower + A.cutoffMargin / 2 := by show c₀ ≤ a + εs / 2; linarith
  have hRp0 : ∀ i, 0 ≤ Rp i := fun i => ((hRp i).radius_pos.trans (hRp i).radius_lt_chartRadius).le
  have hRq0 : ∀ j, 0 ≤ Rq j := fun j => ((hRq j).radius_pos.trans (hRq j).radius_lt_chartRadius).le
  have hballp : ∀ i {y : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ},
      y ∈ closedBall (0 : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ) (Rp i) →
      S.heightFunction ((Ψp i).chart.symm y) ≤ c₀ := fun i y hy =>
    ((Ψp i).heightFunction_chart_symm_le (hRp i).closedBall_subset_target hy).trans (hballe i)
  have hballq : ∀ j {y : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ},
      y ∈ closedBall (0 : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ) (Rq j) →
      b < S.heightFunction ((Ψq j).chart.symm y) := fun j y hy =>
    (hsmallq j).trans_le ((Ψq j).le_heightFunction_chart_symm (hRq j).closedBall_subset_target hy)
  have hpa : ∀ i, S.heightFunction (p i) < a := fun i => by have := hballe i; nlinarith [hRp0 i, hc₀a]
  have Cp' : ∀ i, A.alteredData.CriticalPointBelowLevel (p i) b := fun i => A.criticalPointBelowLevel_alteredData (Cp i) (hpa i)
  have Aq' : ∀ j, A.alteredData.CriticalPointAboveLevel (q j) b := fun j => A.criticalPointAboveLevel_alteredData (Aq j)
  let Ψp' : ∀ i, A.alteredData.AdaptedChart (p i) lam0 := fun i =>
    ((Ψp i).restrOpen (S.heightFunction ⁻¹' Iio a) (isOpen_Iio.preimage S.contMDiff_heightFunction.continuous) (hpa i)).withFieldOfEqOnSource A.alteredVectorField
      A.contMDiff_alteredVectorField A.isGradientLike_alteredVectorField fun x hx => A.alteredVectorField_eq_of_lt (by
        rw [AdaptedChart.restrOpen_source] at hx; show S.heightFunction x < a + εs; have : S.heightFunction x < a := hx.2; linarith)
  let Ψq' : ∀ j, A.alteredData.AdaptedChart (q j) (l + 1) := fun j =>
    ((Ψq j).restrOpen (S.heightFunction ⁻¹' Ioi b) (isOpen_Ioi.preimage S.contMDiff_heightFunction.continuous) (Aq j).level_lt_value).withFieldOfEqOnSource A.alteredVectorField
      A.contMDiff_alteredVectorField A.isGradientLike_alteredVectorField fun x hx => A.alteredVectorField_eq_of_gt (by
        rw [AdaptedChart.restrOpen_source] at hx; show b - εs < S.heightFunction x; have : b < S.heightFunction x := hx.2; linarith)
  have hRp' : ∀ i, (Ψp' i).UnstableSphereRadii b (Rp i) (εp i) := fun i =>
    ⟨(hRp i).radius_pos, (hRp i).radius_lt_chartRadius, fun y hy => by
      show y ∈ (Ψp' i).chart.target
      rw [AdaptedChart.withFieldOfEqOnSource_target, AdaptedChart.restrOpen_target]
      exact ⟨(hRp i).closedBall_subset_target hy, show S.heightFunction ((Ψp i).chart.symm y) < a from (hballp i hy).trans_lt hc₀a⟩, (hRp i).value_add_sq_lt_level,
      ⟨(hRp i).regularInteriorLevel_value_add_sq.level_mem_Ioo, (hRp i).regularInteriorLevel_value_add_sq.not_isCriticalPoint⟩⟩
  have hRq' : ∀ j, (Ψq' j).StableSphereRadii b (Rq j) (εq j) := fun j =>
    ⟨(hRq j).radius_pos, (hRq j).radius_lt_chartRadius, fun y hy => by
      show y ∈ (Ψq' j).chart.target
      rw [AdaptedChart.withFieldOfEqOnSource_target, AdaptedChart.restrOpen_target]
      exact ⟨(hRq j).closedBall_subset_target hy, show b < S.heightFunction ((Ψq j).chart.symm y) from hballq j hy⟩, (hRq j).level_lt_value_sub_sq,
      ⟨(hRq j).regularInteriorLevel_value_sub_sq.level_mem_Ioo, (hRq j).regularInteriorLevel_value_sub_sq.not_isCriticalPoint⟩⟩
  have e1 : ∀ i, (Cp' i).unstableSphere (Ψp' i) hk (hRp' i) = (Hd.toFun 1 : _ → _) ∘ φ i := fun i => by
    funext u
    apply Subtype.ext
    have hyball : AdaptedChart.scaledUnstableEmbedding (E := EuclideanSpace ℝ (Fin (n + 1))) hk (εp i) u ∈
        closedBall (0 : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ) (Rp i) := by
      rw [mem_closedBall_zero_iff, AdaptedChart.scaledUnstableEmbedding_apply]
      exact (norm_le_of_mem_unstableSphere lam0 (hRp i).radius_pos.le (unstableCoordEmbedding_smul_mem_unstableSphere lam0 (m + 1) hk (hRp i).radius_pos.le u)).trans
        (hRp i).radius_lt_chartRadius.le
    have hyS : (Ψp i).unstableChartMap hk (εp i) u ∈ S.orbitsMeetingLevel b := (Cp i).unstableChartMap_mem_orbitsMeetingLevel hk (hRp i) u
    show A.alteredData.levelProjection b ((Ψp i).unstableChartMap hk (εp i) u) = ((Hd.toFun 1) ((Cp i).unstableSphere (Ψp i) hk (hRp i) u) : M)
    rw [A.levelProjection_alteredData_eq_map_levelProjection hyS ((hballp i hyball).trans hc₀a2), hbreg.levelIsotopyOfDiffeotopy_map Hd 1 (heightFunction_levelProjection hyS)]
    rfl
  have e2 : ∀ j, (Aq' j).stableSphere (Ψq' j) hk' (hRq' j) = ψ j := fun j => by
    funext u
    apply Subtype.ext
    have hyball : AdaptedChart.scaledStableEmbedding (E := EuclideanSpace ℝ (Fin (n + 1))) hk' (εq j) u ∈
        closedBall (0 : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ) (Rq j) := by
      rw [mem_closedBall_zero_iff, AdaptedChart.scaledStableEmbedding_apply]
      exact (norm_le_of_mem_stableSphere (l + 1) (hRq j).radius_pos.le (stableCoordEmbedding_smul_mem_stableSphere (l + 1) k hk' (hRq j).radius_pos.le u)).trans
        (hRq j).radius_lt_chartRadius.le
    have hyS : (Ψq j).stableChartMap hk' (εq j) u ∈ S.orbitsMeetingLevel b := (Aq j).stableChartMap_mem_orbitsMeetingLevel hk' (hRq j) u
    show A.alteredData.levelProjection b ((Ψq j).stableChartMap hk' (εq j) u) = ((Aq j).stableSphere (Ψq j) hk' (hRq j) u : M)
    rw [A.levelProjection_alteredData_eq_of_ge (x := (Ψq j).stableChartMap hk' (εq j) u) (hballq j hyball).le hyS]
    rfl
  refine ⟨A.alteredVectorField, A.contMDiff_alteredVectorField, A.isGradientLike_alteredVectorField, fun z hz => A.alteredVectorField_eq_of_not_mem fun h => hz
    ⟨lt_of_lt_of_le (by show lo < a + εs; linarith [le_max_left lo c₀]) h.1, lt_of_le_of_lt h.2 (by show b - εs < b; linarith)⟩,
    Cp', Aq', Ψp', Ψq', hRp', hRq', fun i => rfl, fun j => rfl, fun i => rfl, fun j => rfl, fun i j => ?_⟩
  have : IsRegularValue n A.alteredData.heightFunction b := ‹IsRegularValue n S.heightFunction b›
  show IsTransverse (𝓡 m) (𝓡 l) (𝓡 n) ((Cp' i).unstableSphere (Ψp' i) hk (hRp' i)) ((Aq' j).stableSphere (Ψq' j) hk' (hRq' j))
  rw [e1, e2]
  exact hH i j

end GradientSlabData

end ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement
