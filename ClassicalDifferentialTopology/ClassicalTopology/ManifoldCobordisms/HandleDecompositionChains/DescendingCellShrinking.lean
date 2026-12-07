import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.CriticalPointSpheres
import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.Rearrangement
import ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory.DescendingCell
import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.DiskSphereHomology
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff Topology

namespace ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement

open ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory

namespace GradientSlabData

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {S : GradientSlabData I M} {b : ℝ} {p q : M}

lemma eq_flow_of_isMIntegralCurve {γ : ℝ → M} (hγ : IsMIntegralCurve γ S.vectorField)
    (hwin : ∀ t, S.heightFunction (γ t) ∈ Icc (S.lower + 2 * S.margin) (S.upper - 2 * S.margin)) (t : ℝ) : γ t = S.cutoffFlow t (γ 0) := by
  have hY : IsMIntegralCurve γ S.cutoffField := fun s => by
    have h := hγ s
    rwa [show S.vectorField (γ s) = S.cutoffField (γ s) by rw [S.cutoffField_apply, S.cutoff_eq_one (hwin s), one_smul]] at h
  exact VectorFieldFlow.eq_flow_of_isMIntegralCurve (hc := S.exists_isMIntegralCurve_cutoffField) S.contMDiff_cutoffField_one hY t

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
lemma heightFunction_mem_Icc_of_tendsto {γ : ℝ → M} (hγ : IsMIntegralCurve γ S.vectorField) (hp : Tendsto γ atBot (𝓝 p)) (hq : Tendsto γ atTop (𝓝 q))
    (t : ℝ) : S.heightFunction (γ t) ∈ Icc (S.heightFunction p) (S.heightFunction q) := by
  have hmono : Monotone (S.heightFunction ∘ γ) := by
    refine monotone_of_deriv_nonneg (fun t => ?_) fun t => ?_
    · exact (hγ.hasDerivAt_comp t (S.contMDiff_heightFunction.mdifferentiableAt (by simp))).differentiableAt
    · rw [(hγ.hasDerivAt_comp t (S.contMDiff_heightFunction.mdifferentiableAt (by simp))).deriv]; exact S.isGradientLike.directionalDeriv_nonneg _
  have h1 : Tendsto (S.heightFunction ∘ γ) atBot (𝓝 (S.heightFunction p)) := (S.contMDiff_heightFunction.continuous.tendsto p).comp hp
  have h2 : Tendsto (S.heightFunction ∘ γ) atTop (𝓝 (S.heightFunction q)) := (S.contMDiff_heightFunction.continuous.tendsto q).comp hq
  exact ⟨hmono.le_of_tendsto h1 t, hmono.ge_of_tendsto h2 t⟩

theorem CriticalPointBelowLevel.noConnectingOrbit (C : S.CriticalPointBelowLevel p b) (hpq : p ≠ q) (hqb : S.heightFunction q < b)
    (hqm : S.heightFunction q ≤ S.upper - 2 * S.margin) : NoConnectingTrajectory S.vectorField p q := by
  rintro ⟨γ, hγ, hp, hq⟩
  have hwin : ∀ t, S.heightFunction (γ t) ∈ Icc (S.lower + 2 * S.margin) (S.upper - 2 * S.margin) := fun t =>
    ⟨C.value_mem_Ioo.1.le.trans (heightFunction_mem_Icc_of_tendsto hγ hp hq t).1, (heightFunction_mem_Icc_of_tendsto hγ hp hq t).2.trans hqm⟩
  set z := γ 0 with hz
  have hθ : ∀ t, S.cutoffFlow t z = γ t := fun t => (eq_flow_of_isMIntegralCurve hγ hwin t).symm
  have hzp : Tendsto (fun t => S.cutoffFlow t z) atBot (𝓝 p) := hp.congr fun t => (hθ t).symm
  have hzne : z ≠ p := by
    intro h
    have hconst : ∀ t, S.cutoffFlow t z = p := fun t => by rw [h]; exact S.flow_eq_self_of_isCriticalPoint C.isCriticalPoint t
    have : Tendsto (fun _ : ℝ => p) atTop (𝓝 q) := (hq.congr fun t => (hθ t).symm).congr hconst
    exact hpq (tendsto_nhds_unique tendsto_const_nhds this)
  obtain ⟨t, ht⟩ := C.mem_orbitsMeetingLevel_of_backward_limit z hzp hzne
  have : S.heightFunction (γ t) ≤ S.heightFunction q := (heightFunction_mem_Icc_of_tendsto hγ hp hq t).2
  rw [← hθ t, ht] at this
  exact absurd hqb (not_lt.2 this)

theorem criticalPointAboveLevel_of_forall_criticalPointBelowLevel [SigmaCompactSpace M] (hq : IsCriticalPoint I S.heightFunction q)
    (hqm : S.heightFunction q ∈ Ioo (S.lower + 2 * S.margin) (S.upper - 2 * S.margin)) {a : ℝ} (haq : a < S.heightFunction q) (ha : S.lower + 2 * S.margin ≤ a)
    (hreg : ∀ z, S.heightFunction z = a → ¬ IsCriticalPoint I S.heightFunction z) (hqb : S.heightFunction q < b)
    (hbelow : ∀ c, IsCriticalPoint I S.heightFunction c → S.heightFunction c ∈ Ioo a (S.heightFunction q) → S.CriticalPointBelowLevel c b) : S.CriticalPointAboveLevel q a :=
  CriticalPointAboveLevel.of_noConnectingTrajectory hq hqm haq ha hreg fun c hc hcm =>
    (hbelow c hc hcm).noConnectingOrbit (fun h => (lt_irrefl _ (h ▸ hcm.2 : S.heightFunction q < S.heightFunction q))) hqb hqm.2.le

def AdaptedChart.toCriticalPassageData {lam : ℕ} (Ψ : S.AdaptedChart p lam) (hlam : lam = negativeIndex (secondDeriv I S.heightFunction p)) {ε : ℝ} (hε : 0 < ε)
    (hball : {y : Fin (Module.finrank ℝ E) → ℝ | sumSq y ≤ 2 * ε} ⊆ Ψ.chart.target) : CriticalPassageData I S.heightFunction p ε where
  chart := Ψ.chart
  mem_chart_source := Ψ.mem_source
  chart_apply_eq_zero := Ψ.apply_eq_zero
  contMDiffOn_chart := Ψ.contMDiffOn
  contMDiffOn_chart_symm := Ψ.contMDiffOn_symm
  index := lam
  index_eq := hlam
  eq_normalForm x hx := by rw [Ψ.eq_add_normalFormQuadratic x hx, normalFormQuadratic, sum_normalFormSign_mul_sq]; ring
  size_pos := hε
  sumSq_le_subset_target := hball
  bump := scaledBumpTailIntegral hε
  contDiff_bump := contDiff_scaledBumpTailIntegral hε
  lt_bump_zero := lt_scaledBumpTailIntegral_zero hε
  bump_eq_zero_of_le r hr := scaledBumpTailIntegral_eq_zero_of_le hε hr
  bump_nonneg := scaledBumpTailIntegral_nonneg hε
  bumpDeriv r := -(9 / 10) * (plateauBump hε : ℝ → ℝ) r
  hasDerivAt_bump := hasDerivAt_scaledBumpTailIntegral hε
  neg_one_lt_bumpDeriv := neg_one_lt_deriv_scaledBumpTailIntegral hε
  bumpDeriv_nonpos := deriv_scaledBumpTailIntegral_nonpos hε

omit [FiniteDimensional ℝ E] [T2Space M] in
@[simp] lemma AdaptedChart.toCriticalPassageData_chart {lam : ℕ} (Ψ : S.AdaptedChart p lam) (hlam : lam = negativeIndex (secondDeriv I S.heightFunction p)) {ε : ℝ} (hε : 0 < ε)
    (hball : {y : Fin (Module.finrank ℝ E) → ℝ | sumSq y ≤ 2 * ε} ⊆ Ψ.chart.target) : (Ψ.toCriticalPassageData hlam hε hball).chart = Ψ.chart := rfl

omit [FiniteDimensional ℝ E] [T2Space M] in
@[simp] lemma AdaptedChart.toCriticalPassageData_index {lam : ℕ} (Ψ : S.AdaptedChart p lam) (hlam : lam = negativeIndex (secondDeriv I S.heightFunction p)) {ε : ℝ} (hε : 0 < ε)
    (hball : {y : Fin (Module.finrank ℝ E) → ℝ | sumSq y ≤ 2 * ε} ⊆ Ψ.chart.target) : (Ψ.toCriticalPassageData hlam hε hball).index = lam := rfl

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
lemma AdaptedChart.sumSq_le_subset_chart_target {lam : ℕ} (Ψ : S.AdaptedChart p lam) {R ε : ℝ} (hR : Metric.closedBall (0 : Fin (Module.finrank ℝ E) → ℝ) R ⊆ Ψ.chart.target)
    (hεR : 2 * ε ≤ R ^ 2) (hR0 : 0 ≤ R) : {y : Fin (Module.finrank ℝ E) → ℝ | sumSq y ≤ 2 * ε} ⊆ Ψ.chart.target := fun y hy =>
  hR <| mem_closedBall_zero_iff.2 <| (norm_le_sqrt_of_sumSq_le hy).trans <| by
    calc Real.sqrt (2 * ε) ≤ Real.sqrt (R ^ 2) := Real.sqrt_le_sqrt hεR
      _ = R := Real.sqrt_sq hR0

section

variable {lam : ℕ} (Ψ : S.AdaptedChart p lam)
  (hlam : lam = negativeIndex (secondDeriv I S.heightFunction p)) {ε : ℝ} (hε : 0 < ε)
  (hball : {y : Fin (Module.finrank ℝ E) → ℝ | sumSq y ≤ 2 * ε} ⊆ Ψ.chart.target)

lemma AdaptedChart.tendsto_flow_descendingCellOfRescaledCoords {v : EuclideanSpace ℝ (Fin lam)} (hv : ‖v‖ ≤ 1) :
    Tendsto (fun s => S.cutoffFlow s ((Ψ.toCriticalPassageData hlam hε hball).descendingCellOfRescaledCoords v)) atTop (𝓝 p) := by
  set D := Ψ.toCriticalPassageData hlam hε hball
  have hyt : extendByZero (d := Module.finrank ℝ E) (Real.sqrt ε • WithLp.ofLp v) ∈ Ψ.chart.target :=
    D.descendingCell_subset_chart_target (D.extendByZero_sqrt_smul_mem_descendingCell_of_norm_le_one hv)
  have hx : D.descendingCellOfRescaledCoords v ∈ Ψ.chart.source := Ψ.chart.map_target hyt
  have hΦx : Ψ.chart (D.descendingCellOfRescaledCoords v) = extendByZero (Real.sqrt ε • WithLp.ofLp v) := Ψ.chart.right_inv hyt
  refine Ψ.tendsto_flow_atTop_of_memStableSubspace hx ?_ ?_
  · rw [hΦx]; exact fun i hi => extendByZero_of_le _ hi
  · intro r hr
    rw [hΦx]
    refine D.descendingCell_subset_chart_target ?_
    have : r • extendByZero (d := Module.finrank ℝ E) (Real.sqrt ε • WithLp.ofLp v) =
        extendByZero (Real.sqrt ε • WithLp.ofLp (r • v)) := by
      ext i; simp only [Pi.smul_apply, extendByZero, smul_eq_mul, WithLp.ofLp_smul]; split_ifs <;> ring
    rw [this]
    exact D.extendByZero_sqrt_smul_mem_descendingCell_of_norm_le_one (by rw [norm_smul, Real.norm_of_nonneg hr.1]; nlinarith [hr.2, norm_nonneg v])

lemma AdaptedChart.descendingCellOfRescaledCoords_mem_saturation {a : ℝ} (A : S.CriticalPointAboveLevel p a) {v : EuclideanSpace ℝ (Fin lam)} (hv : ‖v‖ ≤ 1) (hv0 : v ≠ 0) :
    (Ψ.toCriticalPassageData hlam hε hball).descendingCellOfRescaledCoords v ∈ S.orbitsMeetingLevel a := by
  refine A.mem_orbitsMeetingLevel_of_tendsto_atTop _ (Ψ.tendsto_flow_descendingCellOfRescaledCoords hlam hε hball hv) fun h => hv0 ?_
  have hF := (Ψ.toCriticalPassageData hlam hε hball).apply_descendingCellOfRescaledCoords hv
  rw [h] at hF
  have : ε * ‖v‖ ^ 2 = 0 := by linarith
  rcases mul_eq_zero.1 this with h0 | h0
  · exact absurd h0 hε.ne'
  · exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h0)

def AdaptedChart.descendingDisc (a : ℝ) (u : EuclideanSpace ℝ (Fin lam)) : M :=
  if ‖u‖ ≤ 1 / 2 then (Ψ.toCriticalPassageData hlam hε hball).descendingCellOfRescaledCoords ((2 : ℝ) • u)
  else
    let x := (Ψ.toCriticalPassageData hlam hε hball).descendingCellOfRescaledCoords (‖u‖⁻¹ • u)
    S.cutoffFlow ((2 * ‖u‖ - 1) * S.crossingTime a x) x

lemma AdaptedChart.descendingDisc_of_norm_le {a : ℝ} {u : EuclideanSpace ℝ (Fin lam)} (hu : ‖u‖ ≤ 1 / 2) :
    Ψ.descendingDisc hlam hε hball a u = (Ψ.toCriticalPassageData hlam hε hball).descendingCellOfRescaledCoords ((2 : ℝ) • u) := if_pos hu

lemma AdaptedChart.descendingDisc_of_lt_norm {a : ℝ} {u : EuclideanSpace ℝ (Fin lam)} (hu : 1 / 2 < ‖u‖) :
    Ψ.descendingDisc hlam hε hball a u =
      S.cutoffFlow ((2 * ‖u‖ - 1) * S.crossingTime a ((Ψ.toCriticalPassageData hlam hε hball).descendingCellOfRescaledCoords (‖u‖⁻¹ • u))) ((Ψ.toCriticalPassageData hlam hε hball).descendingCellOfRescaledCoords (‖u‖⁻¹ • u)) :=
  if_neg (not_le.2 hu)

@[simp] lemma AdaptedChart.descendingDisc_zero {a : ℝ} : Ψ.descendingDisc hlam hε hball a 0 = p := by
  rw [Ψ.descendingDisc_of_norm_le hlam hε hball (by simp), smul_zero]
  show Ψ.chart.symm (extendByZero (Real.sqrt ε • WithLp.ofLp (0 : EuclideanSpace ℝ (Fin lam)))) = p
  have : extendByZero (d := Module.finrank ℝ E) (Real.sqrt ε • WithLp.ofLp (0 : EuclideanSpace ℝ (Fin lam))) = 0 := by
    ext i; simp [extendByZero]
  rw [this, ← Ψ.apply_eq_zero, Ψ.chart.left_inv Ψ.mem_source]

theorem AdaptedChart.continuousOn_descendingDisc {a : ℝ} (A : S.CriticalPointAboveLevel p a) (ha : S.RegularInteriorLevel a) :
    ContinuousOn (Ψ.descendingDisc hlam hε hball a) (Metric.closedBall 0 1) := by
  set D := Ψ.toCriticalPassageData hlam hε hball
  have h1 : ContinuousOn (fun u : EuclideanSpace ℝ (Fin lam) => D.descendingCellOfRescaledCoords ((2 : ℝ) • u)) {u | ‖u‖ ≤ 1 / 2} :=
    D.continuousOn_descendingCellOfRescaledCoords.comp (continuous_const_smul _).continuousOn fun u hu => by
      have hu' : ‖u‖ ≤ 1 / 2 := hu
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_two]; linarith
  have h2 : ContinuousOn (fun u : EuclideanSpace ℝ (Fin lam) =>
      S.cutoffFlow ((2 * ‖u‖ - 1) * S.crossingTime a (D.descendingCellOfRescaledCoords (‖u‖⁻¹ • u))) (D.descendingCellOfRescaledCoords (‖u‖⁻¹ • u))) {u | 1 / 2 ≤ ‖u‖ ∧ ‖u‖ ≤ 1} := by
    have hx : ContinuousOn (fun u : EuclideanSpace ℝ (Fin lam) => D.descendingCellOfRescaledCoords (‖u‖⁻¹ • u)) {u | 1 / 2 ≤ ‖u‖ ∧ ‖u‖ ≤ 1} := by
      refine D.continuousOn_descendingCellOfRescaledCoords.comp ?_ fun u hu => ?_
      · exact ((continuous_norm.continuousOn.inv₀ fun u hu => by linarith [hu.1]).smul continuousOn_id)
      · rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by linarith [hu.1])]
    have hSat : ∀ u ∈ {u : EuclideanSpace ℝ (Fin lam) | 1 / 2 ≤ ‖u‖ ∧ ‖u‖ ≤ 1}, D.descendingCellOfRescaledCoords (‖u‖⁻¹ • u) ∈ S.orbitsMeetingLevel a := by
      intro u hu
      obtain ⟨hu1, -⟩ := hu
      have hu0 : u ≠ 0 := fun h => by rw [h, norm_zero] at hu1; linarith
      refine Ψ.descendingCellOfRescaledCoords_mem_saturation hlam hε hball A (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hu0)]) ?_
      intro h
      rcases smul_eq_zero.1 h with h | h
      · exact hu0 (norm_eq_zero.1 (inv_eq_zero.1 h))
      · exact hu0 h
    have hτ : ContinuousOn (fun u : EuclideanSpace ℝ (Fin lam) => S.crossingTime a (D.descendingCellOfRescaledCoords (‖u‖⁻¹ • u))) {u | 1 / 2 ≤ ‖u‖ ∧ ‖u‖ ≤ 1} :=
      ha.continuousOn_crossingTime.comp hx hSat
    have ht : ContinuousOn (fun u : EuclideanSpace ℝ (Fin lam) => (2 * ‖u‖ - 1) * S.crossingTime a (D.descendingCellOfRescaledCoords (‖u‖⁻¹ • u)))
        {u | 1 / 2 ≤ ‖u‖ ∧ ‖u‖ ≤ 1} :=
      ((continuous_const.mul continuous_norm).sub continuous_const).continuousOn.mul hτ
    exact S.continuous_uncurry_flow.comp_continuousOn (ht.prodMk hx)
  have hcover : Metric.closedBall (0 : EuclideanSpace ℝ (Fin lam)) 1 ⊆ {u | ‖u‖ ≤ 1 / 2} ∪ {u | 1 / 2 ≤ ‖u‖ ∧ ‖u‖ ≤ 1} := fun u hu => by
    rcases le_total ‖u‖ (1 / 2) with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, mem_closedBall_zero_iff.1 hu⟩
  refine ContinuousOn.mono ?_ hcover
  refine (h1.congr fun u hu => Ψ.descendingDisc_of_norm_le hlam hε hball hu).union_of_isClosed
    (h2.congr fun u hu => ?_) (isClosed_le continuous_norm continuous_const)
    (isClosed_le continuous_const continuous_norm |>.inter (isClosed_le continuous_norm continuous_const))
  rcases hu.1.eq_or_lt with h | h
  · rw [Ψ.descendingDisc_of_norm_le hlam hε hball h.symm.le]
    simp only [← h]
    norm_num
    rfl
  · exact Ψ.descendingDisc_of_lt_norm hlam hε hball h

theorem AdaptedChart.heightFunction_descendingDisc_of_norm_eq_one {a : ℝ} (A : S.CriticalPointAboveLevel p a) {u : EuclideanSpace ℝ (Fin lam)} (hu : ‖u‖ = 1) :
    S.heightFunction (Ψ.descendingDisc hlam hε hball a u) = a := by
  rw [Ψ.descendingDisc_of_lt_norm hlam hε hball (by rw [hu]; norm_num), hu]
  norm_num
  exact S.heightFunction_flow_crossingTime (Ψ.descendingCellOfRescaledCoords_mem_saturation hlam hε hball A (by rw [hu]) (by rw [← norm_ne_zero_iff, hu]; norm_num))

lemma crossingTime_neg_of_lt {a : ℝ} {x : M} (hx : x ∈ S.orbitsMeetingLevel a) (hax : a < S.heightFunction x) : S.crossingTime a x < 0 := by
  by_contra h
  have hmono := S.monotone_heightFunction_flow x (not_lt.1 h)
  simp only [S.cutoffFlow_zero] at hmono
  rw [S.heightFunction_flow_crossingTime hx] at hmono
  exact absurd hax (not_lt.2 hmono)

theorem AdaptedChart.heightFunction_descendingDisc_mem_Icc {a : ℝ} (A : S.CriticalPointAboveLevel p a) (haε : a < S.heightFunction p - ε) {u : EuclideanSpace ℝ (Fin lam)}
    (hu : ‖u‖ ≤ 1) : S.heightFunction (Ψ.descendingDisc hlam hε hball a u) ∈ Icc a (S.heightFunction p) := by
  set D := Ψ.toCriticalPassageData hlam hε hball
  rcases le_or_gt ‖u‖ (1 / 2) with h | h
  · rw [Ψ.descendingDisc_of_norm_le hlam hε hball h]
    have h2u : ‖(2 : ℝ) • u‖ ≤ 1 := by rw [norm_smul, Real.norm_two]; linarith
    have hF : S.heightFunction (D.descendingCellOfRescaledCoords ((2 : ℝ) • u)) = S.heightFunction p - ε * ‖(2 : ℝ) • u‖ ^ 2 := D.apply_descendingCellOfRescaledCoords h2u
    rw [hF]
    have hsq : ‖(2 : ℝ) • u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg ((2 : ℝ) • u)]
    constructor <;> nlinarith [hε.le, sq_nonneg ‖(2 : ℝ) • u‖]
  · rw [Ψ.descendingDisc_of_lt_norm hlam hε hball h]
    set x := D.descendingCellOfRescaledCoords (‖u‖⁻¹ • u) with hxdef
    have hu0 : u ≠ 0 := fun h0 => by rw [h0, norm_zero] at h; linarith
    have hv : ‖‖u‖⁻¹ • u‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hu0)]
    have hFx : S.heightFunction x = S.heightFunction p - ε := by
      have := D.apply_descendingCellOfRescaledCoords hv.le; rw [hv] at this; rw [hxdef, this]; ring
    have hxSat : x ∈ S.orbitsMeetingLevel a := Ψ.descendingCellOfRescaledCoords_mem_saturation hlam hε hball A hv.le (by rw [← norm_ne_zero_iff, hv]; norm_num)
    have hτ : S.crossingTime a x < 0 := crossingTime_neg_of_lt hxSat (by rw [hFx]; exact haε)
    have hs1 : S.crossingTime a x ≤ (2 * ‖u‖ - 1) * S.crossingTime a x := by nlinarith
    have hs0 : (2 * ‖u‖ - 1) * S.crossingTime a x ≤ 0 := by nlinarith
    constructor
    · have h1 : S.heightFunction (S.cutoffFlow (S.crossingTime a x) x) ≤ S.heightFunction (S.cutoffFlow ((2 * ‖u‖ - 1) * S.crossingTime a x) x) := S.monotone_heightFunction_flow x hs1
      rwa [S.heightFunction_flow_crossingTime hxSat] at h1
    · have h2 : S.heightFunction (S.cutoffFlow ((2 * ‖u‖ - 1) * S.crossingTime a x) x) ≤ S.heightFunction (S.cutoffFlow 0 x) := S.monotone_heightFunction_flow x hs0
      rw [S.cutoffFlow_zero] at h2
      linarith

open ClassicalDifferentialTopology.ClassicalTopology.SingularHomology in
def AdaptedChart.descendingDiscPairMap {a : ℝ} (A : S.CriticalPointAboveLevel p a) (ha : S.RegularInteriorLevel a) (haε : a < S.heightFunction p - ε) (t : ℝ) (ht : S.heightFunction p ≤ t) :
    C(disk lam, ↥(VectorFieldFlow.sublevelSet S.heightFunction t)) where
  toFun u := ⟨Ψ.descendingDisc hlam hε hball a u.1, ((Ψ.heightFunction_descendingDisc_mem_Icc hlam hε hball A haε (mem_closedBall_zero_iff.1 u.2)).2.trans ht : _)⟩
  continuous_toFun := ((Ψ.continuousOn_descendingDisc hlam hε hball A ha).comp_continuous continuous_subtype_val
    fun u => u.2).subtype_mk _

open ClassicalDifferentialTopology.ClassicalTopology.SingularHomology in
@[simp] lemma AdaptedChart.descendingDiscPairMap_apply_coe {a : ℝ} (A : S.CriticalPointAboveLevel p a) (ha : S.RegularInteriorLevel a) (haε : a < S.heightFunction p - ε) (t : ℝ)
    (ht : S.heightFunction p ≤ t) (u : disk lam) : ((Ψ.descendingDiscPairMap hlam hε hball A ha haε t ht u : ↥(VectorFieldFlow.sublevelSet S.heightFunction t)) : M) =
      Ψ.descendingDisc hlam hε hball a u.1 := rfl

open ClassicalDifferentialTopology.ClassicalTopology.SingularHomology in
def AdaptedChart.descendingDiscShrinkHomotopy {a : ℝ} (A : S.CriticalPointAboveLevel p a) (ha : S.RegularInteriorLevel a) (haε : a < S.heightFunction p - ε) (t : ℝ) (ht : S.heightFunction p ≤ t) :
    C(unitInterval × disk lam, ↥(VectorFieldFlow.sublevelSet S.heightFunction t)) where
  toFun q := ⟨Ψ.descendingDisc hlam hε hball a (((1 : ℝ) + q.1)⁻¹ • q.2.1), by
    refine ((Ψ.heightFunction_descendingDisc_mem_Icc hlam hε hball A haε ?_).2.trans ht : _)
    have h1 : (0 : ℝ) < 1 + q.1 := by linarith [q.1.2.1]
    rw [norm_smul, norm_inv, Real.norm_of_nonneg h1.le]
    calc (1 + (q.1 : ℝ))⁻¹ * ‖(q.2 : EuclideanSpace ℝ (Fin lam))‖ ≤ 1 * 1 := by
          gcongr
          · exact inv_le_one_of_one_le₀ (by linarith [q.1.2.1])
          · exact mem_closedBall_zero_iff.1 q.2.2
      _ = 1 := one_mul 1⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine (Ψ.continuousOn_descendingDisc hlam hε hball A ha).comp_continuous ?_ fun q => ?_
    · have hc : Continuous fun q : unitInterval × disk lam => ((1 : ℝ) + q.1)⁻¹ :=
        (continuous_const.add (continuous_subtype_val.comp continuous_fst)).inv₀ fun q => by
          show (1 : ℝ) + (q.1 : ℝ) ≠ 0; linarith [q.1.2.1]
      exact hc.smul (continuous_subtype_val.comp continuous_snd)
    · have h1 : (0 : ℝ) < 1 + q.1 := by linarith [q.1.2.1]
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg h1.le]
      calc (1 + (q.1 : ℝ))⁻¹ * ‖(q.2 : EuclideanSpace ℝ (Fin lam))‖ ≤ 1 * 1 := by
            gcongr
            · exact inv_le_one_of_one_le₀ (by linarith [q.1.2.1])
            · exact mem_closedBall_zero_iff.1 q.2.2
        _ = 1 := one_mul 1

open ClassicalDifferentialTopology.ClassicalTopology.SingularHomology in
lemma AdaptedChart.descendingDiscShrinkHomotopy_apply_coe {a : ℝ} (A : S.CriticalPointAboveLevel p a) (ha : S.RegularInteriorLevel a) (haε : a < S.heightFunction p - ε) (t : ℝ)
    (ht : S.heightFunction p ≤ t) (q : unitInterval × disk lam) :
    ((Ψ.descendingDiscShrinkHomotopy hlam hε hball A ha haε t ht q : ↥(VectorFieldFlow.sublevelSet S.heightFunction t)) : M) =
      Ψ.descendingDisc hlam hε hball a (((1 : ℝ) + q.1)⁻¹ • q.2.1) := rfl

open ClassicalDifferentialTopology.ClassicalTopology.SingularHomology in
lemma AdaptedChart.descendingDiscShrinkHomotopy_zero {a : ℝ} (A : S.CriticalPointAboveLevel p a) (ha : S.RegularInteriorLevel a) (haε : a < S.heightFunction p - ε) (t : ℝ)
    (ht : S.heightFunction p ≤ t) (u : disk lam) :
    Ψ.descendingDiscShrinkHomotopy hlam hε hball A ha haε t ht (0, u) = Ψ.descendingDiscPairMap hlam hε hball A ha haε t ht u := by
  ext; simp [descendingDiscShrinkHomotopy_apply_coe]

open ClassicalDifferentialTopology.ClassicalTopology.SingularHomology in
lemma AdaptedChart.descendingDiscShrinkHomotopy_one {a : ℝ} (A : S.CriticalPointAboveLevel p a) (ha : S.RegularInteriorLevel a) (haε : a < S.heightFunction p - ε) (t : ℝ)
    (ht : S.heightFunction p ≤ t) (u : disk lam) :
    ((Ψ.descendingDiscShrinkHomotopy hlam hε hball A ha haε t ht (1, u) : ↥(VectorFieldFlow.sublevelSet S.heightFunction t)) : M) =
      (Ψ.toCriticalPassageData hlam hε hball).descendingCellOfRescaledCoords u.1 := by
  rw [descendingDiscShrinkHomotopy_apply_coe]
  have h2 : ((1 : ℝ) + ((1 : unitInterval) : ℝ))⁻¹ = 1 / 2 := by norm_num
  rw [h2, Ψ.descendingDisc_of_norm_le hlam hε hball]
  · congr 1
    rw [smul_smul]; norm_num
  · rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1 / 2)]
    have := mem_closedBall_zero_iff.1 u.2
    linarith

open ClassicalDifferentialTopology.ClassicalTopology.SingularHomology in
lemma AdaptedChart.heightFunction_descendingDiscShrinkHomotopy_le {a : ℝ} (A : S.CriticalPointAboveLevel p a) (ha : S.RegularInteriorLevel a) (haε : a < S.heightFunction p - ε) (t : ℝ)
    (ht : S.heightFunction p ≤ t) (s : unitInterval) {u : disk lam} (hu : u ∈ diskBoundary lam) :
    S.heightFunction ((Ψ.descendingDiscShrinkHomotopy hlam hε hball A ha haε t ht (s, u) : ↥(VectorFieldFlow.sublevelSet S.heightFunction t)) : M) ≤ S.heightFunction p - ε := by
  rw [descendingDiscShrinkHomotopy_apply_coe]
  set D := Ψ.toCriticalPassageData hlam hε hball
  set w : EuclideanSpace ℝ (Fin lam) := ((1 : ℝ) + s)⁻¹ • u.1 with hw
  have hu1 : ‖(u : EuclideanSpace ℝ (Fin lam))‖ = 1 := hu
  have hs0 : (0 : ℝ) ≤ s := s.2.1
  have hs1 : (s : ℝ) ≤ 1 := s.2.2
  have hnw : ‖w‖ = ((1 : ℝ) + s)⁻¹ := by rw [hw, norm_smul, norm_inv, Real.norm_of_nonneg (by linarith), hu1, mul_one]
  have hw_ge : 1 / 2 ≤ ‖w‖ := by rw [hnw]; rw [le_inv_comm₀ (by norm_num) (by linarith)]; norm_num; linarith
  have hw_le : ‖w‖ ≤ 1 := by rw [hnw]; exact inv_le_one_of_one_le₀ (by linarith)
  have hw0 : w ≠ 0 := fun h => by rw [h, norm_zero] at hw_ge; linarith
  rcases hw_ge.eq_or_lt with h | h
  · rw [Ψ.descendingDisc_of_norm_le hlam hε hball h.symm.le]
    have h2 : ‖(2 : ℝ) • w‖ = 1 := by rw [norm_smul, Real.norm_two, ← h]; norm_num
    have := D.apply_descendingCellOfRescaledCoords h2.le
    rw [h2] at this
    linarith
  · rw [Ψ.descendingDisc_of_lt_norm hlam hε hball h]
    set x := D.descendingCellOfRescaledCoords (‖w‖⁻¹ • w)
    have hv : ‖‖w‖⁻¹ • w‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw0)]
    have hFx : S.heightFunction x = S.heightFunction p - ε := by have := D.apply_descendingCellOfRescaledCoords hv.le; rw [hv] at this; linarith
    have hxSat : x ∈ S.orbitsMeetingLevel a := Ψ.descendingCellOfRescaledCoords_mem_saturation hlam hε hball A hv.le (by rw [← norm_ne_zero_iff, hv]; norm_num)
    have hτ : S.crossingTime a x < 0 := crossingTime_neg_of_lt hxSat (by rw [hFx]; exact haε)
    have hs : (2 * ‖w‖ - 1) * S.crossingTime a x ≤ 0 := by nlinarith
    have := S.monotone_heightFunction_flow x hs
    simp only [S.cutoffFlow_zero] at this
    linarith

end

end GradientSlabData

end ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement
