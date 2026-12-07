import MonopoleEquations.WeightedAnalysis.WeightedNormIntegralEstimates
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace CompactEmbedding
open WeightedPuncturedPlane

theorem mul_lt_div_three_of_lt {a x e : ℝ} (ha : 0 ≤ a) (he : 0 < e) (hx0 : 0 ≤ x) (hx : x < e / (3 * (a + 1))) :
    a * x < e / 3 := by
  rw [lt_div_iff₀ (by positivity)] at hx
  nlinarith

theorem mul_lt_div_two_of_lt {a x e : ℝ} (ha : 0 ≤ a) (he : 0 < e) (hx0 : 0 ≤ x) (hx : x < e / (2 * (a + 1))) :
    a * x < e / 2 := by
  rw [lt_div_iff₀ (by positivity)] at hx
  nlinarith

theorem cast_add_one (k : ℕ) : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring

section
variable [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] [Fact ScaledDerivBoundedCalculus] [Fact LocalCompactEmbeddingAndLimits]
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {σ : W →L[ℝ] W} {s : InnerProductScale (rapidEquivariantSubmodule σ)}

theorem weightedNormSq_le_integral_sublevel_add (k : ℕ) {R : ℝ} (hR : 0 < R) : ∃ M, 0 ≤ M ∧ ∀ v : rapidEquivariantSubmodule σ,
    weightedNormSq k k v.1 ≤ M * (∫ z in weightSublevelSet R, scaledJetNormSq k v.1 z) + weightedNormSq ((k : ℝ) + 1) (k + 1) v.1 / R ^ 2 := by
  obtain ⟨c, hc, hcl⟩ := exists_pos_le_lengthScale_of_mem_weightSublevelSet R
  refine ⟨R ^ (2 * (k : ℝ)) / c ^ 2, div_nonneg (Real.rpow_nonneg hR.le _) (sq_nonneg c), fun v => ?_⟩
  have h := integral_le_mul_setIntegral_add_of_le_indicator R (R ^ (2 * (k : ℝ)) / c ^ 2) (integrable_weightedNormIntegrand_of_mem_rapidEquivariant v k k)
    ((integrable_weightedNormIntegrand_of_mem_rapidEquivariant v ((k : ℝ) + 1) (k + 1)).div_const (R ^ 2)) (integrableOn_scaledJetNormSq_weightSublevelSet (contDiffOn_of_mem_rapidEquivariantSubmodule v) k R)
    (fun z hz => weightedNormIntegrand_le_indicator_add_succ (Nat.cast_nonneg k) hR hc hcl k v.1 hz)
  rw [integral_div] at h
  exact h

theorem hasCompactEmbedding_of_isStandardScale (hs : IsStandardScale s) : s.HasCompactEmbedding := by
  intro k u C hu
  obtain ⟨C1, hC1, h1⟩ := hs.exists_inner_self_comparable_weightedNormSq (k + 1)
  obtain ⟨C0, hC0, h0⟩ := hs.exists_inner_self_comparable_weightedNormSq k
  rw [cast_add_one] at h1
  have hip : ∀ n, s.innerForm (k + 1) (u n) (u n) ≤ C ^ 2 := fun n => by
    rw [← innerProductScale_levelNorm_sq]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (hu n) 2
  have hwn : ∀ n, weightedNormSq ((k : ℝ) + 1) (k + 1) (u n).1 ≤ C1 * C ^ 2 := fun n =>
    (h1 (u n)).2.trans (mul_le_mul_of_nonneg_left (hip n) hC1.le)
  let P : ℕ → (ℕ → ℕ) → Prop := fun j h => ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
    ∫ z in weightSublevelSet ((j : ℝ) + 1), scaledJetNormSq k ((u (h m)).1 - (u (h n)).1) z < ε
  have hext : ∀ j (g : ℕ → ℕ), ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ P j (g ∘ ψ) := by
    intro j g
    obtain ⟨ψ, hψ, hc⟩ := ((Fact.out : LocalCompactEmbeddingAndLimits) W (fun n => (u (g n)).1) (fun n => contDiffOn_of_mem_rapidEquivariantSubmodule _)).1 k
      ((j : ℝ) + 1) (C1 * C ^ 2) (fun n =>
        (setIntegral_scaledJetNormSq_le_weightedNormSq (contDiffOn_of_mem_rapidEquivariantSubmodule _) (by positivity) (k + 1) _ (integrable_weightedNormIntegrand_of_mem_rapidEquivariant _ _ _)).trans (hwn _))
    exact ⟨ψ, hψ, hc⟩
  have hcl : ∀ j (g h : ℕ → ℕ), (∃ K, ∀ m ≥ K, ∃ a ≥ m, h m = g a) → P j g → P j h := by
    rintro j g h ⟨K, hK⟩ hg ε hε
    obtain ⟨N, hN⟩ := hg ε hε
    refine ⟨max N K, fun m hm n hn => ?_⟩
    obtain ⟨a, ha, hma⟩ := hK m (le_of_max_le_right hm)
    obtain ⟨b, hb, hnb⟩ := hK n (le_of_max_le_right hn)
    rw [hma, hnb]
    exact hN a ((le_of_max_le_left hm).trans ha) b ((le_of_max_le_left hn).trans hb)
  obtain ⟨φ, hφ, hP⟩ := exists_strictMono_forall_of_exists_subseq P hext hcl
  refine ⟨φ, hφ, fun ε hε => ?_⟩
  obtain ⟨j, hj⟩ := exists_nat_gt (8 * C0 * C1 * C ^ 2 / ε ^ 2)
  set R : ℝ := (j : ℝ) + 1 with hRdef
  have hR1 : 1 ≤ R := by rw [hRdef]; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hR : 0 < R := by linarith
  obtain ⟨M, hM0, hM⟩ := weightedNormSq_le_integral_sublevel_add (σ := σ) k hR
  obtain ⟨N, hN⟩ := hP j (ε ^ 2 / (2 * (C0 * M + 1))) (by positivity)
  refine ⟨N, fun m hm n hn => ?_⟩
  have hI : ∫ z in weightSublevelSet R, scaledJetNormSq k (u (φ m) - u (φ n)).1 z < ε ^ 2 / (2 * (C0 * M + 1)) := hN m hm n hn
  have hI0 : 0 ≤ ∫ z in weightSublevelSet R, scaledJetNormSq k (u (φ m) - u (φ n)).1 z :=
    setIntegral_nonneg (measurableSet_weightSublevelSet R) fun z _ => scaledJetNormSq_nonneg _ _ _
  have hT : weightedNormSq ((k : ℝ) + 1) (k + 1) (u (φ m) - u (φ n)).1 ≤ C1 * (4 * C ^ 2) := by
    refine (h1 _).2.trans (mul_le_mul_of_nonneg_left ?_ hC1.le)
    have := innerProductScale_inner_sub_self_le s (k + 1) (u (φ m)) (u (φ n))
    linarith [hip (φ m), hip (φ n)]
  have hsp := hM (u (φ m) - u (φ n))
  have hip0 := (h0 (u (φ m) - u (φ n))).1
  have hA : 8 * C0 * C1 * C ^ 2 < ε ^ 2 * R ^ 2 := by
    have h2 : 8 * C0 * C1 * C ^ 2 / ε ^ 2 < R := hj.trans (by rw [hRdef]; linarith)
    rw [div_lt_iff₀ (by positivity)] at h2
    have : R * ε ^ 2 ≤ R ^ 2 * ε ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg ε)
    linarith
  set X := weightedNormSq ((k : ℝ) + 1) (k + 1) (u (φ m) - u (φ n)).1 / R ^ 2 with hXdef
  have hXR : X * R ^ 2 = weightedNormSq ((k : ℝ) + 1) (k + 1) (u (φ m) - u (φ n)).1 := by
    rw [hXdef]; exact div_mul_cancel₀ _ (by positivity)
  have hB : C0 * X < ε ^ 2 / 2 := by
    have h3 : C0 * X * R ^ 2 < ε ^ 2 / 2 * R ^ 2 := by
      rw [mul_assoc, hXR]
      nlinarith [mul_le_mul_of_nonneg_left hT hC0.le]
    exact lt_of_mul_lt_mul_right h3 (sq_nonneg R)
  have hCc := mul_lt_div_two_of_lt (mul_nonneg hC0.le hM0) (by positivity) hI0 hI
  show s.levelNorm k (u (φ m) - u (φ n)) < ε
  rw [InnerProductScale.levelNorm, Real.sqrt_lt' hε]
  calc s.innerForm k (u (φ m) - u (φ n)) (u (φ m) - u (φ n))
      ≤ C0 * weightedNormSq k k (u (φ m) - u (φ n)).1 := hip0
    _ ≤ C0 * (M * (∫ z in weightSublevelSet R, scaledJetNormSq k (u (φ m) - u (φ n)).1 z) + X) :=
        mul_le_mul_of_nonneg_left hsp hC0.le
    _ = C0 * M * (∫ z in weightSublevelSet R, scaledJetNormSq k (u (φ m) - u (φ n)).1 z) + C0 * X := by ring
    _ < ε ^ 2 / 2 + ε ^ 2 / 2 := add_lt_add hCc hB
    _ = ε ^ 2 := by ring

theorem inj (hs : IsStandardScale s) : s.HasInjectiveInclusion := by
  intro k u hC h0
  obtain ⟨C1, hC1, h1⟩ := hs.exists_inner_self_comparable_weightedNormSq (k + 1)
  obtain ⟨C0, hC0, h0'⟩ := hs.exists_inner_self_comparable_weightedNormSq k
  rw [cast_add_one] at h1
  have hsq0 : Tendsto (fun n => s.innerForm k (u n) (u n)) atTop (𝓝 0) := by
    simpa [innerProductScale_levelNorm_sq] using h0.pow 2
  have hCip : ∀ δ > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, s.innerForm (k + 1) (u m - u n) (u m - u n) < δ := by
    intro δ hδ
    obtain ⟨N, hN⟩ := hC (√δ) (Real.sqrt_pos.2 hδ)
    exact ⟨N, fun m hm n hn => (Real.sqrt_lt_sqrt_iff (innerProductScale_inner_self_nonneg _ _ _)).1 (hN m hm n hn)⟩
  suffices hw : Tendsto (fun n => weightedNormSq ((k : ℝ) + 1) (k + 1) (u n).1) atTop (𝓝 0) by
    have hip : Tendsto (fun n => s.innerForm (k + 1) (u n) (u n)) atTop (𝓝 0) :=
      squeeze_zero (fun n => innerProductScale_inner_self_nonneg _ _ _) (fun n => (h1 (u n)).1) (by simpa using hw.const_mul C1)
    have := (Real.continuous_sqrt.tendsto 0).comp hip
    simpa [InnerProductScale.levelNorm, Function.comp_def] using this
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N0, hN0⟩ := hCip (ε / (6 * C1 + 1)) (by positivity)
  set Tg := weightedNormSq ((k : ℝ) + 1 + 1) (k + 1) (u N0).1 with hTg
  have hTg0 : 0 ≤ Tg := integral_nonneg fun z => weightedNormIntegrand_nonneg _ _ _ z
  obtain ⟨j, hj⟩ := exists_nat_gt (6 * Tg / ε)
  set R : ℝ := (j : ℝ) + 1 with hRdef
  have hR1 : 1 ≤ R := by rw [hRdef]; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hR : 0 < R := by linarith
  obtain ⟨c, hc, hcl⟩ := exists_pos_le_lengthScale_of_mem_weightSublevelSet R
  set M := R ^ (2 * ((k : ℝ) + 1)) / c ^ 2 with hMdef
  have hM0 : 0 ≤ M := div_nonneg (Real.rpow_nonneg hR.le _) (sq_nonneg c)
  have hloc : Tendsto (fun n => ∫ z in weightSublevelSet R, scaledJetNormSq (k + 1) (u n).1 z) atTop (𝓝 0) := by
    refine ((Fact.out : LocalCompactEmbeddingAndLimits) W (fun n => (u n).1) (fun n => contDiffOn_of_mem_rapidEquivariantSubmodule _)).2.1 k R ?_ ?_
    · intro ε' hε'
      obtain ⟨N, hN⟩ := hCip (ε' / C1) (div_pos hε' hC1)
      refine ⟨N, fun m hm n hn => ?_⟩
      have a := setIntegral_scaledJetNormSq_le_weightedNormSq (contDiffOn_of_mem_rapidEquivariantSubmodule (u m - u n)) (p := (k : ℝ) + 1) (by positivity) (k + 1) (R + 1)
        (integrable_weightedNormIntegrand_of_mem_rapidEquivariant _ _ _)
      have b := (h1 (u m - u n)).2
      have c' := hN m hm n hn
      rw [lt_div_iff₀ hC1] at c'
      show ∫ z in weightSublevelSet (R + 1), scaledJetNormSq (k + 1) (u m - u n).1 z < ε'
      nlinarith
    · have hz : Tendsto (fun n => C0 * s.innerForm k (u n) (u n)) atTop (𝓝 0) := by
        simpa using hsq0.const_mul C0
      refine squeeze_zero (fun n => setIntegral_nonneg (measurableSet_weightSublevelSet _) fun z _ => scaledJetNormSq_nonneg _ _ _)
        (fun n => ?_) hz
      exact (setIntegral_scaledJetNormSq_le_weightedNormSq (contDiffOn_of_mem_rapidEquivariantSubmodule (u n)) (p := (k : ℝ)) (Nat.cast_nonneg k) k (R + 1) (integrable_weightedNormIntegrand_of_mem_rapidEquivariant _ _ _)).trans
        (h0' (u n)).2
  obtain ⟨N1, hN1⟩ := (Metric.tendsto_atTop.1 hloc) (ε / (3 * (M + 1))) (by positivity)
  refine ⟨max N0 N1, fun n hn => ?_⟩
  have hGi : Integrable (fun z => 2 * weightedNormIntegrand ((k : ℝ) + 1) (k + 1) (u n - u N0).1 z +
      2 * (weightedNormIntegrand ((k : ℝ) + 1 + 1) (k + 1) (u N0).1 z / R ^ 2)) :=
    ((integrable_weightedNormIntegrand_of_mem_rapidEquivariant (u n - u N0) _ _).const_mul 2).add (((integrable_weightedNormIntegrand_of_mem_rapidEquivariant (u N0) _ _).div_const _).const_mul 2)
  have hsp := integral_le_mul_setIntegral_add_of_le_indicator R M (integrable_weightedNormIntegrand_of_mem_rapidEquivariant (u n) ((k : ℝ) + 1) (k + 1)) hGi (integrableOn_scaledJetNormSq_weightSublevelSet (contDiffOn_of_mem_rapidEquivariantSubmodule (u n)) (k + 1) R)
    (fun z hz => weightedNormIntegrand_le_indicator_add_approx (q := (k : ℝ) + 1) (by positivity) hR hc hcl (k + 1) (contDiffOn_of_mem_rapidEquivariantSubmodule (u n))
      (contDiffOn_of_mem_rapidEquivariantSubmodule (u N0)) hz)
  have hG : ∫ z, (2 * weightedNormIntegrand ((k : ℝ) + 1) (k + 1) (u n - u N0).1 z +
      2 * (weightedNormIntegrand ((k : ℝ) + 1 + 1) (k + 1) (u N0).1 z / R ^ 2)) =
      2 * weightedNormSq ((k : ℝ) + 1) (k + 1) (u n - u N0).1 + 2 * (Tg / R ^ 2) := by
    rw [integral_add ((integrable_weightedNormIntegrand_of_mem_rapidEquivariant (u n - u N0) _ _).const_mul 2)
      (((integrable_weightedNormIntegrand_of_mem_rapidEquivariant (u N0) _ _).div_const _).const_mul 2), integral_const_mul, integral_const_mul,
      integral_div]
    rfl
  rw [hG] at hsp
  have hI0 : 0 ≤ ∫ z in weightSublevelSet R, scaledJetNormSq (k + 1) (u n).1 z :=
    setIntegral_nonneg (measurableSet_weightSublevelSet R) fun z _ => scaledJetNormSq_nonneg _ _ _
  have hI : ∫ z in weightSublevelSet R, scaledJetNormSq (k + 1) (u n).1 z < ε / (3 * (M + 1)) := by
    have := hN1 n (le_of_max_le_right hn)
    rw [Real.dist_eq, sub_zero] at this
    exact (le_abs_self _).trans_lt this
  have hp1 := mul_lt_div_three_of_lt hM0 hε hI0 hI
  have hp2 : 2 * weightedNormSq ((k : ℝ) + 1) (k + 1) (u n - u N0).1 < ε / 3 := by
    have a := (h1 (u n - u N0)).2
    have b := hN0 n (le_of_max_le_left hn) N0 le_rfl
    rw [lt_div_iff₀ (by positivity)] at b
    nlinarith [innerProductScale_inner_self_nonneg s (k + 1) (u n - u N0)]
  have hp3 : 2 * (Tg / R ^ 2) < ε / 3 := by
    have h2 : 6 * Tg / ε < R := hj.trans (by rw [hRdef]; linarith)
    rw [div_lt_iff₀ hε] at h2
    have h3 : R * ε ≤ R ^ 2 * ε := mul_le_mul_of_nonneg_right (by nlinarith) hε.le
    have hX : Tg / R ^ 2 * R ^ 2 = Tg := div_mul_cancel₀ _ (by positivity)
    have h4 : 2 * (Tg / R ^ 2) * R ^ 2 < ε / 3 * R ^ 2 := by
      rw [mul_assoc, hX]
      nlinarith
    exact lt_of_mul_lt_mul_right h4 (sq_nonneg R)
  have hw0 : 0 ≤ weightedNormSq ((k : ℝ) + 1) (k + 1) (u n).1 := integral_nonneg fun z => weightedNormIntegrand_nonneg _ _ _ z
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hw0]
  have : weightedNormSq ((k : ℝ) + 1) (k + 1) (u n).1 ≤ M * (∫ z in weightSublevelSet R, scaledJetNormSq (k + 1) (u n).1 z) +
      (2 * weightedNormSq ((k : ℝ) + 1) (k + 1) (u n - u N0).1 + 2 * (Tg / R ^ 2)) := hsp
  linarith
end
end CompactEmbedding
open CompactEmbedding

theorem standardScaleCompactInjective_holds [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] [Fact ScaledDerivBoundedCalculus] [Fact LocalCompactEmbeddingAndLimits] : StandardScaleCompactInjective := by
  intro W _ _ _ σ s hs
  exact ⟨hasCompactEmbedding_of_isStandardScale hs, inj hs⟩

instance instFactStandardScaleCompactInjective
    [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] [Fact ScaledDerivBoundedCalculus] [Fact LocalCompactEmbeddingAndLimits] : Fact StandardScaleCompactInjective := ⟨standardScaleCompactInjective_holds⟩
end MonopoleEquations
