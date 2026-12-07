import MonopoleEquations.CuspNeckDensities.LatticeBumpSum
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex
noncomputable section
namespace MonopoleEquations.LatticeLogPoleBumps
open MonopoleEquations MonopoleEquations.SurfaceDegenerationHypotheses

lemma exists_pos_le_of_isCompact_of_pos {X : Type} [TopologicalSpace X] {K : Set X} (hK : IsCompact K) {f : X → ℝ}
    (hf : Continuous f) (hp : ∀ q ∈ K, 0 < f q) : ∃ ε > 0, ∀ q ∈ K, ε ≤ f q := by
  rcases K.eq_empty_or_nonempty with h | hne
  · exact ⟨1, one_pos, by simp [h]⟩
  · obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn hne hf.continuousOn
    exact ⟨f x, hp x hx, fun q hq => hmin hq⟩

lemma le_norm_latticePoint_mul_of_ne_zero {e₁ e₂ : ℂ} {m : ℤ × ℤ} {d E : ℝ} (hdle : d ≤ |(e₂ * conj e₁).im|)
    (h1 : ‖e₁‖ ≤ E) (h2 : ‖e₂‖ ≤ E) (hm : m ≠ 0) : d ≤ ‖latticePoint e₁ e₂ m‖ * E := by
  have hc := abs_coord_latticePoint_le e₁ e₂ m
  have hD := abs_nonneg (e₂ * conj e₁).im
  have hL := norm_nonneg (latticePoint e₁ e₂ m)
  by_cases h0 : m.1 = 0
  · have h0' : m.2 ≠ 0 := fun h => hm (Prod.ext h0 h)
    have : (1 : ℝ) ≤ |(m.2 : ℝ)| := by
      have := Int.one_le_abs h0'; rw [← Int.cast_abs]; exact_mod_cast this
    calc d ≤ 1 * |(e₂ * conj e₁).im| := by linarith
      _ ≤ |(m.2 : ℝ)| * |(e₂ * conj e₁).im| := mul_le_mul_of_nonneg_right this hD
      _ ≤ ‖latticePoint e₁ e₂ m‖ * ‖e₁‖ := hc.1
      _ ≤ ‖latticePoint e₁ e₂ m‖ * E := mul_le_mul_of_nonneg_left h1 hL
  · have : (1 : ℝ) ≤ |(m.1 : ℝ)| := by
      have := Int.one_le_abs h0; rw [← Int.cast_abs]; exact_mod_cast this
    calc d ≤ 1 * |(e₂ * conj e₁).im| := by linarith
      _ ≤ |(m.1 : ℝ)| * |(e₂ * conj e₁).im| := mul_le_mul_of_nonneg_right this hD
      _ ≤ ‖latticePoint e₁ e₂ m‖ * ‖e₂‖ := hc.2
      _ ≤ ‖latticePoint e₁ e₂ m‖ * E := mul_le_mul_of_nonneg_left h2 hL

lemma latticePoint_zero (e₁ e₂ : ℂ) : latticePoint e₁ e₂ 0 = 0 := by simp [latticePoint]

theorem latticeBumpSumLogGrowthBound_holds : LatticeBumpSumLogGrowthBound := by
  intro ψ R hψ hR K hK hKp
  have dc : Continuous fun q : ℂ × ℂ × ℂ => |(q.2.1 * conj q.1).im| :=
    continuous_abs.comp (Complex.continuous_im.comp
      (continuous_snd.fst.mul (Complex.continuous_conj.comp continuous_fst)))
  obtain ⟨d₀, hd₀, hd⟩ := exists_pos_le_of_isCompact_of_pos hK dc fun q hq => abs_pos.mpr (hKp q hq).1
  obtain ⟨E₀, hE₀⟩ := hK.exists_bound_of_continuousOn (continuous_id (X := ℂ × ℂ × ℂ)).continuousOn
  set E := max E₀ 1
  have hE1 : 1 ≤ E := le_max_right _ _
  have b1 : ∀ q ∈ K, ‖q.1‖ ≤ E := fun q hq => ((norm_fst_le q).trans (hE₀ q hq)).trans (le_max_left _ _)
  have b2 : ∀ q ∈ K, ‖q.2.1‖ ≤ E := fun q hq =>
    (((norm_fst_le q.2).trans (norm_snd_le q)).trans (hE₀ q hq)).trans (le_max_left _ _)
  have b3 : ∀ q ∈ K, ‖q.2.2‖ ≤ E := fun q hq =>
    (((norm_snd_le q.2).trans (norm_snd_le q)).trans (hE₀ q hq)).trans (le_max_left _ _)
  obtain ⟨ε, hε, hεK⟩ : ∃ ε > 0, ∀ q ∈ K, ∀ m, ε ≤ ‖2 * q.2.2 - latticePoint q.1 q.2.1 m‖ := by
    set N := ⌈(2 * E + 1) * E / d₀⌉₊
    have hev : ∀ m ∈ squareBox N, ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ q ∈ K, e ≤ ‖2 * q.2.2 - latticePoint q.1 q.2.1 m‖ := by
      intro m _
      obtain ⟨η, hη, h⟩ := exists_pos_le_of_isCompact_of_pos hK (f := fun q : ℂ × ℂ × ℂ => ‖2 * q.2.2 - latticePoint q.1 q.2.1 m‖)
        (by unfold latticePoint; fun_prop) (fun q hq => norm_pos_iff.mpr (sub_ne_zero.mpr ((hKp q hq).2 m)))
      filter_upwards [Ioo_mem_nhdsGT hη] with e he q hq using he.2.le.trans (h q hq)
    obtain ⟨η, hηall, hηpos⟩ := (((eventually_all_finset _).mpr hev).and
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
    refine ⟨min η 1, lt_min hηpos one_pos, fun q hq m => ?_⟩
    by_cases hm : m ∈ squareBox N
    · exact (min_le_left _ _).trans (hηall m hm q hq)
    · have hL : (2 * E + 1) < ‖latticePoint q.1 q.2.1 m‖ := by
        by_contra hc; exact hm (mem_squareBox_of_norm_latticePoint_le hd₀ (hd q hq) (b1 q hq) (b2 q hq) (not_lt.mp hc))
      have : ‖latticePoint q.1 q.2.1 m‖ ≤ ‖2 * q.2.2 - latticePoint q.1 q.2.1 m‖ + ‖2 * q.2.2‖ := by
        calc ‖latticePoint q.1 q.2.1 m‖ = ‖2 * q.2.2 - (2 * q.2.2 - latticePoint q.1 q.2.1 m)‖ := by congr 1; ring
          _ ≤ _ := by rw [add_comm]; exact norm_sub_le _ _
      have h2p : ‖2 * q.2.2‖ ≤ 2 * E := by rw [norm_mul]; simp; linarith [b3 q hq]
      exact (min_le_right _ _).trans (by linarith)
  set δ := min 1 (min (d₀ / (2 * E)) (ε / 2))
  have hδ0 : 0 < δ := lt_min one_pos (lt_min (by positivity) (by linarith))
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδd : δ * (2 * E) ≤ d₀ := (le_div_iff₀ (by linarith)).mp ((min_le_right _ _).trans (min_le_left _ _))
  have hδε : δ ≤ ε / 2 := (min_le_right _ _).trans (min_le_right _ _)
  set M := R + 1 + 2 * E
  set B := squareBox ⌈M * E / d₀⌉₊
  set lam := max 0 (Real.log R - Real.log δ)
  have hlam : 0 ≤ lam := le_max_left _ _
  refine ⟨2 * B.card * lam + |Real.log R|, δ, hδ0, hδ1, fun q hq ζ hζ hζδ => ?_⟩
  have hζ' := norm_pos_iff.mpr hζ
  have t1 : ∀ m, m ≠ 0 → δ ≤ ‖ζ - latticePoint q.1 q.2.1 m‖ := by
    intro m hm
    have h := le_norm_latticePoint_mul_of_ne_zero (hd q hq) (b1 q hq) (b2 q hq) hm
    have h2 : 2 * δ ≤ ‖latticePoint q.1 q.2.1 m‖ := by nlinarith
    have : ‖latticePoint q.1 q.2.1 m‖ ≤ ‖ζ - latticePoint q.1 q.2.1 m‖ + ‖ζ‖ := by
      calc ‖latticePoint q.1 q.2.1 m‖ = ‖ζ - (ζ - latticePoint q.1 q.2.1 m)‖ := by congr 1; ring
        _ ≤ _ := by rw [add_comm]; exact norm_sub_le _ _
    linarith
  have t2 : ∀ m, δ ≤ ‖2 * q.2.2 + ζ - latticePoint q.1 q.2.1 m‖ := by
    intro m
    have h := hεK q hq m
    have : ‖2 * q.2.2 - latticePoint q.1 q.2.1 m‖ ≤ ‖2 * q.2.2 + ζ - latticePoint q.1 q.2.1 m‖ + ‖ζ‖ := by
      calc ‖2 * q.2.2 - latticePoint q.1 q.2.1 m‖ = ‖(2 * q.2.2 + ζ - latticePoint q.1 q.2.1 m) - ζ‖ := by congr 1; ring
        _ ≤ _ := norm_sub_le _ _
    linarith
  have e1 : ∀ m, q.2.2 + ζ - q.2.2 - latticePoint q.1 q.2.1 m = ζ - latticePoint q.1 q.2.1 m := fun m => by ring
  have e2 : ∀ m, q.2.2 + ζ + q.2.2 - latticePoint q.1 q.2.1 m = 2 * q.2.2 + ζ - latticePoint q.1 q.2.1 m := fun m => by ring
  refine ⟨⟨(hKp q hq).1, fun m => ⟨fun h => ?_, fun h => ?_⟩⟩, ?_⟩
  · have h0 : ζ - latticePoint q.1 q.2.1 m = 0 := by rw [← e1, h, sub_self]
    by_cases hm : m = 0
    · rw [hm, latticePoint_zero, sub_zero] at h0; exact hζ h0
    · have := t1 m hm; rw [h0, norm_zero] at this; linarith
  · have h0 : 2 * q.2.2 + ζ - latticePoint q.1 q.2.1 m = 0 := by rw [← e2, h, sub_self]
    have := t2 m; rw [h0, norm_zero] at this; linarith
  · have hz : ‖q.2.2 + ζ‖ ≤ E + 1 := (norm_add_le _ _).trans (by linarith [b3 q hq])
    have out : ∀ m ∉ B, R ≤ ‖q.2.2 + ζ - q.2.2 - latticePoint q.1 q.2.1 m‖ ∧
        R ≤ ‖q.2.2 + ζ + q.2.2 - latticePoint q.1 q.2.1 m‖ := by
      intro m hm
      have hL : M < ‖latticePoint q.1 q.2.1 m‖ := by
        by_contra hc; exact hm (mem_squareBox_of_norm_latticePoint_le hd₀ (hd q hq) (b1 q hq) (b2 q hq) (not_lt.mp hc))
      have hl := norm_le_norm_shift_add_norm_add_norm (q.2.2 + ζ) q.2.2 (latticePoint q.1 q.2.1 m)
      have := b3 q hq
      constructor <;> linarith [hl.1, hl.2]
    rw [latticeBumpSum_eq_finset_sum_of_le_norm hψ hR B B (fun m hm => (out m hm).1) (fun m hm => (out m hm).2)]
    have s1 : ∑ m ∈ B, logPoleBump ψ R (q.2.2 + ζ - q.2.2 - latticePoint q.1 q.2.1 m) ≤
        ∑ m ∈ B, (lam + if m = 0 then |Real.log R| - Real.log ‖ζ‖ else 0) := by
      refine Finset.sum_le_sum fun m _ => ?_
      rw [e1]
      by_cases hm : m = 0
      · rw [if_pos hm, hm, latticePoint_zero, sub_zero]
        have := logPoleBump_le_abs_log_sub_log_norm (R := R) hψ hζ (hζδ.trans hδ1); linarith
      · rw [if_neg hm, add_zero]; exact logPoleBump_le_of_le_norm hψ hδ0 (t1 m hm)
    have s2 : ∑ m ∈ B, logPoleBump ψ R (q.2.2 + ζ + q.2.2 - latticePoint q.1 q.2.1 m) ≤ ∑ m ∈ B, lam :=
      Finset.sum_le_sum fun m _ => by rw [e2]; exact logPoleBump_le_of_le_norm hψ hδ0 (t2 m)
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (zero_mem_squareBox _), Finset.sum_const,
      nsmul_eq_mul] at s1
    rw [Finset.sum_const, nsmul_eq_mul] at s2
    linarith

end MonopoleEquations.LatticeLogPoleBumps
