import Mathlib
open scoped ContDiff Topology
open Set Filter
noncomputable section
namespace MonopoleEquations.LinearizationErrorBounds

theorem sum_partSize_eq {n : ℕ} (c : OrderedFinpartition n) : ∑ i, c.partSize i = n := by
  have h := Fintype.card_congr c.equivSigma
  simpa [Fintype.card_sigma] using h

theorem prod_one_add_le_two_pow_card_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → ℕ) (y : ι → ℝ) (T : ℝ)
    (hs : ∑ i, s i ≤ 8) (hy0 : ∀ i, 0 ≤ y i) (hy1 : ∀ i, s i ≤ 4 → y i ≤ 1) (hyT : ∀ i, y i ≤ T)
    (hT : 0 ≤ T) : ∏ i, (1 + y i) ≤ 2 ^ Fintype.card ι * (1 + T) := by
  by_cases h : ∃ j, 4 < s j
  · obtain ⟨j, hj⟩ := h
    have hsmall : ∀ i ∈ Finset.univ.erase j, s i ≤ 4 := by
      intro i hi
      have hij : i ≠ j := Finset.ne_of_mem_erase hi
      by_contra hc
      have : s i + s j ≤ ∑ k, s k := by
        rw [← Finset.sum_pair hij]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
      omega
    rw [← Finset.mul_prod_erase Finset.univ (fun i => 1 + y i) (Finset.mem_univ j)]
    have h1 : ∏ i ∈ Finset.univ.erase j, (1 + y i) ≤ ∏ i ∈ Finset.univ.erase j, (2 : ℝ) :=
      Finset.prod_le_prod (fun i _ => by linarith [hy0 i]) (fun i hi => by linarith [hy1 i (hsmall i hi)])
    have h2 : ∏ i ∈ Finset.univ.erase j, (2 : ℝ) ≤ 2 ^ Fintype.card ι := by
      rw [Finset.prod_const]
      exact pow_le_pow_right₀ (by norm_num) (Finset.card_le_univ _)
    have h3 : 0 ≤ ∏ i ∈ Finset.univ.erase j, (1 + y i) :=
      Finset.prod_nonneg (fun i _ => by linarith [hy0 i])
    calc (1 + y j) * ∏ i ∈ Finset.univ.erase j, (1 + y i)
        ≤ (1 + T) * 2 ^ Fintype.card ι :=
          mul_le_mul (by linarith [hyT j]) (h1.trans h2) h3 (by linarith)
      _ = _ := mul_comm _ _
  · push Not at h
    have h1 : ∏ i, (1 + y i) ≤ ∏ _i : ι, (2 : ℝ) :=
      Finset.prod_le_prod (fun i _ => by linarith [hy0 i]) (fun i _ => by linarith [hy1 i (h i)])
    rw [Finset.prod_const, Finset.card_univ] at h1
    have : (0:ℝ) ≤ 2 ^ Fintype.card ι := by positivity
    nlinarith

theorem norm_iteratedFDeriv_comp_le_card_orderedFinpartition {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z] {U : Set X} {V : Set Y}
    (hU : IsOpen U) (hV : IsOpen V) {f : X → Y} {g : Y → Z} (hf : ContDiffOn ℝ ∞ f U)
    (hg : ContDiffOn ℝ ∞ g V) (hmaps : MapsTo f U V) {x : X} (hx : x ∈ U) {n : ℕ} (hn : n ≤ 8)
    {A B T : ℝ} (y : ℕ → ℝ)
    (hA : ∀ k ≤ n, ‖iteratedFDeriv ℝ k g (f x)‖ ≤ A)
    (hB : ∀ s, 1 ≤ s → s ≤ n → ‖iteratedFDeriv ℝ s f x‖ ≤ B * (1 + y s))
    (hy0 : ∀ s, 0 ≤ y s) (hy1 : ∀ s, s ≤ 4 → y s ≤ 1) (hyT : ∀ s ≤ n, y s ≤ T) (hT : 0 ≤ T)
    (hB1 : 1 ≤ B) :
    ‖iteratedFDeriv ℝ n (g ∘ f) x‖ ≤
      Fintype.card (OrderedFinpartition n) * (A * ((2 * B) ^ n * (1 + T))) := by
  have hgT := hg.ftaylorSeriesWithin hV.uniqueDiffOn
  have hfT := hf.ftaylorSeriesWithin hU.uniqueDiffOn
  have hc := hgT.comp hfT hmaps
  have e1 : iteratedFDeriv ℝ n (g ∘ f) x =
      (ftaylorSeriesWithin ℝ g V (f x)).taylorComp (ftaylorSeriesWithin ℝ f U x) n := by
    rw [← iteratedFDerivWithin_of_isOpen n hU hx]
    exact (hc.eq_iteratedFDerivWithin_of_uniqueDiffOn (by exact_mod_cast le_top)
      hU.uniqueDiffOn hx).symm
  have eg : ∀ k, ftaylorSeriesWithin ℝ g V (f x) k = iteratedFDeriv ℝ k g (f x) := fun k =>
    iteratedFDerivWithin_of_isOpen k hV (hmaps hx)
  have ef : ∀ k, ftaylorSeriesWithin ℝ f U x k = iteratedFDeriv ℝ k f x := fun k =>
    iteratedFDerivWithin_of_isOpen k hU hx
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 (Nat.zero_le _))
  have bound : ∀ c : OrderedFinpartition n,
      ‖(ftaylorSeriesWithin ℝ g V (f x)).compAlongOrderedFinpartition (ftaylorSeriesWithin ℝ f U x) c‖
        ≤ A * ((2 * B) ^ n * (1 + T)) := by
    intro c
    unfold FormalMultilinearSeries.compAlongOrderedFinpartition
    refine (c.norm_compAlongOrderedFinpartition_le _ _).trans ?_
    have hq : ‖ftaylorSeriesWithin ℝ g V (f x) c.length‖ ≤ A := by
      rw [eg]; exact hA _ c.length_le
    have hsz : ∀ i, c.partSize i ≤ n := fun i => by
      have := Finset.single_le_sum (f := fun j => c.partSize j) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
      rw [sum_partSize_eq] at this; exact this
    have hp : ∏ i, ‖ftaylorSeriesWithin ℝ f U x (c.partSize i)‖ ≤
        ∏ i, (B * (1 + y (c.partSize i))) := by
      refine Finset.prod_le_prod (fun i _ => norm_nonneg _) (fun i _ => ?_)
      rw [ef]
      exact hB _ (c.partSize_pos i) (hsz i)
    have hpb := prod_one_add_le_two_pow_card_mul (fun i => c.partSize i) (fun i => y (c.partSize i)) T
      (by rw [sum_partSize_eq]; exact hn) (fun i => hy0 _) (fun i h => hy1 _ h) (fun i => hyT _ (hsz i)) hT
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hp
    rw [Fintype.card_fin] at hpb
    have hlen : (2 * B) ^ c.length ≤ (2 * B) ^ n := pow_le_pow_right₀ (by linarith) c.length_le
    have hB0 : 0 ≤ B ^ c.length := pow_nonneg (by linarith) _
    have key : ∏ i, ‖ftaylorSeriesWithin ℝ f U x (c.partSize i)‖ ≤ (2 * B) ^ n * (1 + T) := by
      calc _ ≤ B ^ c.length * ∏ i, (1 + y (c.partSize i)) := hp
        _ ≤ B ^ c.length * (2 ^ c.length * (1 + T)) := mul_le_mul_of_nonneg_left hpb hB0
        _ = (2 * B) ^ c.length * (1 + T) := by rw [mul_pow]; ring
        _ ≤ (2 * B) ^ n * (1 + T) := mul_le_mul_of_nonneg_right hlen (by linarith)
    exact mul_le_mul hq key (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) hA0
  rw [e1]
  unfold FormalMultilinearSeries.taylorComp
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun c _ => bound c).trans (le_of_eq ?_))
  simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end MonopoleEquations.LinearizationErrorBounds
