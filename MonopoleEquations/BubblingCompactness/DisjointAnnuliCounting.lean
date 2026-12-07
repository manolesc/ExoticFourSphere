import MonopoleEquations.BubblingCompactness.GaugeConvergenceStatements
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace DisjointAnnuliCounting

theorem card_mul_le_integral_of_pairwiseDisjoint {κ : Type} (T : Finset κ) (A : κ → Set RealFourSpace) (S : Set RealFourSpace) (u : RealFourSpace → ℝ) (ε : ℝ)
    (hA : ∀ k ∈ T, MeasurableSet (A k)) (hd : Set.Pairwise (↑T) (Function.onFun Disjoint A))
    (hS : MeasurableSet S) (hu : IntegrableOn u S) (h0 : ∀ y ∈ S, 0 ≤ u y)
    (h : ∀ k ∈ T, ε < ∫ y in A k ∩ S, u y) : (T.card : ℝ) * ε ≤ ∫ y in S, u y := by
  have hU : ∫ y in ⋃ k ∈ T, (A k ∩ S), u y = ∑ k ∈ T, ∫ y in A k ∩ S, u y :=
    integral_biUnion_finset T (fun k hk => (hA k hk).inter hS)
      (fun i hi j hj hij => (hd hi hj hij).mono inter_subset_left inter_subset_left)
      (fun k _ => hu.mono_set inter_subset_right)
  have hle : ∫ y in ⋃ k ∈ T, (A k ∩ S), u y ≤ ∫ y in S, u y := by
    refine setIntegral_mono_set hu ?_ (LE.le.eventuallyLE ?_)
    · exact (ae_restrict_iff' hS).2 (Eventually.of_forall h0)
    · exact iUnion₂_subset fun k _ => inter_subset_right
  have hs : ∑ _k ∈ T, ε ≤ ∑ k ∈ T, ∫ y in A k ∩ S, u y :=
    Finset.sum_le_sum fun k hk => (h k hk).le
  simp only [Finset.sum_const, nsmul_eq_mul] at hs
  linarith

theorem card_mul_le_of_eventually_integral_le {ι κ : Type} (l : Filter ι) [l.NeBot] (u : ι → RealFourSpace → ℝ) (S : ι → Set RealFourSpace)
    (E ε : ℝ) (H : ∀ᶠ n in l, MeasurableSet (S n) ∧ IntegrableOn (u n) (S n) ∧
      (∀ y ∈ S n, 0 ≤ u n y) ∧ (∫ y in S n, u n y) ≤ E)
    (T : Finset κ) (A : ι → κ → Set RealFourSpace)
    (hA : ∀ᶠ n in l, (∀ k ∈ T, MeasurableSet (A n k)) ∧
      Set.Pairwise (↑T) (Function.onFun Disjoint (A n)))
    (hP : ∀ k ∈ T, ∀ᶠ n in l, ε < ∫ y in A n k ∩ S n, u n y) : (T.card : ℝ) * ε ≤ E := by
  obtain ⟨n, ⟨hS, hu, h0, hE⟩, ⟨hm, hd⟩, hp⟩ :=
    (H.and (hA.and ((eventually_all_finset T).2 hP))).exists
  exact (card_mul_le_integral_of_pairwiseDisjoint T (A n) (S n) (u n) ε hm hd hS hu h0 hp).trans hE

theorem measurableSet_annulus (p : RealFourSpace) (a b : ℝ) : MeasurableSet (annulus p a b) :=
  measurableSet_ball.diff measurableSet_closedBall

theorem disjoint_annulus_of_le (p : RealFourSpace) {a b a' b' : ℝ} (h : b ≤ a') : Disjoint (annulus p a b) (annulus p a' b') := by
  rw [Set.disjoint_left]
  rintro x ⟨h1, -⟩ ⟨-, h2⟩
  exact h2 (mem_closedBall.2 ((mem_ball.1 h1).le.trans h))

theorem annulus_eq_empty_of_le (p : RealFourSpace) {a b : ℝ} (h : b ≤ a) : annulus p a b = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro x ⟨h1, h2⟩
  exact h2 (mem_closedBall.2 ((mem_ball.1 h1).le.trans h))

variable {ι : Type} (l : Ultrafilter ι) (u : ι → RealFourSpace → ℝ) (z : ι → RealFourSpace) (c : ι → ℝ)
  (S : ι → Set RealFourSpace) (E ε : ℝ)

theorem lt_of_eventually_lt_integral_annulus (hε : 0 < ε) (hc : ∀ᶠ n in (l : Filter ι), 0 < c n) {a b : ℝ}
    (h : ∀ᶠ n in (l : Filter ι), ε < ∫ y in annulus (z n) (a * c n) (b * c n) ∩ S n, u n y) :
    a < b := by
  by_contra hab
  obtain ⟨n, hn, h1⟩ := (hc.and h).exists
  rw [annulus_eq_empty_of_le _ (mul_le_mul_of_nonneg_right (not_lt.1 hab) hn.le)] at h1
  simp only [empty_inter, Measure.restrict_empty, integral_zero_measure] at h1
  linarith

theorem false_of_disjoint_annuli_lt_integral (hε : 0 < ε) (hc : ∀ᶠ n in (l : Filter ι), 0 < c n)
    (H : ∀ᶠ n in (l : Filter ι), MeasurableSet (S n) ∧ IntegrableOn (u n) (S n) ∧
      (∀ y ∈ S n, 0 ≤ u n y) ∧ (∫ y in S n, u n y) ≤ E)
    (a b : ℕ → ℝ) (hd : ∀ i j, i ≠ j → b i ≤ a j ∨ b j ≤ a i)
    (hP : ∀ k, ∀ᶠ n in (l : Filter ι),
      ε < ∫ y in annulus (z n) (a k * c n) (b k * c n) ∩ S n, u n y) : False := by
  obtain ⟨N, hN⟩ := exists_nat_gt (E / ε)
  have := card_mul_le_of_eventually_integral_le (l : Filter ι) u S E ε H (Finset.range N)
    (fun n k => annulus (z n) (a k * c n) (b k * c n)) ?_ (fun k _ => hP k)
  · rw [Finset.card_range] at this
    rw [div_lt_iff₀ hε] at hN
    linarith
  · filter_upwards [hc] with n hn
    refine ⟨fun k _ => measurableSet_annulus _ _ _, fun i _ j _ hij => ?_⟩
    rcases hd i j hij with h | h
    · exact disjoint_annulus_of_le _ (mul_le_mul_of_nonneg_right h hn.le)
    · exact (disjoint_annulus_of_le _ (mul_le_mul_of_nonneg_right h hn.le)).symm

noncomputable def iterateFromOne (f : ℝ → ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => f (iterateFromOne f k)

theorem iterateFromOne_pos {f : ℝ → ℝ} (hf : ∀ b, 0 < b → 0 < f b) : ∀ k, 0 < iterateFromOne f k
  | 0 => one_pos
  | k + 1 => hf _ (iterateFromOne_pos hf k)

end DisjointAnnuliCounting
open DisjointAnnuliCounting

theorem annulusIntegralSmall : AnnulusIntegralSmall := by
  intro ι l u z c S E H ε hε
  have hc : ∀ᶠ n in (l : Filter ι), 0 < c n := H.mono fun n h => h.1
  have H' : ∀ᶠ n in (l : Filter ι), MeasurableSet (S n) ∧ IntegrableOn (u n) (S n) ∧
      (∀ y ∈ S n, 0 ≤ u n y) ∧ (∫ y in S n, u n y) ≤ E := H.mono fun n h => h.2
  constructor
  · by_contra hne
    have hne' : ∀ b : ℝ, 0 < b → ∃ a : ℝ, 0 < a ∧ ∀ᶠ n in (l : Filter ι),
        ε < ∫ y in annulus (z n) (a * c n) (b * c n) ∩ S n, u n y := by
      intro b hb
      by_contra h
      refine hne ⟨b, hb, fun a ha => ?_⟩
      by_contra h2
      refine h ⟨a, ha, ?_⟩
      exact (Ultrafilter.eventually_not.2 h2).mono fun n hn => not_le.1 hn
    choose! f hf hP using hne'
    have hpos := iterateFromOne_pos hf
    have hlt : ∀ k, iterateFromOne f (k + 1) < iterateFromOne f k := fun k =>
      lt_of_eventually_lt_integral_annulus l u z c S ε hε hc (hP _ (hpos k))
    have hanti : Antitone (iterateFromOne f) := antitone_nat_of_succ_le fun k => (hlt k).le
    refine false_of_disjoint_annuli_lt_integral l u z c S E ε hε hc H' (fun k => iterateFromOne f (k + 1)) (iterateFromOne f) ?_
      (fun k => hP _ (hpos k))
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact Or.inr (hanti h)
    · exact Or.inl (hanti h)
  · by_contra hne
    have hne' : ∀ a : ℝ, 0 < a → ∃ b : ℝ, 0 < b ∧ ∀ᶠ n in (l : Filter ι),
        ε < ∫ y in annulus (z n) (a * c n) (b * c n) ∩ S n, u n y := by
      intro a ha
      by_contra h
      refine hne ⟨a, ha, fun b hb => ?_⟩
      by_contra h2
      refine h ⟨b, hb, ?_⟩
      exact (Ultrafilter.eventually_not.2 h2).mono fun n hn => not_le.1 hn
    choose! f hf hP using hne'
    have hpos := iterateFromOne_pos hf
    have hlt : ∀ k, iterateFromOne f k < iterateFromOne f (k + 1) := fun k =>
      lt_of_eventually_lt_integral_annulus l u z c S ε hε hc (hP _ (hpos k))
    have hmono : Monotone (iterateFromOne f) := monotone_nat_of_le_succ fun k => (hlt k).le
    refine false_of_disjoint_annuli_lt_integral l u z c S E ε hε hc H' (iterateFromOne f) (fun k => iterateFromOne f (k + 1)) ?_
      (fun k => hP _ (hpos k))
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact Or.inl (hmono h)
    · exact Or.inr (hmono h)

instance instFactTailSmall : Fact AnnulusIntegralSmall := ⟨annulusIntegralSmall⟩

theorem concentrationSetFinite : ConcentrationSetFinite := by
  intro ι l u S E ε hε H
  by_contra hinf
  have hinf' : Set.Infinite {x | ∀ ρ > 0, ∀ᶠ n in (l : Filter ι),
      ε < ∫ y in ball x ρ ∩ S n, u n y} := hinf
  obtain ⟨N, hN⟩ := exists_nat_gt (E / ε)
  obtain ⟨T, hTs, hTc⟩ := hinf'.exists_subset_card_eq N
  obtain ⟨U, hU, hdis⟩ := T.finite_toSet.t2_separation
  have hρ : ∀ x : RealFourSpace, ∃ ρ > 0, ball x ρ ⊆ U x := fun x =>
    Metric.isOpen_iff.1 (hU x).2 x (hU x).1
  choose ρ hρ0 hρU using hρ
  have := DisjointAnnuliCounting.card_mul_le_of_eventually_integral_le (l : Filter ι) u S E ε H T (fun _ x => ball x (ρ x)) ?_
    (fun x hx => hTs hx (ρ x) (hρ0 x))
  · rw [hTc] at this
    rw [div_lt_iff₀ hε] at hN
    linarith
  · refine Eventually.of_forall fun _ => ⟨fun _ _ => measurableSet_ball, ?_⟩
    intro i hi j hj hij
    exact (hdis hi hj hij).mono (hρU i) (hρU j)

instance instFactConcentrationFinite : Fact ConcentrationSetFinite := ⟨concentrationSetFinite⟩

end MonopoleEquations
