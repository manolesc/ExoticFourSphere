import MonopoleEquations.ThinTubeGluing.EllipticApproximationSequence
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set Metric
noncomputable section
namespace MonopoleEquations
namespace MollifierEllipticRegularity
open JetNormCompactness

variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']

theorem tendsto_integralJetNormSq_zero_of_bdd_succ (k : ℕ) : ∀ {K K' : Set RealFourSpace}, CompactNesting K K' univ → ∀ (d : ℕ → RealFourSpace → W) (C : ℝ),
    (∀ n, ContDiff ℝ ∞ (d n)) → (∀ n, integralJetNormSq K' (k + 1) (d n) ≤ C) →
    Tendsto (fun n => integralJetNormSq K' 0 (d n)) atTop (𝓝 0) → Tendsto (fun n => integralJetNormSq K k (d n)) atTop (𝓝 0) := by
  induction k with
  | zero =>
    intro K K' N d C hd _ ht
    exact squeeze_zero (fun n => integralJetNormSq_nonneg _ _ _)
      (fun n => integralJetNormSq_mono_set N.isCompact_outer (N.subset_interior.trans interior_subset) (hd n) 0) ht
  | succ k ih =>
    intro K K' N d C hd hC ht
    obtain ⟨L, hL⟩ := exists_compactNesting N.isCompact_inner isOpen_interior N.subset_interior
    have N1 : CompactNesting K L univ := ⟨N.isCompact_inner, hL.isCompact_outer, isOpen_univ, hL.subset_interior, subset_univ _⟩
    have N2 : CompactNesting L K' univ := ⟨hL.isCompact_outer, N.isCompact_outer, isOpen_univ, hL.subset_open, subset_univ _⟩
    have t := ih N2 d C hd (fun n => (integralJetNormSq_mono_order N.isCompact_outer (hd n) (by omega)).trans (hC n)) ht
    refine tendsto_of_subseq_tendsto fun ns hns => ?_
    obtain ⟨φ, hφ, hc⟩ := flatCompactJetEmbedding_of_estimates W L K' univ (k + 1) (fun n => d (ns n)) C N2
      (fun n => (hd _).contDiffOn) (fun n => hC _)
    exact ⟨φ, flatJetIntegralClosable W K L univ k (fun n => d (ns (φ n))) N1 (fun n => (hd _).contDiffOn) hc
      (t.comp (hns.comp hφ.tendsto_atTop))⟩

theorem exists_compact_exhaustion {U : Set RealFourSpace} (hU : IsOpen U) : ∃ E : ℕ → Set RealFourSpace, (∀ j, IsCompact (E j)) ∧ (∀ j, E j ⊆ U) ∧
    Monotone E ∧ (∀ j, E j ⊆ interior (E (j + 1))) ∧ ∀ K, IsCompact K → K ⊆ U → ∃ j, K ⊆ E j := by
  have := hU.locallyCompactSpace
  let X := CompactExhaustion.choice U
  refine ⟨fun j => Subtype.val '' X j, fun j => (X.isCompact j).image continuous_subtype_val,
    fun j => by rintro _ ⟨x, -, rfl⟩; exact x.2, fun i j h => image_mono (X.subset h), fun j => ?_,
    fun K hK hKU => ?_⟩
  · exact (image_mono (X.subset_interior_succ j)).trans
      (hU.isOpenMap_subtype_val.image_interior_subset _)
  · have e : Subtype.val '' ((Subtype.val : U → RealFourSpace) ⁻¹' K) = K := by
      rw [Subtype.image_preimage_coe, inter_eq_right.2 hKU]
    obtain ⟨j, hj⟩ := X.exists_superset_of_isCompact (s := Subtype.val ⁻¹' K)
      (by rw [Subtype.isCompact_iff, e]; exact hK)
    exact ⟨j, e ▸ image_mono hj⟩

theorem exists_strictMono_diagonal_subseq (P : ℕ → (ℕ → ℕ) → Prop)
    (hex : ∀ j (ψ : ℕ → ℕ), StrictMono ψ → ∃ r : ℕ → ℕ, StrictMono r ∧ P j (ψ ∘ r))
    (hher : ∀ j (φ ψ τ : ℕ → ℕ), P j φ → Tendsto τ atTop atTop → (∀ᶠ n in atTop, ψ n = φ (τ n)) → P j ψ) :
    ∃ φ, StrictMono φ ∧ ∀ j, P j φ := by
  choose r hr hP using hex
  let s : ℕ → {ψ : ℕ → ℕ // StrictMono ψ} := fun n => Nat.rec ⟨id, strictMono_id⟩
    (fun j x => ⟨x.1 ∘ r j x.1 x.2, x.2.comp (hr j x.1 x.2)⟩) n
  have hs : ∀ n i, (s (n + 1)).1 i = (s n).1 (r n (s n).1 (s n).2 i) := fun n i => rfl
  have key : ∀ j n, j ≤ n → ∀ i, ∃ t, i ≤ t ∧ (s n).1 i = (s j).1 t := by
    intro j n h
    induction n, h using Nat.le_induction with
    | base => exact fun i => ⟨i, le_rfl, rfl⟩
    | succ n _ ih =>
      intro i
      obtain ⟨t, h1, h2⟩ := ih (r n (s n).1 (s n).2 i)
      exact ⟨t, ((hr _ _ _).id_le i).trans h1, by rw [hs, h2]⟩
  refine ⟨fun n => (s n).1 n, strictMono_nat_of_lt_succ fun n => ?_, fun j => ?_⟩
  · rw [hs]
    exact (s n).2 (Nat.lt_of_succ_le ((hr _ _ _).id_le (n + 1)))
  · have : ∀ n, ∃ t, n ≤ t ∧ (j + 1 ≤ n → (s n).1 n = (s (j + 1)).1 t) := by
      intro n
      by_cases h : j + 1 ≤ n
      · obtain ⟨t, h1, h2⟩ := key _ _ h n
        exact ⟨t, h1, fun _ => h2⟩
      · exact ⟨n, le_rfl, fun h' => absurd h' h⟩
    choose τ h1 h2 using this
    exact hher j (s (j + 1)).1 _ τ (hP j (s j).1 (s j).2) (tendsto_atTop_mono h1 tendsto_id)
      ((eventually_ge_atTop (j + 1)).mono h2)

variable {U : Set RealFourSpace} {a : RealFourSpace → (RealFourSpace →L[ℝ] W) →L[ℝ] W'} {b : RealFourSpace → W →L[ℝ] W'} {F : ℕ → RealFourSpace → W}

omit [FiniteDimensional ℝ W] [FiniteDimensional ℝ W'] in
theorem EllipticApproxSequence.comp_strictMono (S : EllipticApproxSequence U a b F) {φ : ℕ → ℕ} (hφ : StrictMono φ) : EllipticApproxSequence U a b (fun n => F (φ n)) :=
  ⟨S.isOpen, S.contDiffOn_principalCoeff, S.contDiffOn_lowerCoeff, S.interior_estimate, fun _ => S.contDiff _,
    fun K h1 h2 => (S.exists_bound_normSq K h1 h2).imp fun _ h _ => h _,
    fun K h1 h2 => (S.tendsto_firstOrderOp_zero K h1 h2).comp hφ.tendsto_atTop⟩

omit [FiniteDimensional ℝ W'] in
theorem EllipticApproxSequence.exists_subseq_jetNormDiffTendstoZero (S : EllipticApproxSequence U a b F) : ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ∀ K, IsCompact K → K ⊆ U → JetNormDiffTendstoZero K 0 (fun n => F (φ n)) := by
  obtain ⟨E, hc, hU, hm, hi, hK⟩ := exists_compact_exhaustion S.isOpen
  obtain ⟨φ, hφ, h⟩ := exists_strictMono_diagonal_subseq (fun j φ => JetNormDiffTendstoZero (E j) 0 (fun n => F (φ n))) (fun j ψ hψ => by
      obtain ⟨C, hC⟩ := S.exists_integralJetNormSq_one_le (hc (j + 1)) (hU _)
      obtain ⟨r, hr, h⟩ := flatCompactJetEmbedding_of_estimates W (E j) (E (j + 1)) univ 0 (fun n => F (ψ n)) C
        ⟨hc _, hc _, isOpen_univ, hi j, subset_univ _⟩ (fun n => (S.contDiff _).contDiffOn) (fun n => hC _)
      exact ⟨r, hr, jetNormDiffTendstoZero_iff.2 h⟩)
    (fun j φ ψ τ h hτ he p q hp hq => by
      refine (h (τ ∘ p) (τ ∘ q) (hτ.comp hp) (hτ.comp hq)).congr' ?_
      filter_upwards [hp.eventually he, hq.eventually he] with i h1 h2
      simp only [Function.comp, h1, h2])
  refine ⟨φ, hφ, fun K h1 h2 p q hp hq => ?_⟩
  obtain ⟨j, hj⟩ := hK K h1 h2
  exact squeeze_zero (fun n => integralJetNormSq_nonneg _ _ _)
    (fun n => integralJetNormSq_mono_set (hc j) hj ((S.contDiff _).sub (S.contDiff _)) 0) (h j p q hp hq)

theorem exists_forall_le_of_eventually_le {u : ℕ → ℝ} {C : ℝ} (h : ∀ᶠ n in atTop, u n ≤ C) : ∃ C', ∀ n, u n ≤ C' := by
  obtain ⟨C', h'⟩ := (isBoundedUnder_of_eventually_le h).bddAbove_range
  exact ⟨C', fun n => h' ⟨n, rfl⟩⟩

theorem tendsto_integralJetNormSq_sub_trans {K : Set RealFourSpace} (hK : IsCompact K) {f g h : ℕ → RealFourSpace → W} (hf : ∀ n, ContDiff ℝ ∞ (f n))
    (hg : ∀ n, ContDiff ℝ ∞ (g n)) (hh : ∀ n, ContDiff ℝ ∞ (h n))
    (t1 : Tendsto (fun n => integralJetNormSq K 0 (f n - g n)) atTop (𝓝 0))
    (t2 : Tendsto (fun n => integralJetNormSq K 0 (g n - h n)) atTop (𝓝 0)) :
    Tendsto (fun n => integralJetNormSq K 0 (f n - h n)) atTop (𝓝 0) := by
  have := (t1.const_mul 2).add (t2.const_mul 2)
  simp only [mul_zero, add_zero] at this
  exact squeeze_zero (fun n => integralJetNormSq_nonneg _ _ _) (fun n => integralJetNormSq_sub_le_sub_add_sub hK 0 (hf n) (hg n) (hh n)) this

theorem EllipticApproxSequence.exists_contDiff_bounded_approx (S : EllipticApproxSequence U a b F) (hC : ∀ K, IsCompact K → K ⊆ U → JetNormDiffTendstoZero K 0 F) :
    ∃ G : ℕ → RealFourSpace → W, (∀ n, ContDiff ℝ ∞ (G n)) ∧ ∀ K, IsCompact K → K ⊆ U →
      (∀ k, ∃ C, ∀ n, integralJetNormSq K k (G n) ≤ C) ∧ Tendsto (fun n => integralJetNormSq K 0 (G n - F n)) atTop (𝓝 0) := by
  obtain ⟨E, hc, hU, hm, hi, hK⟩ := exists_compact_exhaustion S.isOpen
  choose H B hH hB ht using fun j => S.hasBoundedApproximants_of_jetNormDiffTendstoZero hC j (E (j + 1)) (hc _) (hU _)
  have t1 : ∀ l j, l ≤ j → Tendsto (fun n => integralJetNormSq (E l) l (H j n - H l n)) atTop (𝓝 0) := by
    intro l j h
    have hs : E (l + 1) ⊆ E (j + 1) := hm (by omega)
    refine tendsto_integralJetNormSq_zero_of_bdd_succ l ⟨hc _, hc (l + 1), isOpen_univ, hi l, subset_univ _⟩ _ (2 * B j + 2 * B l)
      (fun n => (hH _ _).sub (hH _ _)) (fun n => ?_) ?_
    · have e1 := integralJetNormSq_sub_le (hc (l + 1)) (l + 1) (hH j n) (hH l n)
      have e2 := integralJetNormSq_mono_set (hc _) hs (hH j n) (l + 1)
      have e3 := integralJetNormSq_mono_order (hc (j + 1)) (hH j n) (show l + 1 ≤ j + 1 by omega)
      linarith [hB j n, hB l n]
    · refine tendsto_integralJetNormSq_sub_trans (hc _) (hH j) S.contDiff (hH l) ?_ ?_
      · exact squeeze_zero (fun n => integralJetNormSq_nonneg _ _ _)
          (fun n => integralJetNormSq_mono_set (hc _) hs ((hH _ _).sub (S.contDiff _)) 0) (ht j)
      · simpa only [integralJetNormSq_sub_comm _ _ (F _)] using ht l
  have hn : ∀ j : ℕ, ∃ n, j ≤ n ∧ integralJetNormSq (E (j + 1)) 0 (H j n - F n) < 1 / ((j : ℝ) + 1) ∧
      ∀ l ∈ Finset.range (j + 1), integralJetNormSq (E l) l (H j n - H l n) < 1 := by
    intro j
    refine ((eventually_ge_atTop j).and (((ht j).eventually (gt_mem_nhds (by positivity))).and
      ((eventually_all_finset _).2 fun l hl => ?_))).exists
    exact (t1 l j (by simpa [Nat.lt_succ_iff] using hl)).eventually (gt_mem_nhds one_pos)
  choose ν h1 h2 h3 using hn
  have tν : Tendsto ν atTop atTop := tendsto_atTop_mono h1 tendsto_id
  refine ⟨fun j => H j (ν j), fun j => hH _ _, fun K cK sK => ?_⟩
  obtain ⟨i, hi'⟩ := hK K cK sK
  refine ⟨fun k => ?_, ?_⟩
  · set l := max i k
    refine exists_forall_le_of_eventually_le (C := 2 + 2 * B l) ?_
    filter_upwards [eventually_ge_atTop l] with j hj
    have e1 := integralJetNormSq_mono_set (hc l) (hi'.trans (hm (le_max_left i k))) (hH j (ν j)) k
    have e2 := integralJetNormSq_mono_order (hc l) (hH j (ν j)) (le_max_right i k)
    have e3 := integralJetNormSq_add_le (hc l) l (f := H j (ν j) - H l (ν j)) ((hH _ _).sub (hH _ _)) (hH l (ν j))
    rw [sub_add_cancel] at e3
    have e4 := h3 j l (Finset.mem_range.2 (by omega))
    have e5 := integralJetNormSq_mono_order (hc l) (hH l (ν j)) (Nat.le_succ l)
    have e6 := integralJetNormSq_mono_set (hc (l + 1)) (hm (Nat.le_succ l)) (hH l (ν j)) (l + 1)
    linarith [hB l (ν j)]
  · refine tendsto_integralJetNormSq_sub_trans cK (fun j => hH _ _) (fun j => S.contDiff (ν j)) S.contDiff ?_ (hC K cK sK ν id tν tendsto_id)
    refine squeeze_zero' (Eventually.of_forall fun n => integralJetNormSq_nonneg _ _ _) ?_
      tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [eventually_ge_atTop i] with j hj
    exact (integralJetNormSq_mono_set (hc (j + 1)) (hi'.trans (hm (by omega))) ((hH _ _).sub (S.contDiff _)) 0).trans
      (h2 j).le

theorem EllipticApproxSequence.exists_contDiffOn_limit (S : EllipticApproxSequence U a b F) (hC : ∀ K, IsCompact K → K ⊆ U → JetNormDiffTendstoZero K 0 F) :
    ∃ g : RealFourSpace → W, ContDiffOn ℝ ∞ g U ∧
      ∀ K, IsCompact K → K ⊆ U → Tendsto (fun n => integralJetNormSq K 0 (F n - g)) atTop (𝓝 0) := by
  obtain ⟨G, hG, H⟩ := S.exists_contDiff_bounded_approx hC
  have c1 : ∀ K k, IsCompact K → K ⊆ U → JetNormDiffTendstoZero K k G := by
    intro K k cK sK p q hp hq
    obtain ⟨L, N⟩ := exists_compactNesting cK S.isOpen sK
    obtain ⟨hb, ht⟩ := H L N.isCompact_outer N.subset_open
    obtain ⟨C, hb⟩ := hb (k + 1)
    refine tendsto_integralJetNormSq_zero_of_bdd_succ k ⟨cK, N.isCompact_outer, isOpen_univ, N.subset_interior, subset_univ _⟩ _ (2 * C + 2 * C)
      (fun n => (hG _).sub (hG _)) (fun n => ?_) ?_
    · linarith [integralJetNormSq_sub_le N.isCompact_outer (k + 1) (hG (p n)) (hG (q n)), hb (p n), hb (q n)]
    · refine tendsto_integralJetNormSq_sub_trans N.isCompact_outer (fun _ => hG _) (fun n => S.contDiff (p n)) (fun _ => hG _) (ht.comp hp) ?_
      refine tendsto_integralJetNormSq_sub_trans N.isCompact_outer (fun _ => S.contDiff _) (fun n => S.contDiff (q n)) (fun _ => hG _)
        (hC L N.isCompact_outer N.subset_open p q hp hq) ?_
      simpa only [integralJetNormSq_sub_comm _ _ (F _), Function.comp_def] using ht.comp hq
  obtain ⟨g, hg, hl⟩ := smoothFunctionsComplete W U G S.isOpen (fun n => (hG n).contDiffOn) (by
    intro K k cK sK ε hε
    obtain ⟨L, N⟩ := exists_compactNesting cK S.isOpen sK
    obtain ⟨C, h⟩ := flatPointwiseJetBound W K L U k N
    have hp : 0 < max C 0 + 1 := by positivity
    obtain ⟨M, hM⟩ := jetNormDiffTendstoZero_iff.1 (c1 L (k + 4) N.isCompact_outer N.subset_open) (ε / (max C 0 + 1)) (by positivity)
    refine ⟨M, fun m hm n hn x hx => ?_⟩
    have e1 := FirstOrderOperatorEstimate.le_max_zero_mul_of_le_mul (h _ ((hG m).sub (hG n)).contDiffOn x hx) (integralJetNormSq_nonneg _ _ _)
    have e2 := (lt_div_iff₀ hp).1 (hM m hm n hn)
    have e3 := integralJetNormSq_nonneg L (k + 4) (G m - G n)
    change jetNormSq k (G m - G n) x ≤ max C 0 * integralJetNormSq L (k + 4) (G m - G n) at e1
    nlinarith)
  refine ⟨g, hg, fun K cK sK => ?_⟩
  obtain ⟨g', hg', -, he⟩ := exists_contDiff_hasCompactSupport_eventuallyEq cK S.isOpen sK hg
  have e : ∀ u : RealFourSpace → W, integralJetNormSq K 0 (u - g) = integralJetNormSq K 0 (u - g') := fun u =>
    integralJetNormSq_congr cK fun y hy => EventuallyEq.rfl.sub (he y hy).symm
  simp only [e]
  refine tendsto_integralJetNormSq_sub_trans cK S.contDiff hG (fun _ => hg') ?_ ?_
  · simpa only [integralJetNormSq_sub_comm _ _ (F _)] using (H K cK sK).2
  · simp only [← e]
    refine tendsto_order.2 ⟨fun c hc => Eventually.of_forall fun i => hc.trans_le (integralJetNormSq_nonneg _ _ _),
      fun ε hε => ?_⟩
    have hv : 0 ≤ volume.real K := measureReal_nonneg
    obtain ⟨N, hN⟩ := hl K 0 cK sK (ε / (volume.real K + 1)) (by positivity)
    filter_upwards [eventually_ge_atTop N] with n hn
    have := FirstOrderOperatorEstimate.setIntegral_mono_of_nonneg cK (fun x _ => jetNormSq_nonneg 0 (G n - g) x)
      (integrableOn_const (C := ε / (volume.real K + 1)) cK.measure_lt_top.ne)
      (fun x hx => (hN n hn x hx).le)
    rw [setIntegral_const, smul_eq_mul] at this
    refine this.trans_lt ?_
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith

end MollifierEllipticRegularity
end MonopoleEquations
