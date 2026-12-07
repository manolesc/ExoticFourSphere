import MonopoleEquations.ThinTubeGluing.DoubleMollifierCommutatorEstimates
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set Metric
noncomputable section
namespace MonopoleEquations
namespace MollifierEllipticRegularity
open JetNormCompactness

variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']

theorem contDiff_smul_of_contDiffOn_of_tsupport_subset {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {U : Set RealFourSpace} (hU : IsOpen U)
    {ψ : RealFourSpace → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hs : tsupport ψ ⊆ U) {a : RealFourSpace → A} (ha : ContDiffOn ℝ ∞ a U) :
    ContDiff ℝ ∞ (fun x => ψ x • a x) := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases hx : x ∈ U
  · exact hψ.contDiffAt.smul (ha.contDiffAt (hU.mem_nhds hx))
  · have h0 : ψ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 fun h => hx (hs h)
    refine (contDiffAt_const (c := (0 : A))).congr_of_eventuallyEq ?_
    filter_upwards [h0] with y hy
    simp [hy]

theorem exists_compactNesting {K U : Set RealFourSpace} (hK : IsCompact K) (hU : IsOpen U) (h : K ⊆ U) : ∃ K', CompactNesting K K' U := by
  obtain ⟨L, h1, h2, h3⟩ := exists_compact_between hK hU h
  exact ⟨L, hK, h1, hU, h2, h3⟩

theorem exists_contDiff_hasCompactSupport_eventuallyEq {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {K U : Set RealFourSpace} (hK : IsCompact K)
    (hU : IsOpen U) (h : K ⊆ U) {a : RealFourSpace → A} (ha : ContDiffOn ℝ ∞ a U) :
    ∃ a' : RealFourSpace → A, ContDiff ℝ ∞ a' ∧ HasCompactSupport a' ∧ ∀ x ∈ K, a' =ᶠ[𝓝 x] a := by
  obtain ⟨L, hN⟩ := exists_compactNesting hK hU h
  obtain ⟨χ, hχ, h1, hs⟩ := exists_smooth_cutoff_eventuallyEq_one hK hN.subset_interior hN.isCompact_outer.isClosed
  refine ⟨fun x => χ x • a x, contDiff_smul_of_contDiffOn_of_tsupport_subset hU hχ (hs.trans hN.subset_open) ha,
    HasCompactSupport.smul_right (hasCompactSupport_of_tsupport_subset hN.isCompact_outer hs), fun x hx => ?_⟩
  filter_upwards [h1 x hx] with y hy
  simp [hy]

variable {U : Set RealFourSpace} {a : RealFourSpace → (RealFourSpace →L[ℝ] W) →L[ℝ] W'} {b : RealFourSpace → W →L[ℝ] W'} {F : ℕ → RealFourSpace → W}

omit [FiniteDimensional ℝ W] [FiniteDimensional ℝ W'] in
theorem exists_compactSmoothCoefficients_firstOrderOp_eventuallyEq {K : Set RealFourSpace} (hK : IsCompact K) (hU : IsOpen U) (h : K ⊆ U) (ha : ContDiffOn ℝ ∞ a U)
    (hb : ContDiffOn ℝ ∞ b U) : ∃ a' b', CompactSmoothCoefficients a' b' ∧
      ∀ g : RealFourSpace → W, ∀ x ∈ K, firstOrderOp a' b' g =ᶠ[𝓝 x] firstOrderOp a b g := by
  obtain ⟨a', h1, h2, h3⟩ := exists_contDiff_hasCompactSupport_eventuallyEq hK hU h ha
  obtain ⟨b', k1, k2, k3⟩ := exists_contDiff_hasCompactSupport_eventuallyEq hK hU h hb
  refine ⟨a', b', ⟨h1, h2, k1, k2⟩, fun g x hx => ?_⟩
  filter_upwards [h3 x hx, k3 x hx] with y e1 e2
  simp [firstOrderOp, e1, e2]

structure EllipticApproxSequence (U : Set RealFourSpace) (a : RealFourSpace → (RealFourSpace →L[ℝ] W) →L[ℝ] W') (b : RealFourSpace → W →L[ℝ] W')
    (F : ℕ → RealFourSpace → W) : Prop where
  isOpen : IsOpen U
  contDiffOn_principalCoeff : ContDiffOn ℝ ∞ a U
  contDiffOn_lowerCoeff : ContDiffOn ℝ ∞ b U
  interior_estimate : ∀ K K' k, CompactNesting K K' U → ∃ C, 0 ≤ C ∧ ∀ g : RealFourSpace → W, ContDiff ℝ ∞ g →
    integralJetNormSq K (k + 1) g ≤ C * (integralJetNormSq K' k (firstOrderOp a b g) + integralJetNormSq K' k g)
  contDiff : ∀ n, ContDiff ℝ ∞ (F n)
  exists_bound_normSq : ∀ K, IsCompact K → K ⊆ U → ∃ C, ∀ n, integralJetNormSq K 0 (F n) ≤ C
  tendsto_firstOrderOp_zero : ∀ K, IsCompact K → K ⊆ U → Tendsto (fun n => integralJetNormSq K 0 (firstOrderOp a b (F n))) atTop (𝓝 0)

def JetNormDiffTendstoZero (K : Set RealFourSpace) (k : ℕ) (F : ℕ → RealFourSpace → W) : Prop := ∀ p q : ℕ → ℕ, Tendsto p atTop atTop →
  Tendsto q atTop atTop → Tendsto (fun i => integralJetNormSq K k (F (p i) - F (q i))) atTop (𝓝 0)

omit [FiniteDimensional ℝ W] in
theorem jetNormDiffTendstoZero_iff {K : Set RealFourSpace} {k : ℕ} : JetNormDiffTendstoZero K k F ↔
    ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, integralJetNormSq K k (F m - F n) < ε := by
  constructor
  · intro h ε hε
    by_contra hc
    push Not at hc
    choose p hp q hq hh using hc
    have := (h p q (tendsto_atTop_mono hp tendsto_id) (tendsto_atTop_mono hq tendsto_id)).eventually
      (gt_mem_nhds hε)
    obtain ⟨i, hi⟩ := this.exists
    exact absurd (hh i) (not_le.2 hi)
  · intro h p q hp hq
    refine tendsto_order.2 ⟨fun c hc => Eventually.of_forall fun i => hc.trans_le (integralJetNormSq_nonneg _ _ _),
      fun ε hε => ?_⟩
    obtain ⟨N, hN⟩ := h ε hε
    filter_upwards [hp.eventually_ge_atTop N, hq.eventually_ge_atTop N] with i h1 h2
    exact hN _ h1 _ h2

omit [FiniteDimensional ℝ W] [FiniteDimensional ℝ W'] in
theorem EllipticApproxSequence.exists_integralJetNormSq_one_le (S : EllipticApproxSequence U a b F) {K : Set RealFourSpace} (hK : IsCompact K) (h : K ⊆ U) :
    ∃ C, ∀ n, integralJetNormSq K 1 (F n) ≤ C := by
  obtain ⟨L, hN⟩ := exists_compactNesting hK S.isOpen h
  obtain ⟨C, h0, hC⟩ := S.interior_estimate K L 0 hN
  obtain ⟨C1, h1⟩ := S.exists_bound_normSq L hN.isCompact_outer hN.subset_open
  obtain ⟨C2, h2⟩ := (S.tendsto_firstOrderOp_zero L hN.isCompact_outer hN.subset_open).bddAbove_range
  refine ⟨C * (C2 + C1), fun n => (hC _ (S.contDiff n)).trans ?_⟩
  gcongr
  · exact h2 ⟨n, rfl⟩
  · exact h1 n

def HasBoundedApproximants (F : ℕ → RealFourSpace → W) (K : Set RealFourSpace) (k : ℕ) : Prop := ∃ (h : ℕ → RealFourSpace → W) (C : ℝ),
  (∀ n, ContDiff ℝ ∞ (h n)) ∧ (∀ n, integralJetNormSq K (k + 1) (h n) ≤ C) ∧
  Tendsto (fun n => integralJetNormSq K 0 (h n - F n)) atTop (𝓝 0)

theorem tendsto_inv_succ_sq_mul_zero (c : ℝ) : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2 * c) atTop (𝓝 0) := by
  have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2
  simpa using this.mul_const c

theorem EllipticApproxSequence.hasBoundedApproximants_of_jetNormDiffTendstoZero (S : EllipticApproxSequence U a b F) (hC : ∀ K, IsCompact K → K ⊆ U → JetNormDiffTendstoZero K 0 F) (k : ℕ) :
    ∀ K, IsCompact K → K ⊆ U → HasBoundedApproximants F K k := by
  induction k with
  | zero =>
    intro K hK h
    obtain ⟨C, hC⟩ := S.exists_integralJetNormSq_one_le hK h
    exact ⟨F, C, S.contDiff, hC, by simp [integralJetNormSq, jetNormSq]⟩
  | succ k ih =>
    intro K hK hKU
    obtain ⟨ρ, hρ⟩ := exists_isMollifierProfile
    obtain ⟨L, hN⟩ := exists_compactNesting hK S.isOpen hKU
    have hL := hN.isCompact_outer
    have hL2 := (hL.cthickening (r := 1)).cthickening (r := 1)
    obtain ⟨χ, hχ, h1, hs⟩ := exists_smooth_cutoff_eventuallyEq_one hK hN.subset_interior hL.isClosed
    obtain ⟨a', b', hc, hT⟩ := exists_compactSmoothCoefficients_firstOrderOp_eventuallyEq hL S.isOpen hN.subset_open S.contDiffOn_principalCoeff S.contDiffOn_lowerCoeff
    obtain ⟨h, B, hh, hB, ht⟩ := ih L hL hN.subset_open
    obtain ⟨C1, p1, H1⟩ := exists_integralJetNormSq_firstOrderOp_doubleMollify_smul_le hρ hL hc hχ hs (k + 1)
    choose C' p' H1 using H1
    obtain ⟨C2, p2, H2⟩ := exists_integralJetNormSq_doubleMollify_le (W := W) hρ hL (k + 1)
    obtain ⟨C3, p3, H3⟩ := exists_integralJetNormSq_smul_le (W := W) hL (k + 1) hχ
    obtain ⟨C4, p4, H4⟩ := S.interior_estimate K L (k + 1) hN
    obtain ⟨C5, p5, H5⟩ := exists_integralJetNormSq_doubleMollify_sub_self_le (W := W) hρ hL
    have hn : ∀ m, ∃ n, m ≤ n ∧ C' m * (integralJetNormSq L 0 (firstOrderOp a' b' (F n)) + integralJetNormSq L 0 (h n - F n)) < 1 := by
      intro m
      have := ((S.tendsto_firstOrderOp_zero L hL hN.subset_open).add ht).const_mul (C' m)
      simp only [add_zero, mul_zero, ← integralJetNormSq_congr hL (hT _)] at this
      exact ((eventually_ge_atTop m).and (this.eventually (gt_mem_nhds one_pos))).exists
    choose ν hν hν' using hn
    have tν : Tendsto ν atTop atTop := tendsto_atTop_mono hν tendsto_id
    have su : ∀ n, IsSmoothSupportedIn L (fun y => χ y • h n y) := fun n => IsSmoothSupportedIn.smul_of_tsupport_subset hχ hs (hh n)
    have ub : ∀ n, integralJetNormSq univ (k + 1) (fun y => χ y • h n y) ≤ C3 * B := fun n => by
      rw [← (su n).integralJetNormSq_eq_univ]
      exact (H3 _ (hh n)).trans (mul_le_mul_of_nonneg_left (hB n) p3)
    refine ⟨fun m => doubleMollify ρ m (fun y => χ y • h (ν m) y), C4 * ((C1 * B + 1) + C2 * (C3 * B)),
      fun m => ((su _).isSmoothSupportedIn_doubleMollify hρ m).contDiff, fun m => ?_, ?_⟩
    · have sJ := (su (ν m)).isSmoothSupportedIn_doubleMollify hρ m
      refine (H4 _ sJ.contDiff).trans ?_
      gcongr
      · rw [← integralJetNormSq_congr hL (hT _)]
        refine ((sJ.isSmoothSupportedIn_firstOrderOp hc.contDiff_firstOrder hc.contDiff_zerothOrder).integralJetNormSq_le_integralJetNormSq_univ hL2 _ _).trans ((H1 m (F (ν m)) _ (S.contDiff _) (hh _)).trans ?_)
        have := mul_le_mul_of_nonneg_left (hB (ν m)) p1
        linarith [hν' m]
      · exact (sJ.integralJetNormSq_le_integralJetNormSq_univ hL2 _ _).trans ((H2 m _ (su _)).trans (mul_le_mul_of_nonneg_left (ub _) p2))
    · have t1 := (tendsto_inv_succ_sq_mul_zero (C5 * (C3 * B))).const_mul 2
      have t2 := (ht.comp tν).const_mul 4
      have t3 := (hC K hK hKU ν id tν tendsto_id).const_mul 4
      have hsum := t1.add (t2.add t3)
      simp only [mul_zero, add_zero] at hsum
      refine squeeze_zero (fun m => integralJetNormSq_nonneg _ _ _) (fun m => ?_) hsum
      have sJ := (su (ν m)).isSmoothSupportedIn_doubleMollify hρ m
      have e1 := integralJetNormSq_sub_le_sub_add_sub hK 0 sJ.contDiff (su (ν m)).contDiff (S.contDiff m)
      have e2 := integralJetNormSq_sub_le_sub_add_sub hK 0 (hh (ν m)) (S.contDiff (ν m)) (S.contDiff m)
      have e3 : integralJetNormSq K 0 ((fun y => χ y • h (ν m) y) - F m) = integralJetNormSq K 0 (h (ν m) - F m) := by
        refine integralJetNormSq_congr hK fun x hx => ?_
        filter_upwards [h1 x hx] with y hy
        simp [hy]
      have e4 : integralJetNormSq K 0 (h (ν m) - F (ν m)) ≤ integralJetNormSq L 0 (h (ν m) - F (ν m)) :=
        integralJetNormSq_mono_set hL (hN.subset_interior.trans interior_subset) ((hh _).sub (S.contDiff _)) 0
      have e5 := (sJ.sub ((su (ν m)).mono
        ((self_subset_cthickening _).trans (self_subset_cthickening _)))).integralJetNormSq_le_integralJetNormSq_univ hL2 K 0
      have e6 := H5 m _ (su (ν m))
      have e7 : integralJetNormSq univ 1 (fun y => χ y • h (ν m) y) ≤ C3 * B := by
        refine le_trans ?_ (ub (ν m))
        rw [← (su _).integralJetNormSq_eq_univ, ← (su _).integralJetNormSq_eq_univ]
        exact integralJetNormSq_mono_order hL (su _).contDiff (by omega)
      have e8 : 1 / ((m : ℝ) + 1) ^ 2 * (C5 * integralJetNormSq univ 1 (fun y => χ y • h (ν m) y)) ≤
          1 / ((m : ℝ) + 1) ^ 2 * (C5 * (C3 * B)) := by gcongr
      simp only [Function.comp, id]
      linarith

theorem EllipticApproxSequence.firstOrderOp_eq_zero_of_tendsto (S : EllipticApproxSequence U a b F) {g : RealFourSpace → W} (hg : ContDiffOn ℝ ∞ g U)
    (ht : ∀ K, IsCompact K → K ⊆ U → Tendsto (fun n => integralJetNormSq K 0 (F n - g)) atTop (𝓝 0))
    {x : RealFourSpace} (hx : x ∈ U) : firstOrderOp a b g x = 0 := by
  obtain ⟨ρ, hρ⟩ := exists_isMollifierProfile
  obtain ⟨L, hN⟩ := exists_compactNesting isCompact_singleton S.isOpen (singleton_subset_iff.2 hx)
  have hL := hN.isCompact_outer
  have hL2 := (hL.cthickening (r := 1)).cthickening (r := 1)
  have hxL : x ∈ L := interior_subset (hN.subset_interior rfl)
  obtain ⟨χ, hχ, h1, hs⟩ := exists_smooth_cutoff_eventuallyEq_one hN.isCompact_inner hN.subset_interior hL.isClosed
  obtain ⟨a', b', hc, hT⟩ := exists_compactSmoothCoefficients_firstOrderOp_eventuallyEq hL S.isOpen hN.subset_open S.contDiffOn_principalCoeff S.contDiffOn_lowerCoeff
  obtain ⟨g', hg', -, he⟩ := exists_contDiff_hasCompactSupport_eventuallyEq hL S.isOpen hN.subset_open hg
  set w : RealFourSpace → W' := fun y => χ y • firstOrderOp a' b' g' y with hw
  have sw : IsSmoothSupportedIn L w := IsSmoothSupportedIn.smul_of_tsupport_subset hχ hs (contDiff_firstOrderOp hc.contDiff_firstOrder hc.contDiff_zerothOrder hg')
  have z1 : ∀ m, integralJetNormSq univ 0 (doubleMollify ρ m w) ≤ 0 := by
    intro m
    obtain ⟨C, -, H⟩ := exists_integralJetNormSq_doubleMollify_smul_firstOrderOp_le hρ hL hc hχ hs m 0
    have := ((S.tendsto_firstOrderOp_zero L hL hN.subset_open).add (ht L hL hN.subset_open)).const_mul C
    simp only [add_zero, mul_zero, ← integralJetNormSq_congr hL (hT _)] at this
    refine ge_of_tendsto' this fun n => (H (F n) g' (S.contDiff n) hg').trans_eq ?_
    rw [integralJetNormSq_sub_comm, integralJetNormSq_congr (f := F n - g') (g := F n - g) hL fun y hy =>
      EventuallyEq.rfl.sub (he y hy)]
  obtain ⟨C5, p5, H5⟩ := exists_integralJetNormSq_doubleMollify_sub_self_le (W := W') hρ hL
  have z2 : integralJetNormSq univ 0 w ≤ 0 := by
    have t1 := (tendsto_inv_succ_sq_mul_zero (C5 * integralJetNormSq univ 1 w)).const_mul 2
    rw [mul_zero] at t1
    refine ge_of_tendsto' t1 fun m => ?_
    have sJ := sw.isSmoothSupportedIn_doubleMollify hρ m
    have := IsSmoothSupportedIn.integralJetNormSq_sub_le hL2 0 sJ (sJ.sub (sw.mono
        ((self_subset_cthickening _).trans (self_subset_cthickening _))))
    rw [sub_sub_cancel] at this
    linarith [z1 m, H5 m w sw]
  have z3 : w x = 0 := by
    by_contra hne
    have := (continuous_jetNormSq sw.contDiff 0).integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := volume)
      (hasCompactSupport_jetNormSq (hasCompactSupport_of_tsupport_subset hL sw.tsupport_subset) 0) (jetNormSq_nonneg 0 w) (x := x)
      (by rw [jetNormSq_zero]; positivity)
    simp only [integralJetNormSq, Measure.restrict_univ] at z2
    linarith
  have z4 : firstOrderOp a' b' g' x = 0 := by
    simpa [hw, (h1 x rfl).eq_of_nhds] using z3
  rw [(hT g' x hxL).eq_of_nhds] at z4
  rw [← z4]
  simp only [firstOrderOp, (he x hxL).fderiv_eq, (he x hxL).eq_of_nhds]

end MollifierEllipticRegularity
end MonopoleEquations
