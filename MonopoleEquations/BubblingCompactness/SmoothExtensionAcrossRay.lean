import MonopoleEquations.BubblingCompactness.EllipticRegularityStatements
open scoped ContDiff Topology RealInnerProductSpace
open Metric Filter Set Asymptotics
noncomputable section
namespace MonopoleEquations
namespace ExtensionAcrossLine

def lineThrough (q : RealFourSpace) : Set RealFourSpace := {z | ∃ s : ℝ, z = s • q}

theorem negRay_subset_lineThrough (q : RealFourSpace) : negRay q ⊆ lineThrough q := by
  rintro y ⟨s, -, rfl⟩
  exact ⟨-s, by rw [neg_smul]⟩

theorem isClosed_negRay (q : RealFourSpace) : IsClosed (negRay q) := by
  have key : negRay q = {y : RealFourSpace | y = -((-(⟪y, q⟫) / ‖q‖ ^ 2) • q)} ∩ {y | ⟪y, q⟫ ≤ 0} := by
    ext y; constructor
    · rintro ⟨s, hs, rfl⟩
      by_cases hq : q = 0
      · subst hq; simp
      · have hq2 : ‖q‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hq)
        have e : ⟪-(s • q), q⟫ = -(s * ‖q‖ ^ 2) := by
          rw [inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
        refine ⟨?_, ?_⟩
        · show -(s • q) = -((-(⟪-(s • q), q⟫) / ‖q‖ ^ 2) • q)
          rw [e, neg_neg, mul_div_assoc, div_self hq2, mul_one]
        · show ⟪-(s • q), q⟫ ≤ 0
          rw [e]; have := sq_nonneg ‖q‖; nlinarith
    · rintro ⟨h1, h2⟩
      exact ⟨_, div_nonneg (neg_nonneg.2 h2) (sq_nonneg _), h1⟩
  rw [key]
  exact (isClosed_eq continuous_id (by fun_prop)).inter (isClosed_le (by fun_prop) continuous_const)

theorem exists_not_mem_span_pair (a b : RealFourSpace) : ∃ w : RealFourSpace, w ∉ Submodule.span ℝ (Set.range ![a, b]) := by
  by_contra hcon
  push Not at hcon
  have htop : Submodule.span ℝ (Set.range ![a, b]) = ⊤ := Submodule.eq_top_iff'.2 hcon
  have h1 := finrank_range_le_card (R := ℝ) ![a, b]
  rw [Set.finrank, htop, finrank_top, finrank_euclideanSpace_fin] at h1
  simp at h1

theorem exists_dist_lt_not_mem_submodule (P : Submodule ℝ RealFourSpace) (w : RealFourSpace) (hw : w ∉ P) (y : RealFourSpace) {ε : ℝ}
    (hε : 0 < ε) : ∃ y', dist y' y < ε ∧ y' ∉ P := by
  by_cases hy : y ∈ P
  · set t : ℝ := ε / (2 * (‖w‖ + 1)) with ht
    have htp : 0 < t := by positivity
    refine ⟨y + t • w, ?_, ?_⟩
    · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg htp.le, ht,
        div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [mul_nonneg hε.le (norm_nonneg w)]
    · intro h
      apply hw
      have h2 : t • w ∈ P := by simpa using P.sub_mem h hy
      have h3 := P.smul_mem t⁻¹ h2
      rwa [smul_smul, inv_mul_cancel₀ htp.ne', one_smul] at h3
  · exact ⟨y, by simpa using hε, hy⟩

theorem exists_near_segment_disjoint_lineThrough (q x y : RealFourSpace) {ε : ℝ} (hε : 0 < ε) :
    ∃ x' y', dist x' x < ε ∧ dist y' y < ε ∧ ∀ z ∈ segment ℝ x' y', z ∉ lineThrough q := by
  obtain ⟨w1, hw1⟩ := exists_not_mem_span_pair q q
  obtain ⟨x', hx', hx'P⟩ := exists_dist_lt_not_mem_submodule _ w1 hw1 x hε
  obtain ⟨w2, hw2⟩ := exists_not_mem_span_pair q x'
  obtain ⟨y', hy', hy'P⟩ := exists_dist_lt_not_mem_submodule _ w2 hw2 y hε
  refine ⟨x', y', hx', hy', ?_⟩
  rintro z ⟨a, b, ha, hb, hab, rfl⟩ ⟨s, hs⟩
  have hq1 : q ∈ Submodule.span ℝ (Set.range ![q, q]) := Submodule.subset_span ⟨0, rfl⟩
  have hq2 : q ∈ Submodule.span ℝ (Set.range ![q, x']) := Submodule.subset_span ⟨0, rfl⟩
  have hx2 : x' ∈ Submodule.span ℝ (Set.range ![q, x']) := Submodule.subset_span ⟨1, rfl⟩
  rcases hb.eq_or_lt with hb0 | hbpos
  · subst hb0
    rw [add_zero] at hab; subst hab
    apply hx'P
    rw [one_smul, zero_smul, add_zero] at hs
    rw [hs]; exact Submodule.smul_mem _ _ hq1
  · apply hy'P
    have e : y' = b⁻¹ • (s • q - a • x') := by
      rw [← hs, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hbpos.ne', one_smul]
    rw [e]
    exact Submodule.smul_mem _ _
      (Submodule.sub_mem _ (Submodule.smul_mem _ _ hq2) (Submodule.smul_mem _ _ hx2))

theorem le_zero_of_le_zero_off_lineThrough (q : RealFourSpace) {O : Set RealFourSpace} (hO : IsOpen O) (φ : RealFourSpace × RealFourSpace → ℝ)
    (hφ : ContinuousOn φ (O ×ˢ O))
    (hg : ∀ x ∈ O, ∀ y ∈ O, (∀ z ∈ segment ℝ x y, z ∉ lineThrough q) → φ (x, y) ≤ 0) :
    ∀ x ∈ O, ∀ y ∈ O, φ (x, y) ≤ 0 := by
  intro x hx y hy
  by_contra hne
  push Not at hne
  have hmem : O ×ˢ O ∈ 𝓝 (x, y) := (hO.prod hO).mem_nhds ⟨hx, hy⟩
  have hca : ContinuousAt φ (x, y) := hφ.continuousAt hmem
  have hev : ∀ᶠ p in 𝓝 (x, y), 0 < φ p ∧ p ∈ O ×ˢ O :=
    (hca.eventually (lt_mem_nhds hne)).and hmem
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨x', y', h1, h2, h3⟩ := exists_near_segment_disjoint_lineThrough q x y hε
  have hd : dist (x', y') (x, y) < ε := by rw [Prod.dist_eq]; exact max_lt h1 h2
  obtain ⟨hpos, hm⟩ := hball hd
  exact absurd (hg x' hm.1 y' hm.2 h3) (not_le.2 hpos)

theorem norm_sub_le_of_norm_fderiv_le (q : RealFourSpace) {B S : Set RealFourSpace} (hB : Convex ℝ B) (hSL : S ⊆ lineThrough q)
    (hO : IsOpen (B \ S)) {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (φ : RealFourSpace → G) (hd : DifferentiableOn ℝ φ (B \ S)) {C : ℝ}
    (hC : ∀ z ∈ B \ S, ‖fderiv ℝ φ z‖ ≤ C) :
    ∀ x ∈ B \ S, ∀ y ∈ B \ S, ‖φ y - φ x‖ ≤ C * ‖y - x‖ := by
  have hc : ContinuousOn φ (B \ S) := hd.continuousOn
  have key := le_zero_of_le_zero_off_lineThrough q hO (fun p => ‖φ p.2 - φ p.1‖ - C * ‖p.2 - p.1‖) ?_ ?_
  · intro x hx y hy; have := key x hx y hy; simp only at this; linarith
  · apply ContinuousOn.sub
    · exact ((hc.comp continuousOn_snd (fun p hp => hp.2)).sub
        (hc.comp continuousOn_fst (fun p hp => hp.1))).norm
    · exact (continuousOn_const.mul (continuousOn_snd.sub continuousOn_fst).norm)
  · intro x hx y hy hseg
    have hsub : segment ℝ x y ⊆ B \ S := fun z hz =>
      ⟨hB.segment_subset hx.1 hy.1 hz, fun hzS => hseg z hz (hSL hzS)⟩
    have := (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le (f := φ)
      (fun z hz => hd.differentiableAt (hO.mem_nhds (hsub hz))) (fun z hz => hC z (hsub hz))
      (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
    simp only; linarith

theorem norm_sub_sub_fderiv_le_of_norm_fderiv_fderiv_le (q : RealFourSpace) {B S : Set RealFourSpace} (hB : Convex ℝ B) (hSL : S ⊆ lineThrough q)
    (hO : IsOpen (B \ S)) {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (φ : RealFourSpace → G) (hd : DifferentiableOn ℝ φ (B \ S))
    (hd1 : DifferentiableOn ℝ (fderiv ℝ φ) (B \ S)) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ z ∈ B \ S, ‖fderiv ℝ (fderiv ℝ φ) z‖ ≤ C) :
    ∀ x ∈ B \ S, ∀ y ∈ B \ S, ‖φ y - φ x - fderiv ℝ φ x (y - x)‖ ≤ C * ‖y - x‖ ^ 2 := by
  have hL := norm_sub_le_of_norm_fderiv_le q hB hSL hO (fderiv ℝ φ) hd1 hC
  have hc : ContinuousOn φ (B \ S) := hd.continuousOn
  have hc1 : ContinuousOn (fderiv ℝ φ) (B \ S) := hd1.continuousOn
  have key := le_zero_of_le_zero_off_lineThrough q hO
    (fun p => ‖φ p.2 - φ p.1 - fderiv ℝ φ p.1 (p.2 - p.1)‖ - C * ‖p.2 - p.1‖ ^ 2) ?_ ?_
  · intro x hx y hy; have := key x hx y hy; simp only at this; linarith
  · apply ContinuousOn.sub
    · refine (((hc.comp continuousOn_snd (fun p hp => hp.2)).sub
        (hc.comp continuousOn_fst (fun p hp => hp.1))).sub ?_).norm
      exact (hc1.comp continuousOn_fst (fun p hp => hp.1)).clm_apply
        (continuousOn_snd.sub continuousOn_fst)
    · exact (continuousOn_const.mul ((continuousOn_snd.sub continuousOn_fst).norm.pow 2))
  · intro x hx y hy hseg
    have hsub : segment ℝ x y ⊆ B \ S := fun z hz =>
      ⟨hB.segment_subset hx.1 hy.1 hz, fun hzS => hseg z hz (hSL hzS)⟩
    have hball : segment ℝ x y ⊆ closedBall x ‖y - x‖ :=
      (convex_closedBall x _).segment_subset (mem_closedBall_self (norm_nonneg _))
        (by rw [mem_closedBall, dist_eq_norm])
    have := (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le' (f := φ)
      (φ := fderiv ℝ φ x)
      (fun z hz => hd.differentiableAt (hO.mem_nhds (hsub hz)))
      (fun z hz => by
        have h1 := hL x hx z (hsub hz)
        have h2 : ‖z - x‖ ≤ ‖y - x‖ := by
          have := hball hz; rwa [mem_closedBall, dist_eq_norm] at this
        calc ‖fderiv ℝ φ z - fderiv ℝ φ x‖ ≤ C * ‖z - x‖ := h1
          _ ≤ C * ‖y - x‖ := mul_le_mul_of_nonneg_left h2 hC0)
      (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
    have e : C * ‖y - x‖ * ‖y - x‖ = C * ‖y - x‖ ^ 2 := by ring
    simp only; linarith

open Classical in
def extendByLimit (S : Set RealFourSpace) {G : Type} [NormedAddCommGroup G] (φ : RealFourSpace → G) (x : RealFourSpace) : G :=
  if x ∈ S then limUnder (𝓝[Sᶜ] x) φ else φ x

theorem nhdsWithin_compl_nontrivial_of_subset_lineThrough (q : RealFourSpace) {S : Set RealFourSpace} (hSL : S ⊆ lineThrough q) (x : RealFourSpace) : (𝓝[Sᶜ] x).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨x', y', h1, -, h3⟩ := exists_near_segment_disjoint_lineThrough q x x hε
  exact ⟨x', fun hS => h3 x' (left_mem_segment ℝ x' y') (hSL hS), by rw [dist_comm]; exact h1⟩

theorem sdiff_mem_nhdsWithin_compl_of_isOpen {B S : Set RealFourSpace} (hBo : IsOpen B) {x : RealFourSpace} (hx : x ∈ B) :
    B \ S ∈ 𝓝[Sᶜ] x := by
  rw [sdiff_eq, inter_comm]; exact inter_mem_nhdsWithin Sᶜ (hBo.mem_nhds hx)

theorem tendsto_extendByLimit (q : RealFourSpace) {B S : Set RealFourSpace} (hS : IsClosed S) (hSL : S ⊆ lineThrough q)
    (hBo : IsOpen B) {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (φ : RealFourSpace → G) (hc : ContinuousOn φ (B \ S)) {K : ℝ} (hK : 0 ≤ K)
    (hL : ∀ a ∈ B \ S, ∀ b ∈ B \ S, ‖φ b - φ a‖ ≤ K * ‖b - a‖) :
    ∀ x ∈ B, Tendsto φ (𝓝[Sᶜ] x) (𝓝 (extendByLimit S φ x)) := by
  intro x hxB
  have hO : IsOpen (B \ S) := hBo.sdiff hS
  by_cases hx : x ∈ S
  · rw [extendByLimit, if_pos hx]
    apply tendsto_nhds_limUnder
    have := nhdsWithin_compl_nontrivial_of_subset_lineThrough q hSL x
    have hBS : B \ S ∈ 𝓝[Sᶜ] x := sdiff_mem_nhdsWithin_compl_of_isOpen hBo hxB
    have hcau : Cauchy (map φ (𝓝[Sᶜ] x)) := by
      rw [Metric.cauchy_iff]
      refine ⟨inferInstance, fun ε hε => ?_⟩
      set δ := ε / (2 * (K + 1)) with hδ
      have hδp : 0 < δ := by positivity
      refine ⟨φ '' (ball x δ ∩ (B \ S)), ?_, ?_⟩
      · exact mem_map.2 (mem_of_superset
          (inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hδp)) hBS)
          (subset_preimage_image _ _))
      · rintro _ ⟨a, ⟨ha1, ha2⟩, rfl⟩ _ ⟨b, ⟨hb1, hb2⟩, rfl⟩
        rw [dist_eq_norm, norm_sub_rev]
        have h1 := hL a ha2 b hb2
        have h2 : ‖b - a‖ < 2 * δ := by
          rw [← dist_eq_norm]
          have := dist_triangle_right b a x
          rw [mem_ball] at ha1 hb1
          linarith
        have h3 : K * (2 * δ) = ε * (K / (K + 1)) := by
          rw [hδ]; field_simp
        have h4 : K / (K + 1) < 1 := (div_lt_one (by linarith)).2 (by linarith)
        calc ‖φ b - φ a‖ ≤ K * ‖b - a‖ := h1
          _ ≤ K * (2 * δ) := mul_le_mul_of_nonneg_left h2.le hK
          _ = ε * (K / (K + 1)) := h3
          _ < ε * 1 := mul_lt_mul_of_pos_left h4 hε
          _ = ε := mul_one ε
    obtain ⟨a, ha⟩ := CompleteSpace.complete hcau
    exact ⟨a, ha⟩
  · rw [extendByLimit, if_neg hx, hS.isOpen_compl.nhdsWithin_eq hx]
    exact hc.continuousAt (hO.mem_nhds ⟨hxB, hx⟩)

theorem hasFDerivAt_extendByLimit (q : RealFourSpace) {B S : Set RealFourSpace} (hS : IsClosed S) (hSL : S ⊆ lineThrough q)
    (hBo : IsOpen B) (hB : Convex ℝ B)
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (φ : RealFourSpace → G) (hd : DifferentiableOn ℝ φ (B \ S))
    (hd1 : DifferentiableOn ℝ (fderiv ℝ φ) (B \ S)) {C1 C2 : ℝ}
    (hC1 : ∀ z ∈ B \ S, ‖fderiv ℝ φ z‖ ≤ C1)
    (hC2 : ∀ z ∈ B \ S, ‖fderiv ℝ (fderiv ℝ φ) z‖ ≤ C2) :
    ∀ x ∈ B, HasFDerivAt (extendByLimit S φ) (extendByLimit S (fderiv ℝ φ) x) x := by
  have hO : IsOpen (B \ S) := hBo.sdiff hS
  have hC1' : ∀ z ∈ B \ S, ‖fderiv ℝ φ z‖ ≤ max C1 0 :=
    fun z hz => (hC1 z hz).trans (le_max_left _ _)
  have hC2' : ∀ z ∈ B \ S, ‖fderiv ℝ (fderiv ℝ φ) z‖ ≤ max C2 0 :=
    fun z hz => (hC2 z hz).trans (le_max_left _ _)
  have hT0 := tendsto_extendByLimit q hS hSL hBo φ hd.continuousOn (le_max_right C1 0)
    (norm_sub_le_of_norm_fderiv_le q hB hSL hO φ hd hC1')
  have hT1 := tendsto_extendByLimit q hS hSL hBo (fderiv ℝ φ) hd1.continuousOn (le_max_right C2 0)
    (norm_sub_le_of_norm_fderiv_le q hB hSL hO _ hd1 hC2')
  have hTay := norm_sub_sub_fderiv_le_of_norm_fderiv_fderiv_le q hB hSL hO φ hd hd1 (le_max_right C2 0) hC2'
  have hE : ∀ x ∈ B, ∀ y ∈ B, ‖extendByLimit S φ y - extendByLimit S φ x - extendByLimit S (fderiv ℝ φ) x (y - x)‖ ≤
      max C2 0 * ‖y - x‖ ^ 2 := by
    intro x hx y hy
    have := nhdsWithin_compl_nontrivial_of_subset_lineThrough q hSL x
    have := nhdsWithin_compl_nontrivial_of_subset_lineThrough q hSL y
    have hev : ∀ᶠ p in 𝓝[Sᶜ] x ×ˢ 𝓝[Sᶜ] y, p.1 ∈ B \ S ∧ p.2 ∈ B \ S :=
      Filter.Eventually.prod_mk (sdiff_mem_nhdsWithin_compl_of_isOpen hBo hx) (sdiff_mem_nhdsWithin_compl_of_isOpen hBo hy)
    have hf : Tendsto Prod.fst (𝓝[Sᶜ] x ×ˢ 𝓝[Sᶜ] y) (𝓝[Sᶜ] x) := tendsto_fst
    have hs : Tendsto Prod.snd (𝓝[Sᶜ] x ×ˢ 𝓝[Sᶜ] y) (𝓝[Sᶜ] y) := tendsto_snd
    have hlim : Tendsto (fun p : RealFourSpace × RealFourSpace => ‖φ p.2 - φ p.1 - fderiv ℝ φ p.1 (p.2 - p.1)‖)
        (𝓝[Sᶜ] x ×ˢ 𝓝[Sᶜ] y)
        (𝓝 ‖extendByLimit S φ y - extendByLimit S φ x - extendByLimit S (fderiv ℝ φ) x (y - x)‖) :=
      ((((hT0 y hy).comp hs).sub ((hT0 x hx).comp hf)).sub ((isBoundedBilinearMap_apply.continuous.tendsto _).comp (((hT1 x hx).comp hf).prodMk_nhds
        ((hs.mono_right nhdsWithin_le_nhds).sub (hf.mono_right nhdsWithin_le_nhds))))).norm
    have hlim2 : Tendsto (fun p : RealFourSpace × RealFourSpace => max C2 0 * ‖p.2 - p.1‖ ^ 2) (𝓝[Sᶜ] x ×ˢ 𝓝[Sᶜ] y)
        (𝓝 (max C2 0 * ‖y - x‖ ^ 2)) :=
      (((hs.mono_right nhdsWithin_le_nhds).sub
        (hf.mono_right nhdsWithin_le_nhds)).norm.pow 2).const_mul _
    exact le_of_tendsto_of_tendsto hlim hlim2 (hev.mono fun p hp => hTay p.1 hp.1 p.2 hp.2)
  intro x hx
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hev : ∀ᶠ h in 𝓝 (0 : RealFourSpace), x + h ∈ B := by
    have ht : Tendsto (fun h : RealFourSpace => x + h) (𝓝 0) (𝓝 x) := by
      simpa using (continuous_const.add continuous_id).tendsto (0 : RealFourSpace) (f := fun h : RealFourSpace => x + h)
    exact ht (hBo.mem_nhds hx)
  refine IsBigO.trans_isLittleO (g := fun h : RealFourSpace => ‖h‖ ^ 2) ?_ (isLittleO_norm_pow_id one_lt_two)
  refine IsBigO.of_bound (max C2 0) (hev.mono fun h hh => ?_)
  have := hE x hx (x + h) hh
  rw [add_sub_cancel_left] at this
  simpa [norm_pow, norm_norm] using this

def SmoothOffWithBoundedDerivs (U S : Set RealFourSpace) {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (φ : RealFourSpace → G) : Prop :=
  ContDiffOn ℝ ∞ φ (U \ S) ∧
    ∀ x ∈ U, ∃ ρ > 0, ∀ k, ∃ C, ∀ y ∈ ball x ρ \ S, ‖iteratedFDeriv ℝ k φ y‖ ≤ C

theorem smoothOffWithBoundedDerivs_fderiv {U S : Set RealFourSpace} (hU : IsOpen U) (hS : IsClosed S) {G : Type}
    [NormedAddCommGroup G] [NormedSpace ℝ G] {φ : RealFourSpace → G} (h : SmoothOffWithBoundedDerivs U S φ) :
    SmoothOffWithBoundedDerivs U S (fderiv ℝ φ) := by
  refine ⟨h.1.fderiv_of_isOpen (hU.sdiff hS) (by simp), fun x hx => ?_⟩
  obtain ⟨ρ, hρ, hb⟩ := h.2 x hx
  refine ⟨ρ, hρ, fun k => ?_⟩
  obtain ⟨C, hC⟩ := hb (k + 1)
  exact ⟨C, fun y hy => by rw [norm_iteratedFDeriv_fderiv]; exact hC y hy⟩

theorem hasFDerivAt_extendByLimit_of_smoothOffWithBoundedDerivs (q : RealFourSpace) {U S : Set RealFourSpace} (hU : IsOpen U) (hS : IsClosed S)
    (hSL : S ⊆ lineThrough q) {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {φ : RealFourSpace → G} (h : SmoothOffWithBoundedDerivs U S φ) :
    ∀ x ∈ U, HasFDerivAt (extendByLimit S φ) (extendByLimit S (fderiv ℝ φ) x) x := by
  intro x hx
  obtain ⟨ρ, hρ, hb⟩ := h.2 x hx
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU x hx
  have hBU : ball x (min ρ r) ⊆ U := (ball_subset_ball (min_le_right _ _)).trans hrU
  have hBρ : ball x (min ρ r) ⊆ ball x ρ := ball_subset_ball (min_le_left _ _)
  obtain ⟨C1, hC1⟩ := hb 1
  obtain ⟨C2, hC2⟩ := hb 2
  have h2 := (smoothOffWithBoundedDerivs_fderiv hU hS h).1
  refine hasFDerivAt_extendByLimit q hS hSL isOpen_ball (convex_ball _ _) φ
    ((h.1.differentiableOn (by simp)).mono (sdiff_subset_sdiff_left hBU))
    ((h2.differentiableOn (by simp)).mono (sdiff_subset_sdiff_left hBU))
    (C1 := C1) (C2 := C2) ?_ ?_ x (mem_ball_self (lt_min hρ hr))
  · intro z hz
    have e : ‖fderiv ℝ φ z‖ = ‖iteratedFDeriv ℝ 1 φ z‖ := by
      rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := fderiv ℝ φ), norm_iteratedFDeriv_fderiv]
    rw [e]; exact hC1 z ⟨hBρ hz.1, hz.2⟩
  · intro z hz
    have e : ‖fderiv ℝ (fderiv ℝ φ) z‖ = ‖iteratedFDeriv ℝ 2 φ z‖ := by
      rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := fderiv ℝ (fderiv ℝ φ)), norm_iteratedFDeriv_fderiv,
        norm_iteratedFDeriv_fderiv]
    rw [e]; exact hC2 z ⟨hBρ hz.1, hz.2⟩

theorem contDiffOn_extendByLimit (q : RealFourSpace) {U S : Set RealFourSpace} (hU : IsOpen U) (hS : IsClosed S)
    (hSL : S ⊆ lineThrough q) (n : ℕ) :
    ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] (φ : RealFourSpace → G),
      SmoothOffWithBoundedDerivs U S φ → ContDiffOn ℝ n (extendByLimit S φ) U := by
  induction n with
  | zero =>
    intro G _ _ _ φ h
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun x hx => (hasFDerivAt_extendByLimit_of_smoothOffWithBoundedDerivs q hU hS hSL h x hx).continuousAt.continuousWithinAt
  | succ n ih =>
    intro G _ _ _ φ h
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨fun x hx =>
      (hasFDerivAt_extendByLimit_of_smoothOffWithBoundedDerivs q hU hS hSL h x hx).differentiableAt.differentiableWithinAt,
      fun h' => by simp at h', ?_⟩
    refine (ih (fderiv ℝ φ) (smoothOffWithBoundedDerivs_fderiv hU hS h)).congr fun x hx => ?_
    exact (hasFDerivAt_extendByLimit_of_smoothOffWithBoundedDerivs q hU hS hSL h x hx).fderiv

end ExtensionAcrossLine

open ExtensionAcrossLine in
theorem smoothExtensionAcrossRay_holds : SmoothExtensionAcrossRay := by
  intro W _ _ _ U q f hU hf hb
  refine ⟨ExtensionAcrossLine.extendByLimit (negRay q) f, contDiffOn_infty.2 fun n =>
    contDiffOn_extendByLimit q hU (isClosed_negRay q) (negRay_subset_lineThrough q) n f ⟨hf, hb⟩, fun x hx => ?_⟩
  simp [ExtensionAcrossLine.extendByLimit, hx.2]

instance instFactSmoothExtensionAcrossRay : Fact SmoothExtensionAcrossRay := ⟨smoothExtensionAcrossRay_holds⟩

end MonopoleEquations
