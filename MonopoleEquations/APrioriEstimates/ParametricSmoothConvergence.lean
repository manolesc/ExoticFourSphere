import MonopoleEquations.BubblingCompactness.EllipticRegularityStatements
open scoped ContDiff Topology
open Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace FibreCutoffPerturbation

section
variable {Y W : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem contDiffOn_iteratedFDeriv_parametric {F : ℝ × Y → W} {O : Set Y} (hO : IsOpen O) (hF : ContDiffOn ℝ ∞ F (univ ×ˢ O))
    (j : ℕ) : ContDiffOn ℝ ∞ (fun p : ℝ × Y => iteratedFDeriv ℝ j (fun y => F (p.1, y)) p.2)
      (univ ×ˢ O) := by
  have hopen : IsOpen (univ ×ˢ O : Set (ℝ × Y)) := isOpen_univ.prod hO
  induction j with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    exact (continuousMultilinearCurryFin0 ℝ Y W).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp_contDiffOn hF
  | succ j ih =>
    intro p hp
    have key : ContDiffAt ℝ ∞ (fun q : ℝ × Y =>
        fderiv ℝ (fun y => iteratedFDeriv ℝ j (fun y => F (q.1, y)) y) q.2) p := by
      apply ContDiffAt.fderiv (f := fun (q : ℝ × Y) (y : Y) => iteratedFDeriv ℝ j (fun y => F (q.1, y)) y)
        (g := Prod.snd)
      · have hG : ContDiffAt ℝ ∞ (fun p : ℝ × Y => iteratedFDeriv ℝ j (fun y => F (p.1, y)) p.2) (p.1, p.2) :=
          ih.contDiffAt (hopen.mem_nhds hp)
        have hm : ContDiffAt ℝ ∞ (fun z : (ℝ × Y) × Y => (z.1.1, z.2)) (p, p.2) :=
          ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd).contDiffAt
        exact hG.comp (p, p.2) hm
      · exact contDiffAt_snd
      · simp
    have heq : (fun p : ℝ × Y => iteratedFDeriv ℝ (j + 1) (fun y => F (p.1, y)) p.2) = fun p =>
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ => Y) W).symm
          (fderiv ℝ (fun y => iteratedFDeriv ℝ j (fun y => F (p.1, y)) y) p.2) := by
      funext q; rw [iteratedFDeriv_succ_eq_comp_left]; rfl
    rw [heq]
    exact ((continuousMultilinearCurryLeftEquiv ℝ (fun _ => Y) W).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt.comp p key).contDiffWithinAt

theorem exists_bound_iteratedFDeriv_parametric {F : ℝ × Y → W} {O : Set Y} (hO : IsOpen O) (hF : ContDiffOn ℝ ∞ F (univ ×ˢ O))
    {K : Set Y} (hK : IsCompact K) (hKO : K ⊆ O) (t₀ : ℝ) (d : ℕ) :
    ∃ C, ∀ t ∈ Icc (t₀ - 1) (t₀ + 1), ∀ j ≤ d, ∀ y ∈ K,
      ‖iteratedFDeriv ℝ j (fun y => F (t, y)) y‖ ≤ C := by
  have hc : ∀ j, ∃ C, ∀ p ∈ Icc (t₀ - 1) (t₀ + 1) ×ˢ K,
      ‖iteratedFDeriv ℝ j (fun y => F (p.1, y)) p.2‖ ≤ C := fun j =>
    (isCompact_Icc.prod hK).exists_bound_of_continuousOn
      ((contDiffOn_iteratedFDeriv_parametric hO hF j).continuousOn.mono (prod_mono (subset_univ _) hKO))
  induction d with
  | zero =>
    obtain ⟨C, hC⟩ := hc 0
    exact ⟨C, fun t ht j hj y hy => by
      obtain rfl : j = 0 := by omega
      exact hC (t, y) ⟨ht, hy⟩⟩
  | succ d ih =>
    obtain ⟨C, hC⟩ := ih
    obtain ⟨C', hC'⟩ := hc (d + 1)
    refine ⟨max C C', fun t ht j hj y hy => ?_⟩
    rcases Nat.lt_or_ge j (d + 1) with h | h
    · exact (hC t ht j (by omega) y hy).trans (le_max_left _ _)
    · obtain rfl : j = d + 1 := by omega
      exact (hC' (t, y) ⟨ht, hy⟩).trans (le_max_right _ _)
end

theorem tendstoSmoothLocally_of_contDiffOn_prod {ι W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {l : Filter ι}
    {t : ι → ℝ} {t₀ : ℝ} (ht : Tendsto t l (𝓝 t₀)) {F : ℝ × RealFourSpace → W} {O : Set RealFourSpace} (hO : IsOpen O)
    (hF : ContDiffOn ℝ ∞ F (univ ×ˢ O)) : TendstoSmoothLocally l O (fun n y => F (t n, y)) (fun y => F (t₀, y)) := by
  have hsm : ∀ s : ℝ, ContDiffOn ℝ ∞ (fun y => F (s, y)) O := fun s =>
    hF.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun y hy => ⟨trivial, hy⟩)
  refine ⟨hO, hsm t₀, fun x hx k => ?_⟩
  obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.1 hO x hx
  have hcb : closedBall x (ε / 2) ⊆ O := (closedBall_subset_ball (by linarith)).trans hεO
  refine ⟨ε / 2, by linarith, fun δ hδ => ?_⟩
  have hK : IsCompact (Icc (t₀ - 1) (t₀ + 1) ×ˢ closedBall x (ε / 2)) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  have hj : ∀ j ∈ Iic k, ∀ᶠ n in l, ∀ y ∈ ball x (ε / 2),
      ‖iteratedFDeriv ℝ j (fun y => F (t n, y)) y - iteratedFDeriv ℝ j (fun y => F (t₀, y)) y‖ ≤ δ := by
    intro j _
    have hu := hK.uniformContinuousOn_of_continuous
      ((contDiffOn_iteratedFDeriv_parametric hO hF j).continuousOn.mono (prod_mono (subset_univ _) hcb))
    obtain ⟨η, hη, hηu⟩ := Metric.uniformContinuousOn_iff.1 hu δ hδ
    have hev : ∀ᶠ n in l, dist (t n) t₀ < min η 1 := (Metric.tendsto_nhds.1 ht) _ (lt_min hη one_pos)
    filter_upwards [hev] with n hn y hy
    have h1 : dist (t n) t₀ ≤ 1 := (hn.trans_le (min_le_right _ _)).le
    have hmem : ∀ s, dist s t₀ ≤ 1 → (s, y) ∈ Icc (t₀ - 1) (t₀ + 1) ×ˢ closedBall x (ε / 2) := by
      intro s hs
      refine ⟨?_, ball_subset_closedBall hy⟩
      rw [Real.dist_eq, abs_le] at hs
      constructor <;> linarith
    have := hηu (t n, y) (hmem _ h1) (t₀, y) (hmem _ (by simp)) (by
      rw [Prod.dist_eq, dist_self]
      simpa using hn.trans_le (min_le_left _ _))
    rw [dist_eq_norm] at this
    exact this.le
  have hall := (eventually_all_finite (finite_Iic k)).2 hj
  filter_upwards [hall] with n hn
  exact ⟨(hsm (t n)).mono (ball_subset_closedBall.trans hcb), fun j hj y hy => hn j hj y hy⟩

theorem exists_strictMono_eventually_of_ultrafilter {α : Type} [Countable α] (l : Ultrafilter ℕ) (hl : (l : Filter ℕ) ≤ atTop)
    (P : α → ℕ → Prop) (h : ∀ i, ∀ᶠ n in (l : Filter ℕ), P i n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i, ∀ᶠ m in atTop, P i (φ m) := by
  rcases isEmpty_or_nonempty α with hα | hα
  · exact ⟨id, strictMono_id, fun i => isEmptyElim i⟩
  obtain ⟨e, he⟩ := exists_surjective_nat α
  have hQ : ∀ n, ∃ᶠ k in atTop, ∀ i ∈ Iic n, P (e i) k := fun n =>
    (((eventually_all_finite (finite_Iic n)).2 fun i _ => h (e i)).frequently).filter_mono hl
  obtain ⟨φ, hφ, hφP⟩ := extraction_forall_of_frequently hQ
  refine ⟨φ, hφ, fun i => ?_⟩
  obtain ⟨j, rfl⟩ := he i
  exact eventually_atTop.2 ⟨j, fun m hm => hφP m j hm⟩

theorem exists_conditions_of_tendstoSmoothLocally {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {l : Filter ℕ} {U : Set RealFourSpace}
    {f : ℕ → RealFourSpace → W} {g : RealFourSpace → W} (h : TendstoSmoothLocally l U f g) :
    ∃ C : ℕ → ℕ → Prop, (∀ i, ∀ᶠ n in l, C i n) ∧
      ∀ φ : ℕ → ℕ, (∀ i, ∀ᶠ m in atTop, C i (φ m)) → TendstoSmoothLocally atTop U (fun m => f (φ m)) g := by
  have hc := fun (x : U) (k : ℕ) => h.tendsto_iteratedFDeriv x x.2 k
  choose ρ hρ hρc using hc
  have hT := fun k => TopologicalSpace.isOpen_iUnion_countable (fun x : U => ball (x : RealFourSpace) (ρ x k))
    (fun _ => isOpen_ball)
  choose T hTc hTU using hT
  let Q : (Σ k : ℕ, ↥(T k) × ℕ) → ℕ → Prop := fun i n =>
    ContDiffOn ℝ ∞ (f n) (ball (i.2.1 : RealFourSpace) (ρ i.2.1 i.1)) ∧ ∀ j ≤ i.1, ∀ y ∈ ball (i.2.1 : RealFourSpace) (ρ i.2.1 i.1),
      ‖iteratedFDeriv ℝ j (f n) y - iteratedFDeriv ℝ j g y‖ ≤ 1 / ((i.2.2 : ℝ) + 1)
  have hQ : ∀ i, ∀ᶠ n in l, Q i n := fun i =>
    hρc i.2.1 i.1 _ (by positivity)
  have : ∀ k, Countable ↥(T k) := fun k => (hTc k).to_subtype
  have hfin : ∀ φ : ℕ → ℕ, (∀ i, ∀ᶠ m in atTop, Q i (φ m)) → TendstoSmoothLocally atTop U (fun m => f (φ m)) g := by
    intro φ hφ
    refine ⟨h.isOpen, h.contDiffOn, fun y hy k => ?_⟩
    have hy' : y ∈ ⋃ i ∈ T k, ball ((i : U) : RealFourSpace) (ρ i k) := by
      rw [hTU k]; exact mem_iUnion.2 ⟨⟨y, hy⟩, mem_ball_self (hρ _ k)⟩
    simp only [mem_iUnion] at hy'
    obtain ⟨x, hxT, hyx⟩ := hy'
    refine ⟨ρ x k - dist y x, by rw [mem_ball] at hyx; linarith, fun ε hε => ?_⟩
    have hsub : ball y (ρ x k - dist y x) ⊆ ball (x : RealFourSpace) (ρ x k) := ball_subset_ball' (by linarith)
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    filter_upwards [hφ ⟨k, ⟨x, hxT⟩, m⟩] with n hn
    exact ⟨hn.1.mono hsub, fun j hj z hz => (hn.2 j hj z (hsub hz)).trans hm.le⟩
  rcases isEmpty_or_nonempty (Σ k : ℕ, ↥(T k) × ℕ) with hα | hα
  · exact ⟨fun _ _ => True, fun _ => Eventually.of_forall fun _ => trivial,
      fun φ _ => hfin φ fun i => isEmptyElim i⟩
  obtain ⟨e, he⟩ := exists_surjective_nat (Σ k : ℕ, ↥(T k) × ℕ)
  refine ⟨fun i n => Q (e i) n, fun i => hQ (e i), fun φ hφ => hfin φ fun i => ?_⟩
  obtain ⟨j, rfl⟩ := he i
  exact hφ j

end FibreCutoffPerturbation
end MonopoleEquations
