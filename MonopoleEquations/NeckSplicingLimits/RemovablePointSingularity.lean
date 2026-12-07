import MonopoleEquations.NeckSplicingLimits.RemovableSingularityPowerDecay
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace PunctureDecayEstimates

theorem sq_norm_iteratedCovariantDerivAlong_le {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (e : Frame)
    (Γ : Connection W) (I : List (Fin 4)) (u : RealFourSpace → W) (y : RealFourSpace) :
    ‖iteratedCovariantDerivAlong e Γ I u y‖ ^ 2 ≤ iteratedCovariantDerivNormSq e Γ I.length u y := by
  unfold iteratedCovariantDerivNormSq
  calc ‖iteratedCovariantDerivAlong e Γ I u y‖ ^ 2 = ‖iteratedCovariantDerivAlong e Γ (List.ofFn I.get) u y‖ ^ 2 := by rw [List.ofFn_get]
    _ ≤ _ := Finset.single_le_sum (f := fun J : Fin I.length → Fin 4 =>
        ‖iteratedCovariantDerivAlong e Γ (List.ofFn J) u y‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ I.get)

theorem exists_contDiffOn_extension_of_jet_bounded [Fact CovariantCoordinateBounds] [Fact SmoothExtensionAcrossShadowRays] {W : Type} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {e : Frame} {z : RealFourSpace} {R1 R' : ℝ} {u : RealFourSpace → W}
    (hR'1 : R' < R1) (he : e.IsSmoothOn (ball z R1)) (hu : ContDiffOn ℝ ∞ u (ball z R1 \ {z}))
    (hj : ∀ k, ∃ M, ∀ y ∈ ball z R' \ {z}, iteratedCovariantDerivNormSq e (0 : Connection W) k u y ≤ M) :
    ∃ g : RealFourSpace → W, ContDiffOn ℝ ∞ g (ball z R') ∧ EqOn g u (ball z R' \ {z}) := by
  choose M hM using hj
  have hSo : IsOpen (ball z R' \ {z}) := isOpen_ball.sdiff isClosed_singleton
  have hSK : ball z R' \ {z} ⊆ closedBall z R' := fun y hy => ball_subset_closedBall hy.1
  have hKO : closedBall z R' ⊆ ball z R1 := closedBall_subset_ball hR'1
  have hSU : ball z R' \ {z} ⊆ ball z R1 \ {z} := fun y hy => ⟨hKO (hSK hy), hy.2⟩
  have hF : UniformlyBoundedFrames ⊤ (fun _ : Unit => ball z R' \ {z}) (fun _ => e) := by
    intro k
    obtain ⟨C, hC⟩ := exists_frameBoundedOn_of_isCompact isOpen_ball he (isCompact_closedBall z R') hKO k
    exact ⟨C, eventually_top.2 fun _ => ⟨⟨hSo, he.contDiffOn.mono (hSK.trans hKO),
      fun y hy => he.isInvertible y (hKO (hSK hy))⟩, fun x hx => hC x (hSK hx)⟩⟩
  have hder : ∀ k, ∃ C, ∀ y ∈ ball z R' \ {z}, ‖iteratedFDeriv ℝ k u y‖ ≤ C := by
    intro k
    have hΓ : UniformContDiffBound ⊤ (fun _ : Unit => ball z R' \ {z}) k (fun _ => (0 : Connection W)) :=
      ⟨0, eventually_top.2 fun _ => ⟨hSo, contDiffOn_const, fun j _ y _ => by
        rw [show (0 : Connection W) = fun _ => 0 from rfl, iteratedFDeriv_fun_zero]; simp⟩⟩
    have hcov : ∀ I : List (Fin 4), I.length ≤ k + 1 → ∀ y ∈ ball z R' \ {z},
        ‖iteratedCovariantDerivAlong e (0 : Connection W) I u y‖ ≤ ∑ m ∈ Finset.range (k + 2), √|M m| := by
      intro I hI y hy
      have h1 : ‖iteratedCovariantDerivAlong e (0 : Connection W) I u y‖ ^ 2 ≤ |M I.length| :=
        (sq_norm_iteratedCovariantDerivAlong_le e 0 I u y).trans ((hM _ y hy).trans (le_abs_self _))
      have h2 : ‖iteratedCovariantDerivAlong e (0 : Connection W) I u y‖ ≤ √|M I.length| :=
        (le_abs_self _).trans (Real.abs_le_sqrt h1)
      exact h2.trans (Finset.single_le_sum (f := fun m => √|M m|) (fun _ _ => Real.sqrt_nonneg _)
        (Finset.mem_range.2 (by omega)))
    obtain ⟨C', hC'⟩ := ((Fact.out : CovariantCoordinateBounds) Unit W ⊤ (fun _ => ball z R' \ {z}) (fun _ => e)
      hF).2.1 k (fun _ => (0 : Connection W)) (fun _ => u) hΓ
      ⟨_, eventually_top.2 fun _ => ⟨hu.mono hSU, hcov⟩⟩
    exact ⟨C', fun y hy => (eventually_top.1 hC' ()).2.2 k (Nat.le_succ k) y hy⟩
  choose C hC using hder
  obtain ⟨g, hg, hgu⟩ := ((Fact.out : SmoothExtensionAcrossShadowRays) (ball z R') {z} {z} isOpen_ball
    (finite_singleton z) (Or.inl rfl)).1 W u (hu.mono hSU) (fun x hx =>
      ⟨R' - dist x z, sub_pos.2 hx, fun k => ⟨C k, fun y hy =>
        hC k y ⟨ball_subset_ball' (by linarith) hy.1, hy.2⟩⟩⟩)
  exact ⟨g, hg, hgu⟩

end PunctureDecayEstimates

open PunctureDecayEstimates in
theorem removablePointSingularity_holds [Fact LinearSolutionJetDensityInequalities] [Fact SmallEnergyRegularity] [Fact AnnulusDecayEstimate] [Fact PuncturedJetDensityBounded]
    [Fact CovariantCoordinateBounds] [Fact SmoothExtensionAcrossShadowRays] : FirstOrderSquareIntegrableRemovablePoint := by
  intro W _ _ _ W' _ _ _ γ e z R b h u hγ he hb hh hu heq hint
  by_cases hR : R ≤ 0
  · refine ⟨u, ?_, fun _ _ => rfl⟩
    rw [ball_eq_empty.2 hR]
    exact contDiffOn_empty
  rw [not_le] at hR
  set R1 := R / 2 with hR1def
  have hR1 : 0 < R1 := by positivity
  have hR1R : R1 < R := by linarith
  have hK : IsCompact (closedBall z R1) := isCompact_closedBall z R1
  have hKO : closedBall z R1 ⊆ ball z R := closedBall_subset_ball hR1R
  have hBK : ball z R1 ⊆ closedBall z R1 := ball_subset_closedBall
  choose Cf hCf using exists_frameBoundedOn_of_isCompact isOpen_ball he hK hKO
  choose Cb hCb0 hCb using exists_norm_iteratedFDeriv_le_of_isCompact isOpen_ball hb hK hKO
  choose Ch hCh0 hCh using exists_norm_iteratedFDeriv_le_of_isCompact isOpen_ball hh hK hKO
  obtain ⟨C, κ, hL⟩ := (Fact.out : LinearSolutionJetDensityInequalities) W W' γ (fun k => max (Cf k) (max (Cb k) (Ch k))) hγ
  have hUo : IsOpen (ball z R1 \ {z}) := isOpen_ball.sdiff isClosed_singleton
  have hUK : ball z R1 \ {z} ⊆ closedBall z R1 := fun y hy => hBK hy.1
  have hUR : ball z R1 \ {z} ⊆ ball z R \ {z} := fun y hy => ⟨hKO (hUK hy), hy.2⟩
  have hLU := hL e (ball z R1 \ {z}) (ball z R) b h u he hUo (hUK.trans hKO) hb hh (hu.mono hUR)
    (fun k => ⟨fun x hx => ⟨((hCf k) x (hUK hx)).1.trans (le_max_left _ _),
      fun j hj => ((hCf k) x (hUK hx)).2 j hj |>.trans (le_max_left _ _)⟩,
      fun x hx => ⟨(hCb k x (hUK hx)).trans ((le_max_left _ _).trans (le_max_right _ _)),
        (hCh k x (hUK hx)).trans ((le_max_right _ _).trans (le_max_right _ _))⟩⟩)
    (fun x hx => heq x (hUR hx))
  have he1 : e.IsSmoothOn (ball z R1) :=
    ⟨isOpen_ball, he.contDiffOn.mono (hBK.trans hKO), fun y hy => he.isInvertible y (hKO (hBK hy))⟩
  have hint1 : IntegrableOn (fun y => iteratedCovariantDerivNormSq e (0 : Connection W) 0 u y) (ball z R1) :=
    (hint.mono_set (hBK.trans hKO)).congr_fun (fun y _ => (iteratedCovariantDerivNormSq_zero e 0 u y).symm) measurableSet_ball
  obtain ⟨r1, hr1, M, hM, h1⟩ := exists_le_div_norm_sub_pow_four (j := fun k => iteratedCovariantDerivNormSq e (0 : Connection W) k u) hR1
    (fun x hx => hCf 2 x (hBK hx)) (hLU.1 0) hint1 (fun y => iteratedCovariantDerivNormSq_nonneg e 0 0 u y)
  have h1' : ∀ y, 0 < ‖y - z‖ → ‖y - z‖ ≤ r1 → ‖u y‖ ^ 2 ≤ M / ‖y - z‖ ^ 4 := by
    intro y hy hyr
    rw [← iteratedCovariantDerivNormSq_zero e (0 : Connection W) u y]
    exact h1 y hy hyr
  obtain ⟨ρ, hρ, K2, hK2⟩ := exists_sq_norm_le_rpow_of_sq_norm_le_div_pow_four hγ he1 (fun x hx => hCf 1 x (hBK hx)) (hu.mono hUR)
    (hCb0 0) (hCh0 0) (hLU.1 0).scale_nonneg
    (fun x hx => by simpa using hCb 0 x (hBK hx)) (fun x hx => by simpa using hCh 0 x (hBK hx))
    (fun x hx => heq x (hUR hx)) hLU.2 hR1 hr1 h1'
  have hj := (Fact.out : PuncturedJetDensityBounded) C e (fun k => iteratedCovariantDerivNormSq e (0 : Connection W) k u) z R1 2 K2 ρ two_pos hρ
    he1 (fun N => ⟨κ N, hLU.1 N⟩) (fun y hy => by
      show iteratedCovariantDerivNormSq e (0 : Connection W) 0 u y ≤ _
      rw [iteratedCovariantDerivNormSq_zero]; exact hK2 y hy) (R1 / 2) (by linarith)
  obtain ⟨g, hg, hgu⟩ := exists_contDiffOn_extension_of_jet_bounded (by linarith : R1 / 2 < R1) he1 (hu.mono hUR) hj
  refine ⟨fun y => if y = z then g z else u y, ?_, fun y hy => if_neg hy.2⟩
  refine contDiffOn_of_locally_contDiffOn fun x hx => ?_
  by_cases hxz : x = z
  · refine ⟨ball z (R1 / 2), isOpen_ball, by rw [hxz]; exact mem_ball_self (by positivity), ?_⟩
    refine (hg.mono inter_subset_right).congr fun y hy => ?_
    by_cases hyz : y = z
    · simp [hyz]
    · simp only [if_neg hyz]
      exact (hgu ⟨hy.2, hyz⟩).symm
  · refine ⟨{z}ᶜ, isOpen_compl_singleton, hxz, ?_⟩
    exact (hu.mono fun y hy => ⟨hy.1, hy.2⟩).congr fun y hy => if_neg hy.2

instance instFactSpinorRemovableSingularity
    [Fact LinearSolutionJetDensityInequalities] [Fact SmallEnergyRegularity] [Fact AnnulusDecayEstimate] [Fact PuncturedJetDensityBounded] [Fact CovariantCoordinateBounds]
    [Fact SmoothExtensionAcrossShadowRays] : Fact FirstOrderSquareIntegrableRemovablePoint := ⟨removablePointSingularity_holds⟩

end MonopoleEquations
