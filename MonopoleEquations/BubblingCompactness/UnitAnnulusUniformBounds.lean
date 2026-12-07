import MonopoleEquations.BubblingCompactness.DecayAdjointConnectionSmoothness
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace FieldStrengthDecayAtInfinity

abbrev unitAnnulus : Set RealFourSpace := annulus 0 (1 / 2) 2
abbrev closedUnitAnnulus : Set RealFourSpace := closedBall 0 2 \ ball 0 (1 / 2)
def principalIciOne : Filter ℝ := 𝓟 (Ici 1)

theorem isOpen_unitAnnulus : IsOpen unitAnnulus := isOpen_ball.sdiff isClosed_closedBall
theorem unitAnnulus_subset_closedUnitAnnulus : unitAnnulus ⊆ closedUnitAnnulus := fun _ hx =>
  ⟨ball_subset_closedBall hx.1, fun h => hx.2 (ball_subset_closedBall h)⟩
theorem isCompact_closedUnitAnnulus : IsCompact closedUnitAnnulus := (isCompact_closedBall 0 2).diff isOpen_ball
theorem closedUnitAnnulus_subset_compl_zero : closedUnitAnnulus ⊆ {0}ᶜ := fun x hx h0 => hx.2 (by
  rw [show x = 0 from h0]; exact mem_ball_self (by norm_num))
theorem ne_zero_of_mem_unitAnnulus {x : RealFourSpace} (hx : x ∈ unitAnnulus) : x ≠ 0 := closedUnitAnnulus_subset_compl_zero (unitAnnulus_subset_closedUnitAnnulus hx)

theorem eventually_principalIciOne {p : ℝ → Prop} (h : ∀ R, 1 ≤ R → p R) : ∀ᶠ R in principalIciOne, p R := by
  rw [principalIciOne, eventually_principal]; exact fun R hR => h R hR

theorem uniformContDiffBound_const {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (k : ℕ) (c : ℝ → W) (M : ℝ)
    (hc : ∀ R, 1 ≤ R → ‖c R‖ ≤ M) : UniformContDiffBound principalIciOne (fun _ => unitAnnulus) k (fun R _ => c R) := by
  refine ⟨max M 0, eventually_principalIciOne fun R hR => ⟨isOpen_unitAnnulus, contDiffOn_const, fun j _ y _ => ?_⟩⟩
  rcases j with _ | j
  · rw [norm_iteratedFDeriv_zero]; exact le_trans (hc R hR) (le_max_left _ _)
  · rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j)]; simp

theorem uniformContDiffBound_of_contDiffOn_inv_scale [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp] {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (Φ : ℝ × RealFourSpace → W) (hΦ : ContDiffOn ℝ ∞ Φ (univ ×ˢ {0}ᶜ)) (k : ℕ) :
    UniformContDiffBound principalIciOne (fun _ => unitAnnulus) k (fun R x => Φ (R⁻¹, x)) := by
  have hc : UniformContDiffBound principalIciOne (fun _ => unitAnnulus) k (fun R (_ : RealFourSpace) => R⁻¹) := uniformContDiffBound_const k _ 1 fun R hR => by
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]; exact inv_le_one_of_one_le₀ hR
  have hid : UniformContDiffBound principalIciOne (fun _ => unitAnnulus) k (fun (_ : ℝ) (x : RealFourSpace) => x) :=
    ((Fact.out : UniformContDiffBoundComp) ℝ RealFourSpace RealFourSpace RealFourSpace principalIciOne (fun _ => unitAnnulus) k (fun _ x => x)).2.2 univ closedUnitAnnulus id
      isOpen_univ isCompact_closedUnitAnnulus (subset_univ _) contDiffOn_id (eventually_principalIciOne fun _ _ => ⟨isOpen_unitAnnulus, unitAnnulus_subset_closedUnitAnnulus⟩)
  have hf : UniformContDiffBound principalIciOne (fun _ => unitAnnulus) k (fun R (x : RealFourSpace) => (R⁻¹, x)) :=
    ((Fact.out : UniformContDiffBoundClosure) ℝ RealFourSpace ℝ RealFourSpace ℝ principalIciOne (fun _ => unitAnnulus)).2.2.2.2.2.1 k _ _ hc hid
  exact ((Fact.out : UniformContDiffBoundComp) ℝ RealFourSpace (ℝ × RealFourSpace) W principalIciOne (fun _ => unitAnnulus) k (fun R x => (R⁻¹, x))).2.1
    (univ ×ˢ {0}ᶜ) (Icc 0 1 ×ˢ closedUnitAnnulus) Φ (isOpen_univ.prod isOpen_compl_singleton)
    (isCompact_Icc.prod isCompact_closedUnitAnnulus) (prod_mono (subset_univ _) closedUnitAnnulus_subset_compl_zero) hΦ hf
    (eventually_principalIciOne fun R hR x hx => ⟨⟨by positivity, inv_le_one_of_one_le₀ hR⟩, unitAnnulus_subset_closedUnitAnnulus hx⟩)

theorem uniformlyBoundedFrames_flat : UniformlyBoundedFrames principalIciOne (fun _ => unitAnnulus) (fun _ => Frame.flat) := by
  intro k
  refine ⟨1, eventually_principalIciOne fun R _ => ⟨flat_isSmoothOn isOpen_unitAnnulus, fun x _ => ⟨?_, fun j _ => ?_⟩⟩⟩
  · have : Frame.flat.coframe x = ContinuousLinearMap.id ℝ RealFourSpace := by
      simp [Frame.coframe, Frame.flat]
    rw [this]; exact ContinuousLinearMap.norm_id_le
  · rcases j with _ | j
    · rw [norm_iteratedFDeriv_zero]; exact ContinuousLinearMap.norm_id_le
    · have : Frame.flat = fun _ => ContinuousLinearMap.id ℝ RealFourSpace := rfl
      rw [this, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j)]; simp

end FieldStrengthDecayAtInfinity
end MonopoleEquations
