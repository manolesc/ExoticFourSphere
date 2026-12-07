import MonopoleEquations.BubblingCompactness.UnitaryAdjointActionInvariants
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace GaugeInvariantConvergence
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V} {ι : Type} {l : Ultrafilter ι} {D : ι → LocalConfiguration r s V}
  {g : ι → RealFourSpace → GaugeAmbientAlgebra r s} {D' : LocalConfiguration r s V}

theorem exists_ball_eventually_isSmooth_isSmoothUnitaryOn (hG : ConvergesAfterGauge P (l : Filter ι) D g D') {x : RealFourSpace} (hx : x ∈ D'.domain) :
    ∃ ρ > 0, ball x ρ ⊆ D'.domain ∧
      ∀ᶠ n in (l : Filter ι), ((D n).restrict (ball x ρ)).IsSmooth ∧ IsSmoothUnitaryOn (g n) (ball x ρ) := by
  obtain ⟨ρ0, h0, hb⟩ := Metric.isOpen_iff.1 hG.frame_isSmoothOn.isOpen x hx
  obtain ⟨ρ1, h1, hok⟩ := hG.eventuallySmoothLocally x hx
  obtain ⟨ρ2, h2, hu⟩ := hG.eventuallyUnitaryLocally x hx
  refine ⟨min ρ0 (min ρ1 ρ2), lt_min h0 (lt_min h1 h2), (ball_subset_ball (min_le_left _ _)).trans hb, ?_⟩
  filter_upwards [hok, hu] with n hn hn'
  exact ⟨isSmooth_restrict_of_subset hn (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))) isOpen_ball,
    isSmoothUnitaryOn_mono hn' (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)))⟩

theorem gaugeTransform_invariants_of_isSmoothUnitaryOn [Fact GaugeInvarianceProperties] (τ : GaugeFactor r s → ℝ) (hP : P.IsQuaternionicUnitary) {D0 : LocalConfiguration r s V} {B : Set RealFourSpace}
    {h : RealFourSpace → GaugeAmbientAlgebra r s} (hok : (D0.restrict B).IsSmooth) (hu : IsSmoothUnitaryOn h B) : ∀ y ∈ B,
    (∀ d t, (D0.applyGaugeTransform P h).BackgroundJetBound P τ d y t ↔ D0.BackgroundJetBound P τ d y t) ∧
    (∀ k, (D0.applyGaugeTransform P h).jetNormSq P k y = D0.jetNormSq P k y) ∧ ‖(D0.applyGaugeTransform P h).spinor y‖ = ‖D0.spinor y‖ ∧
    (∀ a, (D0.applyGaugeTransform P h).curvatureResidual P τ a y = InfinitesimalGaugeAlgebra.adjointAction (h y) (D0.curvatureResidual P τ a y)) ∧
    P.chiralOperator D0.frame (D0.applyGaugeTransform P h).potential (D0.applyGaugeTransform P h).spinor y = P.groupAction (h y) (P.chiralOperator D0.frame D0.potential D0.spinor y) ∧
    (D0.applyGaugeTransform P h).chiralSecondOrderResidual P y = P.groupAction (h y) (D0.chiralSecondOrderResidual P y) := by
  intro y hy
  obtain ⟨-, H⟩ := (Fact.out : GaugeInvarianceProperties) r s V P τ hP (D0.restrict B) h hok hu
  obtain ⟨h1, -, h3, h4, h5, h6, h7⟩ := H y hy
  refine ⟨fun d t => ?_, h3, h4, h5, h6, h7⟩
  have := h1 d t
  rw [backgroundJetBound_restrict_iff] at this
  exact (backgroundJetBound_restrict_iff P τ (D0.applyGaugeTransform P h) B d y t).symm.trans this

theorem fieldStrength_gaugeTransform_eq_adjointAction [Fact CurvatureGaugeCovariant] {D0 : LocalConfiguration r s V} {B : Set RealFourSpace} {h : RealFourSpace → GaugeAmbientAlgebra r s}
    (hok : (D0.restrict B).IsSmooth) (hu : IsSmoothUnitaryOn h B) :
    (∀ y ∈ B, ∀ i j, (D0.applyGaugeTransform P h).fieldStrengthComponent i j y = InfinitesimalGaugeAlgebra.adjointAction (h y) (D0.fieldStrengthComponent i j y)) ∧
    (∀ y ∈ B, ∀ ξ, ‖InfinitesimalGaugeAlgebra.adjointAction (h y) ξ‖ = ‖ξ‖) := by
  obtain ⟨-, h2, -, -, -, h6, -⟩ := (Fact.out : CurvatureGaugeCovariant) r s D0.frame B D0.potential h hok.frame_isSmoothOn hok.potential_contDiffOn hu
  exact ⟨h2, h6⟩

variable [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure]

theorem tendstoSmoothLocally_jetNormSq [Fact EquationsPassToSmoothLimit] [Fact GaugeInvarianceProperties] (τ : GaugeFactor r s → ℝ) (hP : P.IsQuaternionicUnitary)
    (hG : ConvergesAfterGauge P (l : Filter ι) D g D') (k : ℕ) :
    TendstoSmoothLocally (l : Filter ι) D'.domain (fun n => (D n).jetNormSq P k) (D'.jetNormSq P k) := by
  have hL := (Fact.out : EquationsPassToSmoothLimit) r s V P τ hP ι l (fun n => (D n).applyGaugeTransform P (g n)) D' hG.frame_isSmoothOn hG.tendsto_frame hG.tendsto_potential hG.tendsto_spinor
  refine tendstoSmoothLocally_of_eventuallyEq_locally (hL.2.2.2.2.1 k) fun x hx => ?_
  obtain ⟨ρ, hρ, -, hev⟩ := exists_ball_eventually_isSmooth_isSmoothUnitaryOn hG hx
  exact ⟨ρ, hρ, hev.mono fun n hn y hy => ((gaugeTransform_invariants_of_isSmoothUnitaryOn τ hP hn.1 hn.2 y hy).2.1 k).symm⟩

theorem eventuallyJetBoundedLocally_of_convergesAfterGauge [Fact EquationsPassToSmoothLimit] [Fact GaugeInvarianceProperties] (τ : GaugeFactor r s → ℝ) (hP : P.IsQuaternionicUnitary)
    (hG : ConvergesAfterGauge P (l : Filter ι) D g D') : EventuallyJetBoundedLocally P (l : Filter ι) D D'.domain := by
  intro x hx
  obtain ⟨ρ, hρ, hsub, hev⟩ := exists_ball_eventually_isSmooth_isSmoothUnitaryOn hG hx
  have hK : closedBall x (ρ / 2) ⊆ D'.domain := (closedBall_subset_ball (by linarith)).trans hsub
  have hbK : ball x (ρ / 2) ⊆ ball x ρ := ball_subset_ball (by linarith)
  refine ⟨ρ / 2, by positivity, fun d => ?_⟩
  have hB : ∀ k, ∃ B, ∀ᶠ n in (l : Filter ι), ∀ y ∈ ball x (ρ / 2), (D n).jetNormSq P k y ≤ B := by
    intro k
    obtain ⟨B, hB⟩ := exists_eventually_norm_le_of_tendstoSmoothLocally (tendstoSmoothLocally_jetNormSq τ hP hG k) hK (isCompact_closedBall _ _)
    refine ⟨B, hB.mono fun n hn y hy => ?_⟩
    have := hn y (ball_subset_closedBall hy)
    rw [Real.norm_eq_abs] at this
    exact (le_abs_self _).trans this
  obtain ⟨BΦ, hBΦ⟩ := exists_eventually_norm_le_of_tendstoSmoothLocally hG.tendsto_spinor hK (isCompact_closedBall _ _)
  choose Bk hBk using hB
  refine ⟨1 + |BΦ| + ∑ k ∈ Finset.range (d + 1), Real.sqrt |Bk k|, ?_⟩
  have hall := (Filter.eventually_all_finset (Finset.range (d + 1))).2 (fun k _ => hBk k)
  filter_upwards [hall, hBΦ, hev] with n hn hnΦ hn'
  intro y hy
  set t := 1 + |BΦ| + ∑ k ∈ Finset.range (d + 1), Real.sqrt |Bk k| with ht
  have hS := Finset.sum_nonneg (fun k (_ : k ∈ Finset.range (d + 1)) => Real.sqrt_nonneg |Bk k|)
  have ht1 : 1 ≤ t := by have := abs_nonneg BΦ; linarith
  have hsq : ∀ k ≤ d, ∀ v : ℝ, v ^ 2 ≤ (D n).jetNormSq P k y → v ≤ t := by
    intro k hk v h
    have h1 : |v| ≤ Real.sqrt |Bk k| :=
      Real.abs_le_sqrt (h.trans ((hn k (Finset.mem_range.2 (by omega)) y hy).trans (le_abs_self _)))
    have h2 : Real.sqrt |Bk k| ≤ ∑ k ∈ Finset.range (d + 1), Real.sqrt |Bk k| :=
      Finset.single_le_sum (f := fun k => Real.sqrt |Bk k|) (fun k _ => Real.sqrt_nonneg _)
        (Finset.mem_range.2 (by omega))
    have := abs_nonneg BΦ
    linarith [le_abs_self v]
  have hpow : ∀ m, m ≠ 0 → t ≤ t ^ m := fun m hm => le_self_pow₀ ht1 hm
  refine ⟨fun i j I hI => ?_, fun I hI => ?_⟩
  · exact (hsq I.length (by omega) _ (norm_deriv_fieldStrength_sq_le_jetNormSq P (D n) i j I y)).trans (hpow _ (by omega))
  · rcases hI' : I.length with _ | k
    · have hnil : I = [] := List.eq_nil_of_length_eq_zero hI'
      subst hnil
      have e1 := (gaugeTransform_invariants_of_isSmoothUnitaryOn τ hP hn'.1 hn'.2 y (hbK hy)).2.2.1
      have e2 := hnΦ y (ball_subset_closedBall hy)
      have e3 : ‖(D n).spinor y‖ ≤ t := by
        have := abs_nonneg BΦ; have := le_abs_self BΦ
        simp only [LocalConfiguration.applyGaugeTransform] at e1 e2
        linarith
      simpa [iteratedCovariantDerivAlong] using e3
    · exact (hsq k (by omega) _ (norm_deriv_spinor_sq_le_jetNormSq P (D n) I y k hI')).trans (hpow _ (by omega))

end GaugeInvariantConvergence
end MonopoleEquations
