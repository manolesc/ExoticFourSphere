import MonopoleEquations.BubblingCompactness.LocalConfigurationEnergy
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace FieldJetEstimates
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem jetsBoundedByScale_mono {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {e : Frame}
    {Γ : Connection W} {u : RealFourSpace → W} {w d : ℕ} {x : RealFourSpace} {t t' : ℝ} (h0 : 0 ≤ t) (h : t ≤ t')
    (H : JetsBoundedByScale e Γ u w d x t) : JetsBoundedByScale e Γ u w d x t' :=
  fun I hI => (H I hI).trans (pow_le_pow_left₀ h0 h _)

theorem backgroundJetBound_mono {P : QuaternionicRepresentation r s V} {τ : GaugeFactor r s → ℝ} {D : LocalConfiguration r s V} {d : ℕ} {x : RealFourSpace} {t t' : ℝ}
    (h : t ≤ t') (H : D.BackgroundJetBound P τ d x t) : D.BackgroundJetBound P τ d x t' :=
  ⟨H.nonneg.trans h, fun i j k => jetsBoundedByScale_mono H.nonneg h (H.structureCoeff_jetLe i j k),
    fun a => jetsBoundedByScale_mono H.nonneg h (H.curvatureResidual_jetLe a), jetsBoundedByScale_mono H.nonneg h H.chiralSecondOrderResidual_jetLe⟩

theorem fieldJetNormSq_nonneg (P : QuaternionicRepresentation r s V) (D : LocalConfiguration r s V) (y : RealFourSpace) : 0 ≤ D.jetNormSq P 0 y := by
  unfold LocalConfiguration.jetNormSq iteratedCovariantDerivNormSq
  positivity

theorem le_double_sum_of_nonneg (f : Fin 4 → Fin 4 → ℝ) (hf : ∀ i j, 0 ≤ f i j) (i j : Fin 4) :
    f i j ≤ ∑ i', ∑ j', f i' j' :=
  (Finset.single_le_sum (f := f i) (fun j' _ => hf i j') (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i' => ∑ j', f i' j')
      (fun i' _ => Finset.sum_nonneg fun j' _ => hf i' j') (Finset.mem_univ i))

theorem iteratedCovariantDerivNormSq_nonneg {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (e : Frame)
    (Γ : Connection W) (k : ℕ) (u : RealFourSpace → W) (y : RealFourSpace) : 0 ≤ iteratedCovariantDerivNormSq e Γ k u y :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem sq_norm_fieldStrength_le_jetNormSq (P : QuaternionicRepresentation r s V) (D : LocalConfiguration r s V) (y : RealFourSpace) (i j : Fin 4) :
    ‖D.fieldStrengthComponent i j y‖ ^ 2 ≤ D.jetNormSq P 0 y := by
  have h1 : ‖D.fieldStrengthComponent i j y‖ ^ 2 = iteratedCovariantDerivNormSq D.frame (adjointConnection D.potential) 0 (D.fieldStrengthComponent i j) y := by
    simp [iteratedCovariantDerivNormSq, iteratedCovariantDerivAlong]
  have h2 := le_double_sum_of_nonneg (fun i' j' => iteratedCovariantDerivNormSq D.frame (adjointConnection D.potential) 0 (D.fieldStrengthComponent i' j') y)
    (fun _ _ => iteratedCovariantDerivNormSq_nonneg _ _ _ _ _) i j
  have h4 : 0 ≤ iteratedCovariantDerivNormSq D.frame (P.gaugeConnection D.potential) (0 + 1) D.spinor y := iteratedCovariantDerivNormSq_nonneg _ _ _ _ _
  unfold LocalConfiguration.jetNormSq
  linarith

theorem sq_norm_covDeriv_spinor_le_jetNormSq (P : QuaternionicRepresentation r s V) (D : LocalConfiguration r s V) (y : RealFourSpace) (i : Fin 4) :
    ‖iteratedCovariantDerivAlong D.frame (P.gaugeConnection D.potential) [i] D.spinor y‖ ^ 2 ≤ D.jetNormSq P 0 y := by
  have h1 : ‖iteratedCovariantDerivAlong D.frame (P.gaugeConnection D.potential) [i] D.spinor y‖ ^ 2 ≤ iteratedCovariantDerivNormSq D.frame (P.gaugeConnection D.potential) (0 + 1) D.spinor y := by
    have := Finset.single_le_sum
      (f := fun I : Fin (0 + 1) → Fin 4 => ‖iteratedCovariantDerivAlong D.frame (P.gaugeConnection D.potential) (List.ofFn I) D.spinor y‖ ^ 2)
      (fun _ _ => by positivity) (Finset.mem_univ fun _ => i)
    simpa [iteratedCovariantDerivNormSq] using this
  have h2 : 0 ≤ ∑ i', ∑ j', iteratedCovariantDerivNormSq D.frame (adjointConnection D.potential) 0 (D.fieldStrengthComponent i' j') y :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => iteratedCovariantDerivNormSq_nonneg _ _ _ _ _
  unfold LocalConfiguration.jetNormSq
  linarith

theorem le_sq_of_sq_le_pow_four {a t : ℝ} (h : a ^ 2 ≤ t ^ 4) (ha : 0 ≤ a) : a ≤ t ^ 2 := by
  have : a ^ 2 ≤ (t ^ 2) ^ 2 := by nlinarith [h]
  exact (pow_le_pow_iff_left₀ ha (by positivity) two_ne_zero).1 this

theorem fieldJetBound_of_norm_le_of_jetNormSq_le {P : QuaternionicRepresentation r s V} {D : LocalConfiguration r s V} {y : RealFourSpace} {t : ℝ}
    (hΦ : ‖D.spinor y‖ ≤ t) (hu : D.jetNormSq P 0 y ≤ t ^ 4) : D.FieldJetBound P 2 y t := by
  refine ⟨fun i j I hI => ?_, fun I hI => ?_⟩
  · have hI0 : I = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hI0
    simpa [iteratedCovariantDerivAlong] using le_sq_of_sq_le_pow_four ((sq_norm_fieldStrength_le_jetNormSq P D y i j).trans hu) (norm_nonneg _)
  · match I, hI with
    | [], _ => simpa [iteratedCovariantDerivAlong] using hΦ
    | [i], _ =>
      simpa using le_sq_of_sq_le_pow_four ((sq_norm_covDeriv_spinor_le_jetNormSq P D y i).trans hu) (norm_nonneg _)
    | _ :: _ :: _, h => simp at h

theorem max_pow_six_le_add (a b : ℝ) : max a b ^ 6 ≤ a ^ 6 + b ^ 6 := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]; have : 0 ≤ a ^ 6 := by positivity
    linarith
  · rw [max_eq_left h]; have : 0 ≤ b ^ 6 := by positivity
    linarith

theorem sqrt_sqrt_pow_six {u : ℝ} (hu : 0 ≤ u) : (√(√u)) ^ 6 = u * √u := by
  have h1 : (√(√u)) ^ 2 = √u := Real.sq_sqrt (Real.sqrt_nonneg u)
  have h2 : (√u) ^ 2 = u := Real.sq_sqrt hu
  calc (√(√u)) ^ 6 = ((√(√u)) ^ 2) ^ 3 := by ring
    _ = (√u) ^ 2 * √u := by rw [h1]; ring
    _ = u * √u := by rw [h2]

theorem sqrt_sqrt_pow_four {u : ℝ} (hu : 0 ≤ u) : (√(√u)) ^ 4 = u := by
  have h1 : (√(√u)) ^ 2 = √u := Real.sq_sqrt (Real.sqrt_nonneg u)
  have h2 : (√u) ^ 2 = u := Real.sq_sqrt hu
  calc (√(√u)) ^ 4 = ((√(√u)) ^ 2) ^ 2 := by ring
    _ = u := by rw [h1, h2]

end FieldJetEstimates

open FieldJetEstimates in
theorem fieldEpsilonRegularity_holds [Fact SubsolutionEpsilonRegularity] [Fact JetNormSqSecondDerivLowerBound] : FieldEpsilonRegularity := by
  intro r s V _ _ _ P τ hP K
  obtain ⟨C₁, hC₁, hB⟩ := (Fact.out : JetNormSqSecondDerivLowerBound) r s V P τ hP 0 1 one_pos
  obtain ⟨ε, C₂, hε, hC₂, hH⟩ := (Fact.out : SubsolutionEpsilonRegularity) K C₁
  refine ⟨ε, C₂ * (C₁ + 1), hε, by positivity, ?_⟩
  intro D x ρ κ hD hρ hρ1 hsub hK hbg hint hen
  have hxb : x ∈ ball x ρ := mem_ball_self hρ
  have hκ : 0 ≤ κ := (hbg x hxb).1.nonneg
  obtain ⟨hsm, hpt⟩ := hB D hD
  have hes : D.frame.IsSmoothOn (ball x ρ) :=
    ⟨isOpen_ball, hD.frame_isSmoothOn.contDiffOn.mono hsub, fun y hy => hD.frame_isSmoothOn.isInvertible y (hsub hy)⟩
  have hlap : ∀ y ∈ ball x ρ, 0 ≤ D.jetNormSq P 0 y ∧
      -(C₁ * κ ^ 6 + C₁ * (D.jetNormSq P 0 y * √(D.jetNormSq P 0 y))) ≤ frameSumSecondDeriv D.frame (D.jetNormSq P 0) y := by
    intro y hy
    have hu := fieldJetNormSq_nonneg P D y
    refine ⟨hu, ?_⟩
    set t := max κ (√(√(D.jetNormSq P 0 y))) with ht
    have hκt : κ ≤ t := le_max_left _ _
    have ht0 : 0 ≤ t := hκ.trans hκt
    have hbt : D.BackgroundJetBound P τ 3 y t := backgroundJetBound_mono hκt (hbg y hy).1
    have hjt : D.FieldJetBound P 2 y t := by
      refine fieldJetBound_of_norm_le_of_jetNormSq_le ((hbg y hy).2.trans hκt) ?_
      calc D.jetNormSq P 0 y = (√(√(D.jetNormSq P 0 y))) ^ 4 := (sqrt_sqrt_pow_four hu).symm
        _ ≤ t ^ 4 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) _
    have h1 := ((hpt y (hsub hy)).2 t hbt hjt).1
    have h2 : t ^ 6 ≤ κ ^ 6 + D.jetNormSq P 0 y * √(D.jetNormSq P 0 y) := by
      have := max_pow_six_le_add κ (√(√(D.jetNormSq P 0 y)))
      rwa [sqrt_sqrt_pow_six hu] at this
    have h3 : 0 ≤ D.jetNormSq P (0 + 1) y := by
      unfold LocalConfiguration.jetNormSq iteratedCovariantDerivNormSq
      positivity
    have h4 := mul_le_mul_of_nonneg_left h2 hC₁.le
    norm_num at h1
    nlinarith
  have hfin := hH D.frame (D.jetNormSq P 0) x ρ (C₁ * κ ^ 6) hρ hρ1 (by positivity) hes hK
    (hsm.mono hsub) hint hlap hen
  have hE : 0 ≤ D.energy P (ball x ρ) / ρ ^ 4 := by
    refine div_nonneg ?_ (by positivity)
    exact setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun y => fieldJetNormSq_nonneg P D y)
  have hEq : (∫ y in ball x ρ, D.jetNormSq P 0 y) = D.energy P (ball x ρ) := rfl
  rw [hEq] at hfin
  have ha : 0 ≤ κ ^ 6 * ρ ^ 2 := by positivity
  have hmain : C₁ * κ ^ 6 * ρ ^ 2 + D.energy P (ball x ρ) / ρ ^ 4 ≤
      (C₁ + 1) * (κ ^ 6 * ρ ^ 2 + D.energy P (ball x ρ) / ρ ^ 4) := by
    nlinarith [mul_nonneg hC₁.le hE]
  calc D.jetNormSq P 0 x ≤ C₂ * (C₁ * κ ^ 6 * ρ ^ 2 + D.energy P (ball x ρ) / ρ ^ 4) := hfin
    _ ≤ C₂ * ((C₁ + 1) * (κ ^ 6 * ρ ^ 2 + D.energy P (ball x ρ) / ρ ^ 4)) :=
      mul_le_mul_of_nonneg_left hmain hC₂.le
    _ = C₂ * (C₁ + 1) * (κ ^ 6 * ρ ^ 2 + D.energy P (ball x ρ) / ρ ^ 4) := by ring

instance instFactFieldEpsilonRegularity [Fact SubsolutionEpsilonRegularity] [Fact JetNormSqSecondDerivLowerBound] : Fact FieldEpsilonRegularity :=
  ⟨fieldEpsilonRegularity_holds⟩

end MonopoleEquations
