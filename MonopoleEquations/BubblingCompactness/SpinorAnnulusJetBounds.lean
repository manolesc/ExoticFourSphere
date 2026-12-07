import MonopoleEquations.BubblingCompactness.LocalConfigurationEnergy
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace SpinorAnnulusEnergy

section
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem iteratedCovariantDerivNormSq_one (e : Frame) (Γ : Connection W) (u : RealFourSpace → W) (x : RealFourSpace) :
    iteratedCovariantDerivNormSq e Γ 1 u x = ∑ i, ‖covariantDerivAlong e Γ i u x‖ ^ 2 := by
  unfold iteratedCovariantDerivNormSq
  exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 4)) _ _ (fun I => by
    simp [List.ofFn_succ, iteratedCovariantDerivAlong])

theorem iteratedCovariantDerivNormSq_zero (e : Frame) (Γ : Connection W) (u : RealFourSpace → W) (x : RealFourSpace) :
    iteratedCovariantDerivNormSq e Γ 0 u x = ‖u x‖ ^ 2 := by
  simp [iteratedCovariantDerivNormSq, iteratedCovariantDerivAlong]

theorem jetsBoundedByScale_mono {e : Frame} {Γ : Connection W} {u : RealFourSpace → W} {w d : ℕ} {x : RealFourSpace} {t T : ℝ}
    (h : JetsBoundedByScale e Γ u w d x t) (ht : 0 ≤ t) (htT : t ≤ T) : JetsBoundedByScale e Γ u w d x T :=
  fun I hI => (h I hI).trans (pow_le_pow_left₀ ht htT _)
end

theorem pow_three_le_mul_pow_four_add_inv_pow {s b : ℝ} (hs : 0 ≤ s) (hb : 0 < b) : s ^ 3 ≤ b * s ^ 4 + b⁻¹ ^ 3 := by
  rcases le_or_gt s b⁻¹ with h | h
  · have := pow_le_pow_left₀ hs h 3
    nlinarith [mul_nonneg hb.le (pow_nonneg hs 4)]
  · have h1 : 1 < b * s := by
      have := mul_lt_mul_of_pos_left h hb
      rwa [mul_inv_cancel₀ hb.ne'] at this
    have h3 : 0 ≤ s ^ 3 := pow_nonneg hs 3
    have : s ^ 3 ≤ b * s ^ 4 := by nlinarith
    nlinarith [pow_nonneg (inv_nonneg.2 hb.le) 3]

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (P : QuaternionicRepresentation r s V) (τ : GaugeFactor r s → ℝ) (D : LocalConfiguration r s V)

theorem iteratedCovariantDerivNormSq_one_spinor_le_jetNormSq (x : RealFourSpace) : iteratedCovariantDerivNormSq D.frame (P.gaugeConnection D.potential) 1 D.spinor x ≤ D.jetNormSq P 0 x := by
  unfold LocalConfiguration.jetNormSq
  have : 0 ≤ ∑ i, ∑ j, iteratedCovariantDerivNormSq D.frame (adjointConnection D.potential) 0 (D.fieldStrengthComponent i j) x :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

theorem norm_fieldStrength_sq_le_jetNormSq_zero (x : RealFourSpace) (i j : Fin 4) : ‖D.fieldStrengthComponent i j x‖ ^ 2 ≤ D.jetNormSq P 0 x := by
  unfold LocalConfiguration.jetNormSq
  have h1 : 0 ≤ iteratedCovariantDerivNormSq D.frame (P.gaugeConnection D.potential) 1 D.spinor x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 : iteratedCovariantDerivNormSq D.frame (adjointConnection D.potential) 0 (D.fieldStrengthComponent i j) x ≤ ∑ j', iteratedCovariantDerivNormSq D.frame (adjointConnection D.potential) 0 (D.fieldStrengthComponent i j') x :=
    Finset.single_le_sum (f := fun j' => iteratedCovariantDerivNormSq D.frame (adjointConnection D.potential) 0 (D.fieldStrengthComponent i j') x)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have h3 : ∑ j', iteratedCovariantDerivNormSq D.frame (adjointConnection D.potential) 0 (D.fieldStrengthComponent i j') x ≤
      ∑ i', ∑ j', iteratedCovariantDerivNormSq D.frame (adjointConnection D.potential) 0 (D.fieldStrengthComponent i' j') x :=
    Finset.single_le_sum (f := fun i' => ∑ j', iteratedCovariantDerivNormSq D.frame (adjointConnection D.potential) 0 (D.fieldStrengthComponent i' j') x)
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)
  rw [iteratedCovariantDerivNormSq_zero] at h2
  linarith

theorem le_sq_of_sq_le_pow_four {a t : ℝ} (ha : 0 ≤ a) (_ht : 0 ≤ t) (h : a ^ 2 ≤ t ^ 4) : a ≤ t ^ 2 := by
  have : a ^ 2 ≤ (t ^ 2) ^ 2 := by rw [← pow_mul]; exact h
  exact (pow_le_pow_iff_left₀ ha (by positivity) two_ne_zero).1 this

theorem fieldJetBound_two_of_jetNormSq_zero_le (x : RealFourSpace) (t : ℝ) (ht : 0 ≤ t) (hΦ : ‖D.spinor x‖ ≤ t) (hu : D.jetNormSq P 0 x ≤ t ^ 4) :
    D.FieldJetBound P 2 x t := by
  refine ⟨fun i j I hI => ?_, fun I hI => ?_⟩
  · have : I = [] := List.length_eq_zero_iff.1 (by omega)
    subst this
    simp only [iteratedCovariantDerivAlong, List.length_nil, zero_add]
    exact le_sq_of_sq_le_pow_four (norm_nonneg _) ht ((norm_fieldStrength_sq_le_jetNormSq_zero P D x i j).trans hu)
  · match I, hI with
    | [], _ => simpa [iteratedCovariantDerivAlong] using hΦ
    | [i], _ =>
      simp only [iteratedCovariantDerivAlong, List.length_cons, List.length_nil]
      have h1 : ‖covariantDerivAlong D.frame (P.gaugeConnection D.potential) i D.spinor x‖ ^ 2 ≤ iteratedCovariantDerivNormSq D.frame (P.gaugeConnection D.potential) 1 D.spinor x := by
        rw [iteratedCovariantDerivNormSq_one]
        exact Finset.single_le_sum (f := fun i => ‖covariantDerivAlong D.frame (P.gaugeConnection D.potential) i D.spinor x‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      exact le_sq_of_sq_le_pow_four (norm_nonneg _) ht ((h1.trans (iteratedCovariantDerivNormSq_one_spinor_le_jetNormSq P D x)).trans hu)
    | _ :: _ :: _, h => simp at h

theorem backgroundJetBound_mono (x : RealFourSpace) (κ t : ℝ) (h : D.BackgroundJetBound P τ 3 x κ) (hκt : κ ≤ t) : D.BackgroundJetBound P τ 3 x t :=
  ⟨h.nonneg.trans hκt, fun i j k => jetsBoundedByScale_mono (h.structureCoeff_jetLe i j k) h.nonneg hκt,
    fun a => jetsBoundedByScale_mono (h.curvatureResidual_jetLe a) h.nonneg hκt, jetsBoundedByScale_mono h.chiralSecondOrderResidual_jetLe h.nonneg hκt⟩

theorem exists_bound_of_backgroundJetBound (hJB : JetNormSqSecondDerivLowerBound) [FiniteDimensional ℝ V] (hP : P.IsQuaternionicUnitary) : ∃ C1 : ℝ, 0 < C1 ∧
    ∀ (D : LocalConfiguration r s V), D.IsSmooth → ∀ x ∈ D.domain, ∀ (κ b : ℝ), 0 < b → D.BackgroundJetBound P τ 3 x κ → ‖D.spinor x‖ ≤ κ →
      |⟪D.spinor x, sumCovariantDerivSq D.frame (P.gaugeConnection D.potential) D.spinor x⟫| ≤ κ * C1 * (κ ^ 3 + b * D.jetNormSq P 0 x + b⁻¹ ^ 3) := by
  obtain ⟨C1, hC1, hJ⟩ := hJB r s V P τ hP 0 1 one_pos
  refine ⟨C1, hC1, fun D hD x hx κ b hb hBg hΦ => ?_⟩
  have hκ : 0 ≤ κ := hBg.nonneg
  set u := D.jetNormSq P 0 x with hu_def
  have hu : 0 ≤ u := (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans (iteratedCovariantDerivNormSq_one_spinor_le_jetNormSq P D x)
  set σ := √(√u) with hσ
  have hσ0 : 0 ≤ σ := Real.sqrt_nonneg _
  have hσ4 : σ ^ 4 = u := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hσ, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt hu]
  set t := max κ σ with ht
  have ht0 : 0 ≤ t := hκ.trans (le_max_left _ _)
  have hut : u ≤ t ^ 4 := hσ4 ▸ pow_le_pow_left₀ hσ0 (le_max_right _ _) 4
  have hJet : D.FieldJetBound P 2 x t := fieldJetBound_two_of_jetNormSq_zero_le P D x t ht0 (hΦ.trans (le_max_left _ _)) hut
  have hBg' : D.BackgroundJetBound P τ 3 x t := backgroundJetBound_mono P τ D x κ t hBg (le_max_left _ _)
  have hL : ‖sumCovariantDerivSq D.frame (P.gaugeConnection D.potential) D.spinor x‖ ≤ C1 * t ^ 3 := by
    have := ((hJ D hD).2 x hx).2 t hBg' hJet
    exact this.2
  have ht3 : t ^ 3 ≤ κ ^ 3 + σ ^ 3 := by
    rcases le_total κ σ with h | h
    · rw [ht, max_eq_right h]; nlinarith [pow_nonneg hκ 3]
    · rw [ht, max_eq_left h]; nlinarith [pow_nonneg hσ0 3]
  have hy := pow_three_le_mul_pow_four_add_inv_pow hσ0 hb
  rw [hσ4] at hy
  calc |⟪D.spinor x, sumCovariantDerivSq D.frame (P.gaugeConnection D.potential) D.spinor x⟫| ≤ ‖D.spinor x‖ * ‖sumCovariantDerivSq D.frame (P.gaugeConnection D.potential) D.spinor x‖ :=
        abs_real_inner_le_norm _ _
    _ ≤ κ * (C1 * t ^ 3) := mul_le_mul hΦ hL (norm_nonneg _) hκ
    _ ≤ κ * (C1 * (κ ^ 3 + b * u + b⁻¹ ^ 3)) := by
        apply mul_le_mul_of_nonneg_left _ hκ
        apply mul_le_mul_of_nonneg_left _ hC1.le
        linarith
    _ = κ * C1 * (κ ^ 3 + b * u + b⁻¹ ^ 3) := by ring

end SpinorAnnulusEnergy
end MonopoleEquations
