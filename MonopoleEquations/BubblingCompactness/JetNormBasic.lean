import MonopoleEquations.BubblingCompactness.LocalConfigurationEnergy
open scoped ContDiff
open Metric Set
noncomputable section
namespace MonopoleEquations
namespace JetBoundInduction

theorem directionalDeriv_const_mul (e : Frame) (a : ℝ) (f : RealFourSpace → ℝ) (i : Fin 4) :
    e.directionalDeriv i (fun y => a * f y) = fun y => a * e.directionalDeriv i f y := by
  funext x
  have h := fderiv_const_smul_field (𝕜 := ℝ) (f := f) a
  have h2 : (fun y => a * f y) = a • f := by funext y; simp
  simp only [Frame.directionalDeriv, h2, h, Pi.smul_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]

theorem frameSumSecondDeriv_const_mul (e : Frame) (a : ℝ) (f : RealFourSpace → ℝ) (x : RealFourSpace) :
    frameSumSecondDeriv e (fun y => a * f y) x = a * frameSumSecondDeriv e f x := by
  simp only [frameSumSecondDeriv, directionalDeriv_const_mul, Finset.mul_sum]

theorem frameGradientSq_const_mul (e : Frame) (a : ℝ) (f : RealFourSpace → ℝ) (x : RealFourSpace) :
    frameGradientSq e (fun y => a * f y) x = a ^ 2 * frameGradientSq e f x := by
  simp only [frameGradientSq, directionalDeriv_const_mul, Finset.mul_sum, mul_pow]

theorem frameBoundedOn_mono {e : Frame} {S S' : Set RealFourSpace} {k : ℕ} {K : ℝ} (h : FrameBoundedOn e S k K)
    (hS : S' ⊆ S) : FrameBoundedOn e S' k K := fun x hx => h x (hS hx)

theorem isSmoothOn_ball_of_subset {e : Frame} {U : Set RealFourSpace} {y : RealFourSpace} {r : ℝ} (h : e.IsSmoothOn U)
    (hS : ball y r ⊆ U) : e.IsSmoothOn (ball y r) :=
  ⟨isOpen_ball, h.contDiffOn.mono hS, fun x hx => h.isInvertible x (hS hx)⟩

section
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem jetsBoundedByScale_mono {e : Frame} {Γ : Connection W} {u : RealFourSpace → W} {w d : ℕ} {x : RealFourSpace} {t T : ℝ}
    (h : JetsBoundedByScale e Γ u w d x t) (ht : 0 ≤ t) (hT : t ≤ T) : JetsBoundedByScale e Γ u w d x T :=
  fun I hI => (h I hI).trans (pow_le_pow_left₀ ht hT _)

theorem iteratedCovariantDerivNormSq_nonneg (e : Frame) (Γ : Connection W) (k : ℕ) (u : RealFourSpace → W) (x : RealFourSpace) :
    0 ≤ iteratedCovariantDerivNormSq e Γ k u x := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem sq_norm_le_iteratedCovariantDerivNormSq (e : Frame) (Γ : Connection W) (u : RealFourSpace → W) (I : List (Fin 4)) (x : RealFourSpace) :
    ‖iteratedCovariantDerivAlong e Γ I u x‖ ^ 2 ≤ iteratedCovariantDerivNormSq e Γ I.length u x := by
  unfold iteratedCovariantDerivNormSq
  have hI : List.ofFn I.get = I := List.ofFn_get I
  calc ‖iteratedCovariantDerivAlong e Γ I u x‖ ^ 2 = ‖iteratedCovariantDerivAlong e Γ (List.ofFn I.get) u x‖ ^ 2 := by rw [hI]
    _ ≤ _ := Finset.single_le_sum (f := fun J : Fin I.length → Fin 4 => ‖iteratedCovariantDerivAlong e Γ (List.ofFn J) u x‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ I.get)
end

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem backgroundJetBound_mono_scale {P : QuaternionicRepresentation r s V} {τ : GaugeFactor r s → ℝ} {D : LocalConfiguration r s V} {d : ℕ} {x : RealFourSpace} {t T : ℝ}
    (h : D.BackgroundJetBound P τ d x t) (hT : t ≤ T) : D.BackgroundJetBound P τ d x T :=
  ⟨h.nonneg.trans hT, fun i j k => jetsBoundedByScale_mono (h.structureCoeff_jetLe i j k) h.nonneg hT,
    fun a => jetsBoundedByScale_mono (h.curvatureResidual_jetLe a) h.nonneg hT, jetsBoundedByScale_mono h.chiralSecondOrderResidual_jetLe h.nonneg hT⟩

theorem backgroundJetBound_mono_order {P : QuaternionicRepresentation r s V} {τ : GaugeFactor r s → ℝ} {D : LocalConfiguration r s V} {d d' : ℕ} {x : RealFourSpace} {t : ℝ}
    (h : D.BackgroundJetBound P τ d x t) (hd : d' ≤ d) : D.BackgroundJetBound P τ d' x t :=
  ⟨h.nonneg, fun i j k I hI => h.structureCoeff_jetLe i j k I (by omega), fun a I hI => h.curvatureResidual_jetLe a I (by omega),
    fun I hI => h.chiralSecondOrderResidual_jetLe I (by omega)⟩

theorem jetNormSq_nonneg (P : QuaternionicRepresentation r s V) (D : LocalConfiguration r s V) (k : ℕ) (x : RealFourSpace) : 0 ≤ D.jetNormSq P k x :=
  add_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => iteratedCovariantDerivNormSq_nonneg _ _ _ _ _)
    (iteratedCovariantDerivNormSq_nonneg _ _ _ _ _)

theorem sq_norm_fieldStrength_le_jetNormSq (P : QuaternionicRepresentation r s V) (D : LocalConfiguration r s V) (a b : Fin 4) (I : List (Fin 4)) (x : RealFourSpace) :
    ‖iteratedCovariantDerivAlong D.frame (adjointConnection D.potential) I (D.fieldStrengthComponent a b) x‖ ^ 2 ≤ D.jetNormSq P I.length x := by
  refine (sq_norm_le_iteratedCovariantDerivNormSq _ _ _ I x).trans ?_
  unfold LocalConfiguration.jetNormSq
  refine le_add_of_le_of_nonneg ?_ (iteratedCovariantDerivNormSq_nonneg _ _ _ _ _)
  refine le_trans ?_ (Finset.single_le_sum (f := fun a' => ∑ j, iteratedCovariantDerivNormSq D.frame (adjointConnection D.potential) I.length (D.fieldStrengthComponent a' j) x)
    (fun _ _ => Finset.sum_nonneg fun _ _ => iteratedCovariantDerivNormSq_nonneg _ _ _ _ _) (Finset.mem_univ a))
  exact Finset.single_le_sum (f := fun j => iteratedCovariantDerivNormSq D.frame (adjointConnection D.potential) I.length (D.fieldStrengthComponent a j) x)
    (fun _ _ => iteratedCovariantDerivNormSq_nonneg _ _ _ _ _) (Finset.mem_univ b)

theorem sq_norm_spinor_le_jetNormSq (P : QuaternionicRepresentation r s V) (D : LocalConfiguration r s V) (i : Fin 4) (I : List (Fin 4)) (x : RealFourSpace) :
    ‖iteratedCovariantDerivAlong D.frame (P.gaugeConnection D.potential) (i :: I) D.spinor x‖ ^ 2 ≤ D.jetNormSq P I.length x := by
  refine (sq_norm_le_iteratedCovariantDerivNormSq _ _ _ (i :: I) x).trans ?_
  unfold LocalConfiguration.jetNormSq
  rw [List.length_cons]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => iteratedCovariantDerivNormSq_nonneg _ _ _ _ _)

theorem fieldJetBound_of_jetNormSq_le {P : QuaternionicRepresentation r s V} {D : LocalConfiguration r s V} {d : ℕ} {x : RealFourSpace} {T : ℝ} (hT : 0 ≤ T)
    (hΦ : ‖D.spinor x‖ ≤ T) (h : ∀ n, n + 2 ≤ d → D.jetNormSq P n x ≤ T ^ (2 * n + 4)) : D.FieldJetBound P d x T := by
  refine ⟨fun a b I hI => ?_, fun I hI => ?_⟩
  · have h1 := sq_norm_fieldStrength_le_jetNormSq P D a b I x
    have h2 := h I.length (by omega)
    have h3 : ‖iteratedCovariantDerivAlong D.frame (adjointConnection D.potential) I (D.fieldStrengthComponent a b) x‖ ^ 2 ≤ (T ^ (I.length + 2)) ^ 2 := by
      calc _ ≤ _ := h1
        _ ≤ _ := h2
        _ = _ := by ring
    exact (sq_le_sq₀ (norm_nonneg _) (pow_nonneg hT _)).1 h3
  · rcases I with _ | ⟨i, I⟩
    · simpa [iteratedCovariantDerivAlong] using hΦ
    · have h1 := sq_norm_spinor_le_jetNormSq P D i I x
      have h2 := h I.length (by simp at hI; omega)
      have h3 : ‖iteratedCovariantDerivAlong D.frame (P.gaugeConnection D.potential) (i :: I) D.spinor x‖ ^ 2 ≤ (T ^ ((i :: I).length + 1)) ^ 2 := by
        calc _ ≤ _ := h1
          _ ≤ _ := h2
          _ = _ := by simp only [List.length_cons]; ring
      exact (sq_le_sq₀ (norm_nonneg _) (pow_nonneg hT _)).1 h3

theorem exists_nonneg_pow_eq (a : ℝ) (ha : 0 ≤ a) (n : ℕ) (hn : n ≠ 0) : ∃ σ : ℝ, 0 ≤ σ ∧ σ ^ n = a :=
  ⟨a ^ ((n : ℝ)⁻¹), Real.rpow_nonneg ha _, Real.rpow_inv_natCast_pow ha hn⟩

theorem exists_pow_succ_succ_eq_sq (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) (j : ℕ) :
    ∃ s : ℝ, 0 < s ∧ t ≤ s ∧ s ≤ 1 ∧ s ^ (j + 2) = t ^ 2 := by
  obtain ⟨σ, hσ0, hσ⟩ := exists_nonneg_pow_eq (t ^ 2) (by positivity) (j + 2) (by omega)
  have hpos : 0 < σ := by
    rcases hσ0.lt_or_eq with h | h
    · exact h
    · rw [← h, zero_pow (by omega)] at hσ; nlinarith
  refine ⟨σ, hpos, ?_, ?_, hσ⟩
  · by_contra hc
    push Not at hc
    have h1 : σ ^ (j + 2) < t ^ (j + 2) := pow_lt_pow_left₀ hc hσ0 (by omega)
    have h2 : t ^ (j + 2) ≤ t ^ 2 := pow_le_pow_of_le_one ht.le ht1 (by omega)
    linarith
  · have : σ ^ (j + 2) ≤ 1 := by rw [hσ]; nlinarith
    exact (pow_le_one_iff_of_nonneg hσ0 (by omega)).1 this

theorem max_pow_le_pow_add_pow (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) : max a b ^ n ≤ a ^ n + b ^ n := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]; linarith [pow_nonneg ha n]
  · rw [max_eq_left h]; linarith [pow_nonneg hb n]

end JetBoundInduction
end MonopoleEquations
