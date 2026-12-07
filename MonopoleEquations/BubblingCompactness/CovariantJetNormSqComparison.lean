import MonopoleEquations.BubblingCompactness.IteratedCovariantDerivNormSq
open scoped ContDiff Topology RealInnerProductSpace
open Set
noncomputable section
namespace MonopoleEquations
namespace PointwiseCovariantJetEstimates

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem contDiffOn_adjointConnection {U : Set RealFourSpace} {A : GaugePotential r s} (hA : ContDiffOn ℝ ∞ A U) :
    ContDiffOn ℝ ∞ (adjointConnection A) U :=
  contDiffOn_pi.mpr fun i => (InfinitesimalGaugeAlgebra.bracket (r := r) (s := s)).contDiff.comp_contDiffOn
    ((piLpProj (InfinitesimalGaugeAlgebra r s) i).contDiff.comp_contDiffOn hA)

theorem contDiffOn_gaugeConnection (P : QuaternionicRepresentation r s V) {U : Set RealFourSpace} {A : GaugePotential r s} (hA : ContDiffOn ℝ ∞ A U) :
    ContDiffOn ℝ ∞ (P.gaugeConnection A) U :=
  contDiffOn_pi.mpr fun i => P.infinitesimalAction.contDiff.comp_contDiffOn
    ((piLpProj (InfinitesimalGaugeAlgebra r s) i).contDiff.comp_contDiffOn hA)

theorem adjointConnection_isMetricOn {P : QuaternionicRepresentation r s V} (hL : P.BracketIdentities) {U : Set RealFourSpace} {A : GaugePotential r s}
    (hA : ContDiffOn ℝ ∞ A U) : (adjointConnection A).IsMetricOn U :=
  ⟨contDiffOn_adjointConnection hA, fun _ _ _ _ _ => hL.inner_bracket_eq_neg_inner_bracket _ _ _⟩

theorem gaugeConnection_isMetricOn {P : QuaternionicRepresentation r s V} (hL : P.BracketIdentities) {U : Set RealFourSpace} {A : GaugePotential r s}
    (hA : ContDiffOn ℝ ∞ A U) : (P.gaugeConnection A).IsMetricOn U :=
  ⟨contDiffOn_gaugeConnection P hA, fun _ _ _ _ _ => hL.inner_infinitesimalAction_eq_neg _ _ _⟩

section
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
theorem jetsBoundedByScale_of_scale_le {e : Frame} {Γ : Connection W} {u : RealFourSpace → W} {w d : ℕ} {x : RealFourSpace} {t T : ℝ}
    (h : JetsBoundedByScale e Γ u w d x t) (ht : 0 ≤ t) (htT : t ≤ T) : JetsBoundedByScale e Γ u w d x T :=
  fun I hI => (h I hI).trans (pow_le_pow_left₀ ht htT _)

theorem jetsBoundedByScale_succ {e : Frame} {Γ : Connection W} {u : RealFourSpace → W} {w d : ℕ} {x : RealFourSpace} {t T : ℝ}
    (h1 : JetsBoundedByScale e Γ u w d x t) (ht : 0 ≤ t) (htT : t ≤ T)
    (h2 : ∀ I : List (Fin 4), I.length + w = d + 1 → ‖iteratedCovariantDerivAlong e Γ I u x‖ ≤ T ^ (d + 1)) :
    JetsBoundedByScale e Γ u w (d + 1) x T := by
  intro I hI
  rcases Nat.lt_or_ge (I.length + w) (d + 1) with h | h
  · exact jetsBoundedByScale_of_scale_le h1 ht htT I (by omega)
  · have : I.length + w = d + 1 := by omega
    rw [this]; exact h2 I this
end

variable {P : QuaternionicRepresentation r s V} {τ : GaugeFactor r s → ℝ} {D : LocalConfiguration r s V}

theorem backgroundJetBound_of_weight_le {d d' : ℕ} {x : RealFourSpace} {t : ℝ} (h : D.BackgroundJetBound P τ d x t) (hd : d' ≤ d) :
    D.BackgroundJetBound P τ d' x t :=
  ⟨h.nonneg, fun i j k I hI => h.structureCoeff_jetLe i j k I (by omega), fun a I hI => h.curvatureResidual_jetLe a I (by omega),
    fun I hI => h.chiralSecondOrderResidual_jetLe I (by omega)⟩

theorem fieldJetBound_of_weight_le {d d' : ℕ} {x : RealFourSpace} {t : ℝ} (h : D.FieldJetBound P d x t) (hd : d' ≤ d) :
    D.FieldJetBound P d' x t :=
  ⟨fun i j I hI => h.fieldStrength_jetLe i j I (by omega), fun I hI => h.spinor_jetLe I (by omega)⟩

theorem backgroundJetBound_of_scale_le {d : ℕ} {x : RealFourSpace} {t T : ℝ} (h : D.BackgroundJetBound P τ d x t) (htT : t ≤ T) : D.BackgroundJetBound P τ d x T :=
  ⟨h.nonneg.trans htT, fun i j k => jetsBoundedByScale_of_scale_le (h.structureCoeff_jetLe i j k) h.nonneg htT,
    fun a => jetsBoundedByScale_of_scale_le (h.curvatureResidual_jetLe a) h.nonneg htT, jetsBoundedByScale_of_scale_le h.chiralSecondOrderResidual_jetLe h.nonneg htT⟩

theorem normSq_fieldStrength_le_jetNormSq (m : ℕ) (x : RealFourSpace) (i j : Fin 4) :
    iteratedCovariantDerivNormSq D.frame (adjointConnection D.potential) m (D.fieldStrengthComponent i j) x ≤ D.jetNormSq P m x := by
  unfold LocalConfiguration.jetNormSq
  have h1 : iteratedCovariantDerivNormSq D.frame (adjointConnection D.potential) m (D.fieldStrengthComponent i j) x ≤ ∑ j', iteratedCovariantDerivNormSq D.frame (adjointConnection D.potential) m (D.fieldStrengthComponent i j') x :=
    Finset.single_le_sum (f := fun j' => iteratedCovariantDerivNormSq D.frame (adjointConnection D.potential) m (D.fieldStrengthComponent i j') x)
      (fun _ _ => iteratedCovariantDerivNormSq_nonneg _ _ _ _ _) (Finset.mem_univ j)
  have h2 : ∑ j', iteratedCovariantDerivNormSq D.frame (adjointConnection D.potential) m (D.fieldStrengthComponent i j') x ≤
      ∑ i', ∑ j', iteratedCovariantDerivNormSq D.frame (adjointConnection D.potential) m (D.fieldStrengthComponent i' j') x :=
    Finset.single_le_sum (f := fun i' => ∑ j', iteratedCovariantDerivNormSq D.frame (adjointConnection D.potential) m (D.fieldStrengthComponent i' j') x)
      (fun _ _ => Finset.sum_nonneg fun _ _ => iteratedCovariantDerivNormSq_nonneg _ _ _ _ _) (Finset.mem_univ i)
  linarith [iteratedCovariantDerivNormSq_nonneg D.frame (P.gaugeConnection D.potential) (m + 1) D.spinor x]

theorem normSq_spinor_le_jetNormSq (m : ℕ) (x : RealFourSpace) :
    iteratedCovariantDerivNormSq D.frame (P.gaugeConnection D.potential) (m + 1) D.spinor x ≤ D.jetNormSq P m x := by
  unfold LocalConfiguration.jetNormSq
  have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => Finset.sum_nonneg
    fun j (_ : j ∈ Finset.univ) => iteratedCovariantDerivNormSq_nonneg D.frame (adjointConnection D.potential) m (D.fieldStrengthComponent i j) x
  linarith

theorem jetNormSq_nonneg (m : ℕ) (x : RealFourSpace) : 0 ≤ D.jetNormSq P m x :=
  (iteratedCovariantDerivNormSq_nonneg _ _ _ _ _).trans (normSq_spinor_le_jetNormSq m x)

theorem jetBounds_succ_of_jetNormSq_le {k : ℕ} {x : RealFourSpace} {t T : ℝ} (hB : D.BackgroundJetBound P τ (k + 3) x t) (hJ : D.FieldJetBound P (k + 2) x t)
    (htT : t ≤ T) (hT : D.jetNormSq P (k + 1) x ≤ T ^ (2 * k + 6)) :
    D.BackgroundJetBound P τ (k + 3) x T ∧ D.FieldJetBound P (k + 3) x T := by
  have ht := hB.nonneg
  have hT0 : 0 ≤ T := ht.trans htT
  refine ⟨backgroundJetBound_of_scale_le hB htT, fun i j => jetsBoundedByScale_succ (hJ.fieldStrength_jetLe i j) ht htT fun I hI => ?_,
    jetsBoundedByScale_succ hJ.spinor_jetLe ht htT fun I hI => ?_⟩
  · have hl : I.length = k + 1 := by omega
    have h1 := sq_norm_iteratedCovariantDerivAlong_le D.frame (adjointConnection D.potential) (D.fieldStrengthComponent i j) x I
    rw [hl] at h1
    have h2 := normSq_fieldStrength_le_jetNormSq (P := P) (D := D) (k + 1) x i j
    apply le_of_nonneg_of_sq_le_sq (norm_nonneg _) (pow_nonneg hT0 _)
    calc _ ≤ _ := h1.trans (h2.trans hT)
      _ = (T ^ (k + 2 + 1)) ^ 2 := by ring
  · have hl : I.length = k + 1 + 1 := by omega
    have h1 := sq_norm_iteratedCovariantDerivAlong_le D.frame (P.gaugeConnection D.potential) D.spinor x I
    rw [hl] at h1
    have h2 := normSq_spinor_le_jetNormSq (P := P) (D := D) (k + 1) x
    apply le_of_nonneg_of_sq_le_sq (norm_nonneg _) (pow_nonneg hT0 _)
    calc _ ≤ _ := h1.trans (h2.trans hT)
      _ = (T ^ (k + 2 + 1)) ^ 2 := by ring

end PointwiseCovariantJetEstimates
end MonopoleEquations
