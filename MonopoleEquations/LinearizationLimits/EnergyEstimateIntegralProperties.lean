import MonopoleEquations.LinearizationLimits.EnergyEstimateOperatorIdentities
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ShiftedInverseEnergyEstimate

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}

theorem integralProperties_of_fact [h : Fact IntegralPropertiesHold] (G : OrthonormalFrameMetric 𝒜) : G.IntegralProperties := h.out G
theorem isAdmissible_of_fact [h : Fact AtlasPropertiesHold] (𝒜 : FiniteAtlas X) : 𝒜.IsAdmissible := h.out 𝒜

theorem isContinuous_const_mul {h : 𝒜.LocalFamily ℝ} (hh : 𝒜.IsContinuous h) (c : ℝ) : 𝒜.IsContinuous fun a x => c * h a x :=
  ⟨fun a b x hx => by simp only [hh.1 a b x hx], fun a => (hh.2 a).const_smul c⟩

theorem isContinuous_mul {h h' : 𝒜.LocalFamily ℝ} (hh : 𝒜.IsContinuous h) (hh' : 𝒜.IsContinuous h') : 𝒜.IsContinuous fun a x => h a x * h' a x :=
  ⟨fun a b x hx => by simp only [hh.1 a b x hx, hh'.1 a b x hx], fun a => (hh.2 a).mul (hh'.2 a)⟩

theorem isContinuous_add {h h' : 𝒜.LocalFamily ℝ} (hh : 𝒜.IsContinuous h) (hh' : 𝒜.IsContinuous h') : 𝒜.IsContinuous fun a x => h a x + h' a x :=
  ⟨fun a b x hx => by simp only [hh.1 a b x hx, hh'.1 a b x hx], fun a => (hh.2 a).add (hh'.2 a)⟩

theorem integral_eq_sum_mul_of_eqOn [Fact IntegralPropertiesHold] (G : OrthonormalFrameMetric 𝒜) {k : ℕ} (c : Fin k → ℝ) (h : Fin k → 𝒜.LocalFamily ℝ)
    (hh : ∀ i, 𝒜.IsContinuous (h i)) (H : 𝒜.LocalFamily ℝ) (hH : ∀ a, ∀ x ∈ 𝒜.chartTarget a, H a x = ∑ i, c i * h i a x) :
    G.integral H = ∑ i, c i * G.integral (h i) := by
  have hM := integralProperties_of_fact G
  have e1 : G.integral H = G.integral fun a x => ∑ i ∈ Finset.univ, (fun i a x => c i * h i a x) i a x :=
    hM.integral_congr fun a x hx => hH a x hx
  rw [e1, hM.integral_finset_sum Finset.univ fun i _ => isContinuous_const_mul (hh i) (c i)]
  exact Finset.sum_congr rfl fun i _ => hM.integral_const_mul (c i) (h i)

theorem integral_le_add_of_le [Fact IntegralPropertiesHold] (G : OrthonormalFrameMetric 𝒜) {H h₁ h₂ : 𝒜.LocalFamily ℝ} (hH : 𝒜.IsContinuous H) (h1 : 𝒜.IsContinuous h₁)
    (h2 : 𝒜.IsContinuous h₂) (c₁ c₂ : ℝ) (hle : ∀ a, ∀ x ∈ 𝒜.chartTarget a, H a x ≤ c₁ * h₁ a x + c₂ * h₂ a x) :
    G.integral H ≤ c₁ * G.integral h₁ + c₂ * G.integral h₂ := by
  have hM := integralProperties_of_fact G
  have hs : 𝒜.IsContinuous fun a x => c₁ * h₁ a x + c₂ * h₂ a x := isContinuous_add (isContinuous_const_mul h1 c₁) (isContinuous_const_mul h2 c₂)
  refine (hM.integral_mono hH hs hle).trans (le_of_eq ?_)
  have := integral_eq_sum_mul_of_eqOn G ![c₁, c₂] ![h₁, h₂] (fun i => by fin_cases i <;> assumption)
    (fun a x => c₁ * h₁ a x + c₂ * h₂ a x) (fun a x _ => by simp [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ] using this

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V}

theorem volume_eq_of_frame_eq (G G' : OrthonormalFrameMetric 𝒜) (h : G.frame = G'.frame) : G.frameVolumeMeasure = G'.frameVolumeMeasure := by
  unfold OrthonormalFrameMetric.frameVolumeMeasure; rw [h]
theorem integral_eq_of_hasSameSpinTransitions {B B' : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) (h : HasSameSpinTransitions B B') (f : 𝒜.LocalFamily ℝ) :
    (M.ofSameSpinTransitions h).frameGeometry.integral f = M.frameGeometry.integral f := by
  unfold OrthonormalFrameMetric.integral; rw [volume_eq_of_frame_eq (M.ofSameSpinTransitions h).frameGeometry M.frameGeometry rfl]

section
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

theorem isContinuous_inner_of_isSmoothSection [Fact HasSmoothSectionCalculus] (G : OrthonormalFrameMetric 𝒜) {κ : TransitionCocycle 𝒜 W} (hκ : κ.IsOrthogonalCocycle) {u v : 𝒜.LocalFamily W}
    (hu : κ.IsSmoothSection u) (hv : κ.IsSmoothSection v) : 𝒜.IsContinuous fun a x => ⟪u a x, v a x⟫ :=
  (((‹Fact HasSmoothSectionCalculus›).out G κ κ).isSmooth_inner hκ hu hv).1

theorem isContinuous_norm_sq_of_isSmoothSection [Fact HasSmoothSectionCalculus] (G : OrthonormalFrameMetric 𝒜) {κ : TransitionCocycle 𝒜 W} (hκ : κ.IsOrthogonalCocycle) {u : 𝒜.LocalFamily W}
    (hu : κ.IsSmoothSection u) : 𝒜.IsContinuous fun a x => ‖u a x‖ ^ 2 :=
  (((‹Fact HasSmoothSectionCalculus›).out G κ κ).isSmooth_norm_sq hκ hu).2.1

theorem isContinuous_norm_of_isSmoothSection [Fact HasSmoothSectionCalculus] (G : OrthonormalFrameMetric 𝒜) {κ : TransitionCocycle 𝒜 W} (hκ : κ.IsOrthogonalCocycle) {u : 𝒜.LocalFamily W}
    (hu : κ.IsSmoothSection u) : 𝒜.IsContinuous fun a x => ‖u a x‖ :=
  (((‹Fact HasSmoothSectionCalculus›).out G κ κ).isSmooth_norm_sq hκ hu).1

theorem l2NormSq_nonneg [Fact IntegralPropertiesHold] {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) (u : 𝒜.LocalFamily W) : 0 ≤ M.l2NormSq u :=
  (integralProperties_of_fact M.frameGeometry).integral_nonneg fun _ _ _ => sq_nonneg _

theorem l2Inner_le_sqrt_mul_sqrt [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) {κ : TransitionCocycle 𝒜 W} (hκ : κ.IsOrthogonalCocycle)
    {u v : 𝒜.LocalFamily W} (hu : κ.IsSmoothSection u) (hv : κ.IsSmoothSection v) :
    M.l2Inner u v ≤ √(M.l2NormSq u) * √(M.l2NormSq v) := by
  have hM := integralProperties_of_fact M.frameGeometry
  have cu := isContinuous_norm_of_isSmoothSection M.frameGeometry hκ hu
  have cv := isContinuous_norm_of_isSmoothSection M.frameGeometry hκ hv
  have h1 : M.l2Inner u v ≤ M.frameGeometry.integral fun a x => ‖u a x‖ * ‖v a x‖ :=
    hM.integral_mono (isContinuous_inner_of_isSmoothSection M.frameGeometry hκ hu hv) (isContinuous_mul cu cv) fun a x _ => real_inner_le_norm _ _
  have h2 : (M.frameGeometry.integral fun a x => ‖u a x‖ * ‖v a x‖) ^ 2 ≤ M.l2NormSq u * M.l2NormSq v := hM.integral_mul_sq_le_mul_integral_sq cu cv
  have h3 : M.frameGeometry.integral (fun a x => ‖u a x‖ * ‖v a x‖) ≤ √(M.l2NormSq u * M.l2NormSq v) :=
    (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.le.trans (Real.sqrt_le_sqrt h2))
  rw [Real.sqrt_mul (l2NormSq_nonneg M u)] at h3
  exact h1.trans h3

theorem exists_isNormBoundedBy_of_isSmoothSection [Fact AtlasPropertiesHold] [Fact HasSmoothSectionCalculus] (G : OrthonormalFrameMetric 𝒜) {κ : TransitionCocycle 𝒜 W} (hκ : κ.IsOrthogonalCocycle) {u : 𝒜.LocalFamily W}
    (hu : κ.IsSmoothSection u) : ∃ B, 0 ≤ B ∧ 𝒜.IsNormBoundedBy u B := by
  have hc := isContinuous_norm_of_isSmoothSection G hκ hu
  by_cases hne : ∃ a, ∃ x, x ∈ 𝒜.chartTarget a
  · obtain ⟨a, x, hx⟩ := hne
    obtain ⟨b, y, -, hmax⟩ := (isAdmissible_of_fact 𝒜).exists_forall_le hc a x hx
    exact ⟨‖u b y‖, norm_nonneg _, fun c z hz => hmax c z hz⟩
  · push Not at hne
    exact ⟨0, le_rfl, fun a x hx => (hne a x hx).elim⟩
end

theorem exists_setIntegral_le_mul_integral [Fact AtlasPropertiesHold] [Fact IntegralOfCompatibleFamily] (G : OrthonormalFrameMetric 𝒜) (a : Fin 𝒜.numCharts) {K : Set RealFourSpace}
    (hK : IsCompact K) (hKU : K ⊆ 𝒜.chartTarget a) : ∃ C, 0 < C ∧ ∀ h : 𝒜.LocalFamily ℝ, 𝒜.IsContinuous h →
      (∀ b, ∀ x ∈ 𝒜.chartTarget b, 0 ≤ h b x) → ∫ x in K, h a x ≤ C * G.integral h := by
  classical
  obtain ⟨K0, hK0, hcov⟩ := (isAdmissible_of_fact 𝒜).exists_compact_shrinking
  let Ks : CompactShrinking 𝒜 :=
    { compactPiece := fun b => K0 b ∪ (if b = a then K else ∅)
      isCompact := fun b => (hK0 b).1.union (by split_ifs <;> [exact hK; exact isCompact_empty])
      subset_chartTarget := fun b => union_subset (hK0 b).2 (by split_ifs with hb <;> [exact hb ▸ hKU; exact empty_subset _])
      exists_mem_interior := fun p => by
        obtain ⟨b, hb, hi⟩ := hcov p
        exact ⟨b, hb, interior_mono subset_union_left hi⟩ }
  obtain ⟨C, hC, hint⟩ := ((Fact.out : IntegralOfCompatibleFamily) X 𝒜 G).2.2.2 Ks
  refine ⟨C, hC, fun h hh h0 => ?_⟩
  have hKa : K ⊆ Ks.compactPiece a := fun x hx => Or.inr (by simp [hx])
  have cpt : ∀ b, IsCompact (Ks.compactPiece b) := Ks.isCompact
  have hint' := (hint h hh.1 hh.2 h0).2
  have i1 : ∫ x in K, h a x ≤ ∫ x in Ks.compactPiece a, h a x := by
    refine setIntegral_mono_set ((hh.2 a).mono (Ks.subset_chartTarget a) |>.integrableOn_compact (cpt a)) ?_
      (Eventually.of_forall hKa)
    exact (ae_restrict_iff' (cpt a).measurableSet).mpr (Eventually.of_forall fun x hx => h0 a x (Ks.subset_chartTarget a hx))
  have i2 : ∫ x in Ks.compactPiece a, h a x ≤ ∑ b, ∫ x in Ks.compactPiece b, h b x :=
    Finset.single_le_sum (f := fun b => ∫ x in Ks.compactPiece b, h b x)
      (fun b _ => setIntegral_nonneg (cpt b).measurableSet fun x hx => h0 b x (Ks.subset_chartTarget b hx))
      (Finset.mem_univ a)
  linarith

end ShiftedInverseEnergyEstimate
end MonopoleEquations
