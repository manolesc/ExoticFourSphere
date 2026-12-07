import MonopoleEquations.ThinTubeGluing.SmoothUnitaryApproximation
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace OpenBoxGaugeCover

theorem exists_gauge_eqOn_openBox_of_approx [Fact GaugeTransformLimitRegularity] [Fact DeformationOperatorCalculus] [Fact CoverCoordinateDeckProperties] {ci cj : RealFourSpace → FieldSpace} (hci : ContDiff ℝ ∞ ci)
    (hcj : ContDiff ℝ ∞ cj) (G : ℕ → RealFourSpace → GaugeAmbientAlgebra 2 2) (hG : ∀ n : ℕ, IsSmoothUnitaryOn (G n) (tube n))
    (hGb : ∀ n : ℕ, ∀ x ∈ box 1 ((n : ℝ) - 1), ‖fieldGaugeTransform branchedCoverMetric.orthonormalFrame (G n) ci x - cj x‖ ≤ 2 / ((n : ℝ) + 1))
    (ρ : ℝ) : ∃ h, IsSmoothUnitaryOn h (openBox ρ) ∧ EqOn (fieldGaugeTransform branchedCoverMetric.orthonormalFrame h ci) cj (openBox ρ) := by
  obtain ⟨N, hN⟩ := exists_nat_ge ρ
  have hsub : ∀ n : ℕ, openBox ρ ⊆ box 1 (((n + N + 1 : ℕ) : ℝ) - 1) := by
    intro n x hx
    refine ⟨hx.1.le, hx.2.1.le, ?_⟩
    push_cast
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith [hx.2.2]
  have hsubT : ∀ n : ℕ, openBox ρ ⊆ tube ((n + N + 1 : ℕ) : ℝ) := by
    intro n x hx
    show threeHalvesRadius x < _
    push_cast
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith [hx.2.2]
  have hgU : ∀ n : ℕ, IsSmoothUnitaryOn (G (n + N + 1)) (openBox ρ) := fun n => isSmoothUnitaryOn_mono (hG _) (hsubT n)
  have hgb : ∀ n : ℕ, ∀ x ∈ openBox ρ, ‖fieldGaugeTransform branchedCoverMetric.orthonormalFrame (G (n + N + 1)) ci x - cj x‖ ≤ 2 / ((n : ℝ) + 1) := by
    intro n x hx
    refine (hGb _ x (hsub n hx)).trans ?_
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    push_cast
    have : (0 : ℝ) ≤ N := N.cast_nonneg
    linarith
  have hlim : Tendsto (fun n : ℕ => 2 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (2 : ℝ)
    simpa [mul_one_div, div_eq_mul_inv] using this
  have hUo := isOpen_openBox ρ
  have hAi : ContDiffOn ℝ ∞ (potentialPart ci) (openBox ρ) := by
    have e : potentialPart ci = (orthogonalSumFst _ _) ∘ ci := rfl
    rw [e]; exact ((orthogonalSumFst _ _).contDiff.comp hci).contDiffOn
  have hAj : ContDiffOn ℝ ∞ (potentialPart cj) (openBox ρ) := by
    have e : potentialPart cj = (orthogonalSumFst _ _) ∘ cj := rfl
    rw [e]; exact ((orthogonalSumFst _ _).contDiff.comp hcj).contDiffOn
  have hunif : TendstoUniformlyOn (fun n => gaugeTransform branchedCoverMetric.orthonormalFrame (G (n + N + 1)) (potentialPart ci)) (potentialPart cj) atTop (openBox ρ) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [(hlim.eventually (gt_mem_nhds hε))] with n hn x hx
    rw [dist_eq_norm]
    calc ‖potentialPart cj x - gaugeTransform branchedCoverMetric.orthonormalFrame (G (n + N + 1)) (potentialPart ci) x‖
        = ‖(fieldGaugeTransform branchedCoverMetric.orthonormalFrame (G (n + N + 1)) ci x - cj x).fst‖ := by
          rw [WithLp.sub_fst, norm_sub_rev]; rfl
      _ ≤ ‖fieldGaugeTransform branchedCoverMetric.orthonormalFrame (G (n + N + 1)) ci x - cj x‖ := norm_fst_component_le _
      _ ≤ 2 / ((n : ℝ) + 1) := hgb n x hx
      _ < ε := hn
  obtain ⟨φ, h, hφ, hh, hA, hloc⟩ := (Fact.out : GaugeTransformLimitRegularity) 2 2 (openBox ρ) branchedCoverMetric.orthonormalFrame (potentialPart ci) (potentialPart cj)
    (fun n => G (n + N + 1)) (orthonormalFrame_isSmoothOn hUo) hAi hAj hgU hunif
  refine ⟨h, hh, fun x hx => ?_⟩
  have ht : Tendsto (fun n => G (φ n + N + 1) x) atTop (𝓝 (h x)) := hloc.tendsto_at hx
  have hact : Continuous fun a : GaugeAmbientAlgebra 2 2 => bifundamentalDoubletFirstRep.groupAction a (ci x).snd :=
    (ContinuousLinearMap.apply ℝ MatterSpace (ci x).snd).continuous.comp QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary.contDiff_groupAction.continuous
  have h1 : Tendsto (fun n => (fieldGaugeTransform branchedCoverMetric.orthonormalFrame (G (φ n + N + 1)) ci x).snd) atTop
      (𝓝 ((fieldGaugeTransform branchedCoverMetric.orthonormalFrame h ci x).snd)) := (hact.tendsto _).comp ht
  have h2 : Tendsto (fun n => (fieldGaugeTransform branchedCoverMetric.orthonormalFrame (G (φ n + N + 1)) ci x).snd) atTop (𝓝 (cj x).snd) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (hlim.comp hφ.tendsto_atTop)
    calc ‖(fieldGaugeTransform branchedCoverMetric.orthonormalFrame (G (φ n + N + 1)) ci x).snd - (cj x).snd‖
        = ‖(fieldGaugeTransform branchedCoverMetric.orthonormalFrame (G (φ n + N + 1)) ci x - cj x).snd‖ := by rw [WithLp.sub_snd]
      _ ≤ _ := norm_snd_component_le _
      _ ≤ _ := hgb (φ n) x hx
  refine SymmetryGroupAction.fieldSpace_ext ?_ ?_
  · exact hA hx
  · exact tendsto_nhds_unique h1 h2

theorem convex_apply_eq_zero (i : Fin 4) : Convex ℝ {x : RealFourSpace | x i = 0} := by
  intro x hx y hy a b _ _ _
  simp only [mem_setOf_eq] at hx hy ⊢
  simp [hx, hy]

theorem gauge_eq_comp_complexEmbedding_of_translation_invariant [Fact DeformationOperatorCalculus] [Fact CoverCoordinateDeckProperties] {δ : ℝ} (hS : StabilizerConstantOfSmallDefect δ) {ci cj : RealFourSpace → FieldSpace}
    (hci : ContDiff ℝ ∞ ci) (hcj : ContDiff ℝ ∞ cj)
    (hti : ∀ x t : RealFourSpace, t 0 = 0 → t 2 = 0 → ci (x + t) = ci x)
    (htj : ∀ x t : RealFourSpace, t 0 = 0 → t 2 = 0 → cj (x + t) = cj x) {ρ : ℝ} {x₀ : RealFourSpace} (hx₀ : x₀ ∈ openBox ρ)
    (hx01 : x₀ 1 = 0) (hx03 : x₀ 3 = 0) (hd : framedDistSeedOrbit x₀ (cj x₀).snd ≤ δ) {h : RealFourSpace → GaugeAmbientAlgebra 2 2}
    (hh : IsSmoothUnitaryOn h (openBox ρ)) (he : EqOn (fieldGaugeTransform branchedCoverMetric.orthonormalFrame h ci) cj (openBox ρ)) :
    ∀ x ∈ openBox ρ, h x = h (complexEmbedding (planeComplexCoord x)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hfin, -⟩ := (Fact.out : CoverCoordinateDeckProperties)
  let T : Set RealFourSpace := {t | t 0 = 0} ∩ {t | t 2 = 0} ∩ ({t | |t 1| < 1} ∩ {t | |t 3| < 1})
  have hTc : Convex ℝ T :=
    ((convex_apply_eq_zero 0).inter (convex_apply_eq_zero 2)).inter ((convex_abs_apply_lt_one 1).inter (convex_abs_apply_lt_one 3))
  have hxt : ∀ t ∈ T, x₀ + t ∈ openBox ρ := by
    intro t ht
    refine ⟨?_, ?_, ?_⟩
    · simpa [hx01] using ht.2.1
    · simpa [hx03] using ht.2.2
    · show threeHalvesRadius (x₀ + t) < ρ
      rw [threeHalvesRadius_add_eq_of_apply_zero_two ht.1.1 ht.1.2]; exact hx₀.2.2
  have step : ∀ t ∈ T, ∃ γ ∈ ineffectiveKernel, ∀ y ∈ openBox ρ ∩ (fun y => y + t) ⁻¹' openBox ρ, h (y + t) = γ * h y := by
    intro t ht
    have hUo : IsOpen (openBox ρ ∩ (fun y => y + t) ⁻¹' openBox ρ) :=
      (isOpen_openBox ρ).inter ((isOpen_openBox ρ).preimage (continuous_id.add continuous_const))
    have hUc : IsPreconnected (openBox ρ ∩ (fun y => y + t) ⁻¹' openBox ρ) :=
      ((convex_openBox ρ).inter ((convex_openBox ρ).translate_preimage_left t)).isPreconnected
    have hx₀' : x₀ ∈ openBox ρ ∩ (fun y => y + t) ⁻¹' openBox ρ := ⟨hx₀, hxt t ht⟩
    have ha : IsSmoothUnitaryOn (fun y => h (y + t)) (openBox ρ ∩ (fun y => y + t) ⁻¹' openBox ρ) :=
      ⟨hh.contDiffOn.comp (contDiffOn_id.add contDiffOn_const) (fun y hy => hy.2),
        fun y hy => hh.mem_unitary _ hy.2⟩
    have hae : EqOn (fieldGaugeTransform branchedCoverMetric.orthonormalFrame (fun y => h (y + t)) ci) cj (openBox ρ ∩ (fun y => y + t) ⁻¹' openBox ρ) := by
      intro y hy
      have e : ci = fun y => ci (y + t) := funext fun y => (hti y t ht.1.1 ht.1.2).symm
      rw [e, fieldGaugeTransform_translate ht.1.1 ht.1.2, he hy.2, htj y t ht.1.1 ht.1.2]
    exact exists_mem_ineffectiveKernel_eq_mul_of_eqOn hS hUo hUc hci.contDiffOn hcj.contDiffOn hx₀' hd ha (isSmoothUnitaryOn_mono hh inter_subset_left)
      hae (fun y hy => he hy.1)
  have h0T : (0 : RealFourSpace) ∈ T := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp
  have hdisc : IsDiscrete ineffectiveKernel := by
    have : Finite ineffectiveKernel := hfin.to_subtype
    rw [isDiscrete_iff_discreteTopology]; infer_instance
  have hcont : ContinuousOn (fun t => h (x₀ + t) * star (h x₀)) T :=
    (hh.contDiffOn.continuousOn.comp (continuous_const.add continuous_id).continuousOn
      (fun t ht => hxt t ht)).mul continuousOn_const
  have hmaps : MapsTo (fun t => h (x₀ + t) * star (h x₀)) T ineffectiveKernel := by
    intro t ht
    obtain ⟨γ, hγ, hγh⟩ := step t ht
    have e := hγh x₀ ⟨hx₀, hxt t ht⟩
    show h (x₀ + t) * star (h x₀) ∈ ineffectiveKernel
    rw [e, mul_assoc, Unitary.mul_star_self_of_mem (hh.mem_unitary x₀ hx₀), mul_one]; exact hγ
  have hone : ∀ t ∈ T, h (x₀ + t) * star (h x₀) = 1 := by
    intro t ht
    have := hTc.isPreconnected.constant_of_mapsTo hdisc hcont hmaps ht h0T
    rw [this]; simp only [add_zero]; exact Unitary.mul_star_self_of_mem (hh.mem_unitary x₀ hx₀)
  have hinv : ∀ t ∈ T, ∀ y ∈ openBox ρ ∩ (fun y => y + t) ⁻¹' openBox ρ, h (y + t) = h y := by
    intro t ht y hy
    obtain ⟨γ, hγ, hγh⟩ := step t ht
    have e := hγh x₀ ⟨hx₀, hxt t ht⟩
    have hγ1 : γ = 1 := by
      have := hone t ht
      rw [e, mul_assoc, Unitary.mul_star_self_of_mem (hh.mem_unitary x₀ hx₀), mul_one] at this
      exact this
    rw [hγh y hy, hγ1, one_mul]
  intro x hx
  have ht : x - complexEmbedding (planeComplexCoord x) ∈ T := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · simp [complexEmbedding, planeComplexCoord]
    · simp [complexEmbedding, planeComplexCoord]
    · simpa [complexEmbedding] using hx.1
    · simpa [complexEmbedding] using hx.2.1
  have hy : complexEmbedding (planeComplexCoord x) ∈ openBox ρ ∩ (fun y => y + (x - complexEmbedding (planeComplexCoord x))) ⁻¹' openBox ρ := by
    refine ⟨complexEmbedding_complexCoord_mem_openBox hx, ?_⟩
    show complexEmbedding (planeComplexCoord x) + (x - complexEmbedding (planeComplexCoord x)) ∈ openBox ρ
    rw [add_sub_cancel]; exact hx
  have := hinv _ ht _ hy
  rw [add_sub_cancel] at this
  exact this

end OpenBoxGaugeCover
end MonopoleEquations
