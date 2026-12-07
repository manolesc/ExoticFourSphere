import MonopoleEquations.PhaseTransitionEnergy.BallSignApproximation
open scoped Topology
open MeasureTheory Set Metric
noncomputable section
namespace MonopoleEquations
namespace SignApproximation

def IsCompactWithSignApproximation (K : Set RealFourSpace) : Prop := IsCompact K ∧ ∃ C : ℝ, 0 < C ∧ SignApproximationOn K K C

lemma continuousOn_norm_fderiv_add_one_sub_sq {W' : Set RealFourSpace} {u : RealFourSpace → ℝ} (hW' : IsOpen W') (hu : ContDiffOn ℝ 1 u W') :
    ContinuousOn (fun y => ‖fderiv ℝ u y‖ + (1 - u y ^ 2)) W' :=
  (hu.continuousOn_fderiv_of_isOpen hW' le_rfl).norm.add (continuousOn_const.sub (hu.continuousOn.pow 2))

lemma signApproximationOn_mono {K₀ K : Set RealFourSpace} {C : ℝ} (hK : IsCompact K) (h0 : K₀ ⊆ K) (h : SignApproximationOn K K C) :
    SignApproximationOn K₀ K C := by
  intro W' u hW' hKW hu hb
  obtain ⟨s, hs, hI⟩ := h W' u hW' hKW hu hb
  refine ⟨s, hs, le_trans ?_ hI⟩
  exact setIntegral_mono_set
    (((hu.continuousOn.mono hKW).sub continuousOn_const).abs.integrableOn_compact hK)
    (ae_of_all _ fun y => abs_nonneg _) h0.eventuallyLE

lemma setIntegral_union_le_add {K L : Set RealFourSpace} {f : RealFourSpace → ℝ} (hK : MeasurableSet K) (hL : MeasurableSet L)
    (hf : IntegrableOn f (K ∪ L)) (h0 : ∀ y ∈ K ∪ L, 0 ≤ f y) :
    ∫ y in K ∪ L, f y ≤ (∫ y in K, f y) + ∫ y in L, f y := by
  have e : K ∪ L = K ∪ (L \ K) := (union_sdiff_self).symm
  rw [e, setIntegral_union disjoint_sdiff_right (hL.diff hK) (hf.mono_set subset_union_left)
    (hf.mono_set (sdiff_subset.trans subset_union_right))]
  have : ∫ y in L \ K, f y ≤ ∫ y in L, f y :=
    setIntegral_mono_set (hf.mono_set subset_union_right)
      (ae_restrict_of_forall_mem hL fun y hy => h0 y (Or.inr hy)) sdiff_subset.eventuallyLE
  linarith

lemma isCompactWithSignApproximation_union_of_volume_inter_pos {K L : Set RealFourSpace} (hK : IsCompactWithSignApproximation K) (hL : IsCompactWithSignApproximation L) (hm : 0 < volume (K ∩ L)) : IsCompactWithSignApproximation (K ∪ L) := by
  obtain ⟨hKc, CK, hCK, hpK⟩ := hK
  obtain ⟨hLc, CL, hCL, hpL⟩ := hL
  have hKLc : IsCompact (K ∪ L) := hKc.union hLc
  have hKm : MeasurableSet K := hKc.isClosed.measurableSet
  have hLm : MeasurableSet L := hLc.isClosed.measurableSet
  have hKLm : MeasurableSet (K ∪ L) := hKm.union hLm
  have hILc : IsCompact (K ∩ L) := hKc.inter_right hLc.isClosed
  have hILm : MeasurableSet (K ∩ L) := hKm.inter hLm
  have hm0 : 0 < volume.real (K ∩ L) := ENNReal.toReal_pos hm.ne' hILc.measure_lt_top.ne
  set m0 := volume.real (K ∩ L) with hm0d
  set V := volume.real (K ∪ L) with hVd
  have hV : 0 ≤ V := measureReal_nonneg
  refine ⟨hKLc, (CK + CL) * (1 + V / m0), by positivity, ?_⟩
  intro W' u hW' hKLW hu hb
  obtain ⟨sK, hsK, hIK⟩ := hpK W' u hW' (subset_union_left.trans hKLW) hu fun y hy => hb y (Or.inl hy)
  obtain ⟨sL, hsL, hIL⟩ := hpL W' u hW' (subset_union_right.trans hKLW) hu fun y hy => hb y (Or.inr hy)
  refine ⟨sK, hsK, ?_⟩
  have hcu : ContinuousOn u (K ∪ L) := hu.continuousOn.mono hKLW
  have hE0 : ∀ y ∈ K ∪ L, 0 ≤ ‖fderiv ℝ u y‖ + (1 - u y ^ 2) := fun y hy => by
    have := hb y hy; rw [abs_le] at this; nlinarith [norm_nonneg (fderiv ℝ u y)]
  have hEI : IntegrableOn (fun y => ‖fderiv ℝ u y‖ + (1 - u y ^ 2)) (K ∪ L) :=
    ((continuousOn_norm_fderiv_add_one_sub_sq hW' hu).mono hKLW).integrableOn_compact hKLc
  set I := ∫ y in K ∪ L, (‖fderiv ℝ u y‖ + (1 - u y ^ 2)) with hId
  have hI0 : 0 ≤ I := setIntegral_nonneg hKLm hE0
  have hIK' : ∫ y in K, (‖fderiv ℝ u y‖ + (1 - u y ^ 2)) ≤ I :=
    setIntegral_mono_set hEI (ae_restrict_of_forall_mem hKLm hE0) subset_union_left.eventuallyLE
  have hIL' : ∫ y in L, (‖fderiv ℝ u y‖ + (1 - u y ^ 2)) ≤ I :=
    setIntegral_mono_set hEI (ae_restrict_of_forall_mem hKLm hE0) subset_union_right.eventuallyLE
  have habsI : ∀ s : ℝ, IntegrableOn (fun y => |u y - s|) (K ∪ L) := fun s =>
    ((hcu.sub continuousOn_const).abs).integrableOn_compact hKLc
  have hK1 : ∫ y in K, |u y - sK| ≤ CK * I :=
    hIK.trans (mul_le_mul_of_nonneg_left hIK' hCK.le)
  have hL1 : ∫ y in L, |u y - sL| ≤ CL * I :=
    hIL.trans (mul_le_mul_of_nonneg_left hIL' hCL.le)
  have hVm : 0 ≤ V / m0 := div_nonneg hV hm0.le
  by_cases hss : sK = sL
  · subst hss
    have := setIntegral_union_le_add hKm hLm (habsI sK) fun y _ => abs_nonneg _
    nlinarith [mul_nonneg (add_pos hCK hCL).le hI0, mul_nonneg (mul_nonneg (add_pos hCK hCL).le hI0) hVm]
  · have h2 : ∀ y, 2 ≤ |u y - sK| + |u y - sL| := fun y => by
      have h := abs_sub_le sK (u y) sL
      rw [abs_sub_comm sK (u y)] at h
      have : |sK - sL| = 2 := by
        rcases hsK with rfl | rfl <;> rcases hsL with rfl | rfl <;> first | (exact absurd rfl hss) | norm_num
      linarith
    have hKi : ∫ y in K ∩ L, |u y - sK| ≤ ∫ y in K, |u y - sK| :=
      setIntegral_mono_set ((habsI sK).mono_set subset_union_left) (ae_of_all _ fun y => abs_nonneg _)
        inter_subset_left.eventuallyLE
    have hLi : ∫ y in K ∩ L, |u y - sL| ≤ ∫ y in L, |u y - sL| :=
      setIntegral_mono_set ((habsI sL).mono_set subset_union_right) (ae_of_all _ fun y => abs_nonneg _)
        inter_subset_right.eventuallyLE
    have hint : IntegrableOn (fun y => |u y - sK| + |u y - sL|) (K ∩ L) :=
      ((habsI sK).add (habsI sL)).mono_set (inter_subset_left.trans subset_union_left)
    have h2m : 2 * m0 ≤ (∫ y in K ∩ L, |u y - sK|) + ∫ y in K ∩ L, |u y - sL| := by
      rw [← integral_add ((habsI sK).mono_set (inter_subset_left.trans subset_union_left))
        ((habsI sL).mono_set (inter_subset_left.trans subset_union_left))]
      calc 2 * m0 = ∫ y in K ∩ L, (2 : ℝ) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ _ := setIntegral_mono_on (continuousOn_const.integrableOn_compact hILc) hint hILm
            fun y _ => h2 y
    have hX : ∫ y in K ∪ L, |u y - sK| ≤ 2 * V := by
      calc ∫ y in K ∪ L, |u y - sK| ≤ ∫ y in K ∪ L, (2 : ℝ) :=
            setIntegral_mono_on (habsI sK) (continuousOn_const.integrableOn_compact hKLc) hKLm
              fun y hy => by
                have h1 := hb y hy
                rw [abs_le] at h1 ⊢
                rcases hsK with rfl | rfl <;> constructor <;> linarith [h1.1, h1.2]
        _ = 2 * V := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    have hT : 2 * m0 ≤ (CK + CL) * I := by linarith
    have h3 : 2 * V ≤ V / m0 * ((CK + CL) * I) := by
      have : V / m0 * (2 * m0) = 2 * V := by field_simp
      rw [← this]; exact mul_le_mul_of_nonneg_left hT hVm
    nlinarith [mul_nonneg (add_pos hCK hCL).le hI0]

end SignApproximation

open SignApproximation in
theorem existsSignApproximationEnlargement_of_ballL1OscillationBound [Fact BallL1OscillationBound] : ExistsSignApproximationEnlargement := by
  intro W K₀ hW hWc hK₀ hK₀W
  rcases K₀.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · refine ⟨∅, 1, isCompact_empty, subset_rfl, empty_subset _, one_pos, ?_⟩
    intro W' u _ _ _ _
    exact ⟨1, Or.inl rfl, by simp⟩
  obtain ⟨r, hr, hrW⟩ := Metric.isOpen_iff.mp hW x₀ (hK₀W hx₀)
  have hball : ∀ y ρ, 0 < ρ → IsCompactWithSignApproximation (closedBall y ρ) := fun y ρ hρ =>
    ⟨isCompact_closedBall y ρ, ballSignApproximation_holds y ρ hρ⟩
  set B0 := closedBall x₀ (r / 2) with hB0
  have hB0W : B0 ⊆ W := (closedBall_subset_ball (half_lt_self hr)).trans hrW
  have hB0pos : 0 < volume B0 := measure_closedBall_pos volume x₀ (half_pos hr)
  let P : Set RealFourSpace → Prop := fun K => IsCompactWithSignApproximation K ∧ K ⊆ W ∧ B0 ⊆ K
  have hP0 : P B0 := ⟨hball x₀ _ (half_pos hr), hB0W, subset_rfl⟩
  have hunion : ∀ ⦃K L⦄, P K → P L → P (K ∪ L) := fun K L hK hL =>
    ⟨isCompactWithSignApproximation_union_of_volume_inter_pos hK.1 hL.1 (hB0pos.trans_le (measure_mono (subset_inter hK.2.2 hL.2.2))),
      union_subset hK.2.1 hL.2.1, hK.2.2.trans subset_union_left⟩
  set S : Set RealFourSpace := ⋃ (K : Set RealFourSpace) (_ : P K), interior K with hSd
  have hSo : IsOpen S := isOpen_iUnion fun K => isOpen_iUnion fun _ => isOpen_interior
  have hx0S : x₀ ∈ S :=
    mem_iUnion₂.mpr ⟨B0, hP0, mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds x₀ (half_pos hr))⟩
  have hclos : ∀ x ∈ W, x ∈ closure S → x ∈ S := by
    intro x hx hcl
    obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.mp hW x hx
    obtain ⟨y, hyS, hxy⟩ := Metric.mem_closure_iff.mp hcl (ε / 2) (half_pos hε)
    obtain ⟨K, hPK, hyK⟩ := mem_iUnion₂.mp hyS
    have hBxW : closedBall x (ε / 2) ⊆ W := (closedBall_subset_ball (half_lt_self hε)).trans hεW
    have hpos : 0 < volume (K ∩ closedBall x (ε / 2)) := by
      have hO : IsOpen (interior K ∩ ball x (ε / 2)) := isOpen_interior.inter isOpen_ball
      have hne : (interior K ∩ ball x (ε / 2)).Nonempty :=
        ⟨y, hyK, by rw [mem_ball, dist_comm]; exact hxy⟩
      exact (hO.measure_pos volume hne).trans_le
        (measure_mono (inter_subset_inter interior_subset ball_subset_closedBall))
    have hPn : P (K ∪ closedBall x (ε / 2)) :=
      ⟨isCompactWithSignApproximation_union_of_volume_inter_pos hPK.1 (hball x _ (half_pos hε)) hpos, union_subset hPK.2.1 hBxW,
        hPK.2.2.trans subset_union_left⟩
    exact mem_iUnion₂.mpr ⟨_, hPn, mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset (closedBall_mem_nhds x (half_pos hε)) subset_union_right)⟩
  have hWS : W ⊆ S := by
    rcases (isPreconnected_iff_subset_of_disjoint.mp hWc) S (closure S)ᶜ hSo
        isClosed_closure.isOpen_compl
        (fun x hx => by
          by_cases h : x ∈ closure S
          · exact Or.inl (hclos x hx h)
          · exact Or.inr h)
        (by
          ext z
          simp only [mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false]
          exact fun ⟨_, h1, h2⟩ => h2 (subset_closure h1)) with h | h
    · exact h
    · exact absurd (subset_closure hx0S) (h (hK₀W hx₀))
  have hcover : ∃ K, P K ∧ K₀ ⊆ K := by
    refine IsCompact.induction_on hK₀ (p := fun s => ∃ K, P K ∧ s ⊆ K) ⟨B0, hP0, empty_subset _⟩
      (fun s t hst ⟨K, hK, ht⟩ => ⟨K, hK, hst.trans ht⟩)
      (fun s t ⟨K, hK, hs⟩ ⟨L, hL, ht⟩ => ⟨K ∪ L, hunion hK hL, union_subset_union hs ht⟩) ?_
    intro x hx
    obtain ⟨K, hPK, hxK⟩ := mem_iUnion₂.mp (hWS (hK₀W hx))
    exact ⟨K, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hxK), K, hPK, subset_rfl⟩
  obtain ⟨K, ⟨⟨hKc, C, hC, hKK⟩, hKW, _⟩, hK₀K⟩ := hcover
  exact ⟨K, C, hKc, hK₀K, hKW, hC, signApproximationOn_mono hKc hK₀K hKK⟩

instance instFactBallCompatibilityOfBallInequality [Fact BallL1OscillationBound] : Fact ExistsSignApproximationEnlargement := ⟨existsSignApproximationEnlargement_of_ballL1OscillationBound⟩

end MonopoleEquations
