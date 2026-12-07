import MonopoleEquations.ThinTubeGluing.MomentMapSliceEquation
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Set Metric
noncomputable section
namespace MonopoleEquations
namespace MomentMapSlice
open PlanarFieldEquations DeckPeriodicTubeSolutions

def slicedMomentMap (p : MatterSpace × GaugeAlgebra) : MatterSpace × GaugeAlgebra := (p.1, momentMapCLM basePointSpinor (bifundamentalDoubletFirstRep.groupAction (normalizedOneAdd p.2) (basePointSpinor + p.1) - basePointSpinor))

section
variable (hNN : NormalizedOneAddIsGaugeChart)
include hNN

theorem contDiff_slicedMomentMap : ContDiff ℝ ∞ slicedMomentMap :=
  contDiff_fst.prodMk ((momentMapCLM basePointSpinor).contDiff.comp
    (((bifundamentalDoubletFirstRep_isQuaternionicUnitary.contDiff_groupAction.comp (hNN.1.comp contDiff_snd)).clm_apply (contDiff_const.add contDiff_fst)).sub
      contDiff_const))

theorem slicedMomentMap_zero : slicedMomentMap 0 = 0 := by
  simp [slicedMomentMap, hNN.2.1, groupAction_one_apply]

theorem hasFDerivAt_slicedMomentMap_zero : ∃ f0 : MatterSpace × GaugeAlgebra →L[ℝ] MatterSpace × GaugeAlgebra, HasFDerivAt slicedMomentMap f0 0 ∧
    ∀ v : MatterSpace × GaugeAlgebra, f0 v = (v.1, momentMapCLM basePointSpinor (v.1 + infinitesimalRepresentation v.2 basePointSpinor)) := by
  have h1 : HasFDerivAt (fun p : MatterSpace × GaugeAlgebra => normalizedOneAdd p.2) (InfinitesimalGaugeAlgebra.toGaugeAlgebra.comp (ContinuousLinearMap.snd ℝ MatterSpace GaugeAlgebra)) 0 :=
    have hNN0 : HasFDerivAt normalizedOneAdd InfinitesimalGaugeAlgebra.toGaugeAlgebra ((0 : MatterSpace × GaugeAlgebra).2) := hNN.2.2.1
    hNN0.comp (0 : MatterSpace × GaugeAlgebra) (hasFDerivAt_snd (p := (0 : MatterSpace × GaugeAlgebra)))
  have h2 : HasFDerivAt bifundamentalDoubletFirstRep.groupAction (fderiv ℝ bifundamentalDoubletFirstRep.groupAction 1) (normalizedOneAdd ((0 : MatterSpace × GaugeAlgebra).2)) := by
    rw [show normalizedOneAdd ((0 : MatterSpace × GaugeAlgebra).2) = 1 from hNN.2.1]; exact QuaternionicActionDerivative.hasFDerivAt_groupAction bifundamentalDoubletFirstRep_isQuaternionicUnitary 1
  have hc := h2.comp (0 : MatterSpace × GaugeAlgebra) h1
  have hu : HasFDerivAt (fun p : MatterSpace × GaugeAlgebra => basePointSpinor + p.1) (ContinuousLinearMap.fst ℝ MatterSpace GaugeAlgebra) 0 :=
    hasFDerivAt_fst.const_add basePointSpinor
  have hG := hc.clm_apply hu
  have hF := hasFDerivAt_fst.prodMk ((momentMapCLM basePointSpinor).hasFDerivAt.comp (0 : MatterSpace × GaugeAlgebra) (hG.sub_const basePointSpinor))
  refine ⟨_, hF, fun v => ?_⟩
  simp [hNN.2.1, bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_one]
  rfl

end

abbrev MatterGaugeProduct : Type := MatterSpace × GaugeAlgebra

theorem le_two_mul_of_le_mul_of_le_add {a b x N c : ℝ} (hN : 0 ≤ N) (hNc : N * c ≤ 1 / 2) (ha : 0 ≤ a) (h2 : a ≤ N * x)
    (h3 : x ≤ b + c * a) : a ≤ 2 * N * b := by
  have h4 : N * x ≤ N * (b + c * a) := mul_le_mul_of_nonneg_left h3 hN
  have h5 : N * c * a ≤ 1 / 2 * a := mul_le_mul_of_nonneg_right hNc ha
  nlinarith

set_option synthInstance.maxHeartbeats 200000 in
theorem exists_smooth_local_inverse_of_injective_fderiv (F : MatterGaugeProduct → MatterGaugeProduct) (hF : ContDiff ℝ ∞ F) (hF0 : F 0 = 0) (f0 : MatterGaugeProduct →L[ℝ] MatterGaugeProduct)
    (hf0 : HasFDerivAt F f0 0) (hinj : Function.Injective f0) :
    ∃ r' > 0, ∃ r > 0, ∃ C ≥ (0 : ℝ), ∃ G : MatterSpace → MatterGaugeProduct, ∀ w : MatterSpace, ‖w‖ < r' → F (G w) = (w, 0) ∧
      ‖G w‖ ≤ C * ‖w‖ ∧ (∀ p : MatterGaugeProduct, ‖p‖ < r → F p = (w, 0) → p = G w) ∧ ContDiffAt ℝ ∞ G w := by
  have hsurj : Function.Surjective f0 := LinearMap.injective_iff_surjective.1 hinj
  let e := ContinuousLinearEquiv.ofBijective f0 (LinearMap.ker_eq_bot.2 hinj) (LinearMap.range_eq_top.2 hsurj)
  have he : (e : MatterGaugeProduct →L[ℝ] MatterGaugeProduct) = f0 := ContinuousLinearEquiv.coe_ofBijective _ _ _
  have hstrict : HasStrictFDerivAt F (e : MatterGaugeProduct →L[ℝ] MatterGaugeProduct) 0 := by
    have := hF.contDiffAt.hasStrictFDerivAt (x := (0 : MatterGaugeProduct)) (by simp)
    rwa [hf0.fderiv, ← he] at this
  obtain ⟨s, hs0, hso, hap⟩ := hstrict.approximates_deriv_on_open_nhds
  let s1 := s ∩ {p | IsUnit (fderiv ℝ F p)}
  have hs1o : IsOpen s1 := hso.inter (Units.isOpen.preimage (hF.continuous_fderiv (by simp)))
  have hs10 : (0 : MatterGaugeProduct) ∈ s1 :=
    ⟨hs0, by show IsUnit (fderiv ℝ F 0); rw [hf0.fderiv, ← he]; exact ⟨(ContinuousLinearEquiv.unitsEquiv ℝ _).symm e, rfl⟩⟩
  have hap1 : ApproximatesLinearOn F (e : MatterGaugeProduct →L[ℝ] MatterGaugeProduct) s1 (‖(e.symm : MatterGaugeProduct →L[ℝ] MatterGaugeProduct)‖₊⁻¹ / 2) :=
    hap.mono_set Set.inter_subset_left
  have hcc : Subsingleton MatterGaugeProduct ∨ ‖(e.symm : MatterGaugeProduct →L[ℝ] MatterGaugeProduct)‖₊⁻¹ / 2 < ‖(e.symm : MatterGaugeProduct →L[ℝ] MatterGaugeProduct)‖₊⁻¹ :=
    e.subsingleton_or_nnnorm_symm_pos.imp id fun hf' => NNReal.half_lt_self (ne_of_gt (inv_pos.2 hf'))
  let Φ := hap1.toOpenPartialHomeomorph F s1 hcc hs1o
  have hΦ : (Φ : MatterGaugeProduct → MatterGaugeProduct) = F := rfl
  have h0t : (0 : MatterGaugeProduct) ∈ Φ.target := ⟨0, hs10, hF0⟩
  obtain ⟨r', hr', hr'b⟩ := Metric.isOpen_iff.1 Φ.open_target 0 h0t
  obtain ⟨r, hr, hrb⟩ := Metric.isOpen_iff.1 hs1o 0 hs10
  obtain ⟨N, hNdef⟩ : ∃ N : ℝ, N = ((‖(e.symm : MatterGaugeProduct →L[ℝ] MatterGaugeProduct)‖₊ : NNReal) : ℝ) := ⟨_, rfl⟩
  obtain ⟨cc, hccdef⟩ : ∃ cc : ℝ, cc = ((‖(e.symm : MatterGaugeProduct →L[ℝ] MatterGaugeProduct)‖₊⁻¹ / 2 : NNReal) : ℝ) := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by rw [hNdef]; exact NNReal.coe_nonneg _
  have hNc : N * cc ≤ 1 / 2 := by
    have : cc = N⁻¹ / 2 := by rw [hccdef, hNdef]; simp
    rw [this]
    rcases eq_or_ne N 0 with h | h
    · simp [h]
    · rw [mul_div_assoc', mul_inv_cancel₀ h]
  have hnw0 : ∀ w : MatterSpace, ‖((w, 0) : MatterGaugeProduct)‖ = ‖w‖ := fun w => by simp [Prod.norm_def]
  refine ⟨r', hr', r, hr, 2 * N, by positivity, fun w => Φ.symm (w, 0), fun w hw => ?_⟩
  have ha : ((w, 0) : MatterGaugeProduct) ∈ Φ.target := hr'b (by rw [mem_ball_zero_iff, hnw0]; exact hw)
  have hpa : Φ.symm (w, 0) ∈ s1 := Φ.map_target ha
  have hri : F (Φ.symm (w, 0)) = (w, 0) := by rw [← hΦ]; exact Φ.right_inv ha
  refine ⟨hri, ?_, ?_, ?_⟩
  · have h1 := hap1 _ hpa 0 hs10
    rw [hri, hF0, sub_zero, sub_zero, ← hccdef] at h1
    have h2 : ‖Φ.symm (w, 0)‖ ≤ N * ‖(e : MatterGaugeProduct →L[ℝ] MatterGaugeProduct) (Φ.symm (w, 0))‖ := by
      have := (e.symm : MatterGaugeProduct →L[ℝ] MatterGaugeProduct).le_opNorm ((e : MatterGaugeProduct →L[ℝ] MatterGaugeProduct) (Φ.symm (w, 0)))
      rw [hNdef]; simpa using this
    have h3 : ‖(e : MatterGaugeProduct →L[ℝ] MatterGaugeProduct) (Φ.symm (w, 0))‖ ≤ ‖w‖ + cc * ‖Φ.symm (w, 0)‖ := by
      have := norm_sub_le ((w, 0) : MatterGaugeProduct) (((w, 0) : MatterGaugeProduct) - (e : MatterGaugeProduct →L[ℝ] MatterGaugeProduct) (Φ.symm (w, 0)))
      rw [sub_sub_cancel, hnw0] at this
      linarith
    exact le_two_mul_of_le_mul_of_le_add hN0 hNc (norm_nonneg _) h2 h3
  · intro p hp hFp
    have hmem : p ∈ s1 := hrb (by rw [mem_ball_zero_iff]; exact hp)
    exact hap1.injOn hcc hmem hpa (by rw [hFp, hri])
  · obtain ⟨u, hu⟩ := hpa.2
    have hd : HasFDerivAt Φ ((ContinuousLinearEquiv.unitsEquiv ℝ MatterGaugeProduct u : MatterGaugeProduct ≃L[ℝ] MatterGaugeProduct) : MatterGaugeProduct →L[ℝ] MatterGaugeProduct)
        (Φ.symm (w, 0)) := by
      have : ((ContinuousLinearEquiv.unitsEquiv ℝ MatterGaugeProduct u : MatterGaugeProduct ≃L[ℝ] MatterGaugeProduct) : MatterGaugeProduct →L[ℝ] MatterGaugeProduct) =
          fderiv ℝ F (Φ.symm (w, 0)) := by rw [← hu]; rfl
      rw [this, hΦ]; exact (hF.differentiable (by simp) _).hasFDerivAt
    have hs := Φ.contDiffAt_symm ha hd (by rw [hΦ]; exact hF.contDiffAt)
    exact hs.comp w (contDiffAt_id.prodMk contDiffAt_const)

theorem exists_contDiffOn_unitarizer_of_injective (hNN : NormalizedOneAddIsGaugeChart) {δa : ℝ} (hδa : 0 < δa)
    (Hinj : ∀ w : MatterSpace, ‖w‖ < δa → ∀ ξ : GaugeAlgebra, infinitesimalRepresentation ξ (basePointSpinor + w) ∈ orthogonalSlice basePointSpinor → ξ = 0) :
    ∃ δz > 0, ∃ Kz > 0, ∃ r > 0, Kz * δz < r ∧ ∃ Ze0 : MatterSpace → GaugeAlgebra, ContDiffOn ℝ ∞ Ze0 (ball 0 δz) ∧
    ∀ w : MatterSpace, ‖w‖ < δz → bifundamentalDoubletFirstRep.groupAction (normalizedOneAdd (Ze0 w)) (basePointSpinor + w) - basePointSpinor ∈ orthogonalSlice basePointSpinor ∧ ‖Ze0 w‖ ≤ Kz * ‖w‖ ∧
      ‖bifundamentalDoubletFirstRep.groupAction (normalizedOneAdd (Ze0 w)) (basePointSpinor + w) - basePointSpinor‖ ≤ Kz * ‖w‖ ∧
      ∀ η : GaugeAlgebra, ‖η‖ < r → bifundamentalDoubletFirstRep.groupAction (normalizedOneAdd η) (basePointSpinor + w) - basePointSpinor ∈ orthogonalSlice basePointSpinor → η = Ze0 w := by
  obtain ⟨f0, hf0, hf0v⟩ := hasFDerivAt_slicedMomentMap_zero hNN
  have hinj : Function.Injective f0 := by
    refine (injective_iff_map_eq_zero f0).2 fun v hv => ?_
    rw [hf0v, Prod.ext_iff] at hv
    simp only [Prod.fst_zero, Prod.snd_zero] at hv
    obtain ⟨hv1, hv2⟩ := hv
    rw [hv1, zero_add] at hv2
    have h3 : infinitesimalRepresentation v.2 (basePointSpinor + 0) ∈ orthogonalSlice basePointSpinor := by rw [add_zero]; exact (momentMapCLM_eq_zero_iff _ _).1 hv2
    exact Prod.ext hv1 (Hinj 0 (by simpa using hδa) _ h3)
  obtain ⟨r', hr', r, hr, C, hC, G, hG⟩ := exists_smooth_local_inverse_of_injective_fderiv slicedMomentMap (contDiff_slicedMomentMap hNN) (slicedMomentMap_zero hNN) f0 hf0 hinj
  have hfL : ContDiff ℝ ∞ (fun η : GaugeAlgebra => bifundamentalDoubletFirstRep.groupAction (normalizedOneAdd η) basePointSpinor) :=
    (bifundamentalDoubletFirstRep_isQuaternionicUnitary.contDiff_groupAction.comp hNN.1).clm_apply contDiff_const
  obtain ⟨KL, t, ht, hL⟩ := ContDiffAt.exists_lipschitzOnWith ((hfL.contDiffAt (x := (0 : GaugeAlgebra))).of_le (by simp))
  obtain ⟨rt, hrt, hrtb⟩ := Metric.mem_nhds_iff.1 ht
  have hKL : (0 : ℝ) ≤ KL := NNReal.coe_nonneg _
  obtain ⟨Kz, hKzdef⟩ : ∃ Kz : ℝ, Kz = 1 + C + KL * C := ⟨_, rfl⟩
  have hKz : 0 < Kz := by rw [hKzdef]; positivity
  have hCKz : C ≤ Kz := by rw [hKzdef]; nlinarith
  obtain ⟨δz, hδzdef⟩ : ∃ δz : ℝ, δz = min (min r' r) (min (rt / (Kz + 1)) (r / (Kz + 1))) := ⟨_, rfl⟩
  have hδz : 0 < δz := by
    rw [hδzdef]; exact lt_min (lt_min hr' hr) (lt_min (div_pos hrt (by linarith)) (div_pos hr (by linarith)))
  have hw1 : ∀ w : MatterSpace, ‖w‖ < δz → ‖w‖ < r' ∧ ‖w‖ < r ∧ Kz * ‖w‖ < rt := by
    intro w hw
    rw [hδzdef] at hw
    have h1 : ‖w‖ < rt / (Kz + 1) := lt_of_lt_of_le hw (le_trans (min_le_right _ _) (min_le_left _ _))
    refine ⟨lt_of_lt_of_le hw (le_trans (min_le_left _ _) (min_le_left _ _)),
      lt_of_lt_of_le hw (le_trans (min_le_left _ _) (min_le_right _ _)), ?_⟩
    rw [lt_div_iff₀ (by linarith)] at h1
    nlinarith [norm_nonneg w]
  have hG1 : ∀ w : MatterSpace, ‖w‖ < r' → (G w).1 = w := fun w hw => congrArg Prod.fst (hG w hw).1
  refine ⟨δz, hδz, Kz, hKz, r, hr, ?_, fun w => (G w).2, ?_, ?_⟩
  · have : δz ≤ r / (Kz + 1) := by rw [hδzdef]; exact le_trans (min_le_right _ _) (min_le_right _ _)
    calc Kz * δz ≤ Kz * (r / (Kz + 1)) := mul_le_mul_of_nonneg_left this hKz.le
      _ < r := by rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith
  · intro w hw
    rw [mem_ball_zero_iff] at hw
    exact (contDiffAt_snd.comp w (hG w (hw1 w hw).1).2.2.2).contDiffWithinAt
  · intro w hw
    obtain ⟨hwr', hwr, hwt⟩ := hw1 w hw
    obtain ⟨hri, hbd, huniq, -⟩ := hG w hwr'
    have hp1 := hG1 w hwr'
    have hsl : momentMapCLM basePointSpinor (bifundamentalDoubletFirstRep.groupAction (normalizedOneAdd (G w).2) (basePointSpinor + w) - basePointSpinor) = 0 := by
      have := congrArg Prod.snd hri
      simp only [slicedMomentMap] at this
      rw [hp1] at this; exact this
    have hη : ‖(G w).2‖ ≤ C * ‖w‖ := le_trans (norm_snd_le _) hbd
    refine ⟨(momentMapCLM_eq_zero_iff _ _).1 hsl, le_trans hη (mul_le_mul_of_nonneg_right hCKz (norm_nonneg w)), ?_, ?_⟩
    · have hCw : C * ‖w‖ ≤ Kz * ‖w‖ := mul_le_mul_of_nonneg_right hCKz (norm_nonneg w)
      have hηt : (G w).2 ∈ t := hrtb (by rw [mem_ball_zero_iff]; linarith)
      have h0t' : (0 : GaugeAlgebra) ∈ t := mem_of_mem_nhds ht
      have hlip := hL.dist_le_mul (G w).2 hηt 0 h0t'
      rw [dist_eq_norm, dist_eq_norm, sub_zero] at hlip
      have hf0 : bifundamentalDoubletFirstRep.groupAction (normalizedOneAdd 0) basePointSpinor = basePointSpinor := by rw [hNN.2.1, groupAction_one_apply]
      rw [hf0] at hlip
      have e1 : bifundamentalDoubletFirstRep.groupAction (normalizedOneAdd (G w).2) (basePointSpinor + w) - basePointSpinor =
          bifundamentalDoubletFirstRep.groupAction (normalizedOneAdd (G w).2) w + (bifundamentalDoubletFirstRep.groupAction (normalizedOneAdd (G w).2) basePointSpinor - basePointSpinor) := by rw [map_add]; abel
      rw [e1]
      refine le_trans (norm_add_le _ _) ?_
      rw [bifundamentalDoubletFirstRep_isQuaternionicUnitary.norm_groupAction (hNN.2.2.2.1 _).1]
      have h5 : (KL : ℝ) * ‖(G w).2‖ ≤ KL * (C * ‖w‖) := mul_le_mul_of_nonneg_left hη hKL
      rw [hKzdef]; nlinarith [norm_nonneg w]
    · intro η hη hsl'
      have hF1 : slicedMomentMap (w, η) = (w, 0) := Prod.ext rfl ((momentMapCLM_eq_zero_iff _ _).2 hsl')
      have := huniq (w, η) (by rw [Prod.norm_def]; exact max_lt hwr hη) hF1
      exact (congrArg Prod.snd this : _)

end MomentMapSlice
end MonopoleEquations
