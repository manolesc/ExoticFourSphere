import MonopoleEquations.ExponentialDecay.GaugePatchingInterpolation
open scoped Quaternion Topology ContDiff
open Filter Metric Set
noncomputable section
namespace MonopoleEquations
namespace AnnulusGaugePatching
open PlanarFieldEquations

structure GaugePatchingHypotheses (R ρ : ℝ) (K : ℕ → ℝ) (hs : ℕ → ℂ → GaugeAmbientAlgebra 2 2) (H0 kN : ℂ → GaugeAmbientAlgebra 2 2) : Prop where
  one_le_radius : 1 ≤ R
  innerRadius_pos : 0 < ρ
  innerRadius_le_radius_add_half : ρ ≤ R + 1 / 2
  isSmoothUnitaryGauge_seq : ∀ n, IsSmoothUnitaryGauge (exteriorAnnulus R) (hs n)
  isNegationEquivariant_seq : ∀ n, IsNegationEquivariantOn (exteriorAnnulus R) (hs n)
  isSmoothUnitaryGauge_reference : IsSmoothUnitaryGauge (exteriorAnnulus R) H0
  isNegationEquivariant_reference : IsNegationEquivariantOn (exteriorAnnulus R) H0
  norm_sub_reference_lt_on_closedAnnulus : ∀ n, ∀ z ∈ closedAnnulus R, ‖hs n z - H0 z‖ < 1 / 4
  iteratedFDerivBoundedOn_seq : ∀ n j, IteratedFDerivBoundedOn j (K j) (hs n) (closedExterior (R + 1 / 4) ∩ ball 0 (R + 7 / 4))
  isSmoothUnitaryGauge_interpolant : IsSmoothUnitaryGauge (ball 0 (R + 2)) kN
  isNegationEquivariant_interpolant : IsNegationEquivariantOn (ball 0 (R + 2)) kN
  interpolant_eq_one_of_norm_le : ∀ z : ℂ, ‖z‖ ≤ ρ → kN z = 1
  interpolant_eq_reference_on_closedExterior : ∀ z ∈ closedExterior (R + 1 / 2) ∩ ball 0 (R + 2), kN z = H0 z

theorem exteriorAnnulus_subset_ball (R : ℝ) : exteriorAnnulus R ⊆ ball 0 (R + 2) := fun _ hz => hz.2

theorem contDiffOn_interpolatedTransition {R : ℝ} {H0 : ℂ → GaugeAmbientAlgebra 2 2} (hH : IsSmoothUnitaryGauge (exteriorAnnulus R) H0) :
    ContDiffOn ℝ ∞ (interpolatedTransition R H0) {p : ℂ × GaugeAmbientAlgebra 2 2 | p.1 ∈ exteriorAnnulus R} := by
  have h1 : ContDiffOn ℝ ∞ (fun p : ℂ × GaugeAmbientAlgebra 2 2 => H0 p.1) {p : ℂ × GaugeAmbientAlgebra 2 2 | p.1 ∈ exteriorAnnulus R} :=
    hH.contDiffOn.comp contDiffOn_fst (fun p hp => hp)
  have h2 : ContDiffOn ℝ ∞ (fun p : ℂ × GaugeAmbientAlgebra 2 2 => radialCutoff (R + 5 / 8) (R + 1) p.1)
      {p : ℂ × GaugeAmbientAlgebra 2 2 | p.1 ∈ exteriorAnnulus R} := ((radialCutoff_contDiff _ _).comp contDiff_fst).contDiffOn
  exact contDiffOn_const.add (h2.smul ((contDiffOn_snd.mul (contDiffOn_star h1)).sub contDiffOn_const))

section
variable [Fact FactorwiseNormalizeIsSmoothRetraction]

theorem isOpen_interpolationDomain {R : ℝ} {H0 : ℂ → GaugeAmbientAlgebra 2 2} (hH : IsSmoothUnitaryGauge (exteriorAnnulus R) H0) : IsOpen (interpolationDomain R H0) :=
  (contDiffOn_interpolatedTransition hH).continuousOn.isOpen_inter_preimage ((isOpen_exteriorAnnulus R).preimage continuous_fst)
    (((Fact.out : FactorwiseNormalizeIsSmoothRetraction) 2 2).2.2.1 1)

theorem contDiffOn_normalizedInterpolatedGauge {R : ℝ} {H0 kN : ℂ → GaugeAmbientAlgebra 2 2} (hH : IsSmoothUnitaryGauge (exteriorAnnulus R) H0) (hk : IsSmoothUnitaryGauge (ball 0 (R + 2)) kN) :
    ContDiffOn ℝ ∞ (normalizedInterpolatedGauge R kN H0) (interpolationDomain R H0) := by
  have hn := ((Fact.out : FactorwiseNormalizeIsSmoothRetraction) 2 2).2.2.2.1
  exact (hn.comp ((contDiffOn_interpolatedTransition hH).mono inter_subset_left) (fun p hp => hp.2)).mul
    (hk.contDiffOn.comp contDiffOn_fst (fun p hp => exteriorAnnulus_subset_ball R hp.1.out))

variable {R ρ : ℝ} {K : ℕ → ℝ} {hs : ℕ → ℂ → GaugeAmbientAlgebra 2 2} {H0 kN : ℂ → GaugeAmbientAlgebra 2 2}

theorem mk_mem_interpolationDomain (H : GaugePatchingHypotheses R ρ K hs H0 kN) (n : ℕ) {z : ℂ} (hz : z ∈ overlapAnnulus R) :
    (z, hs n z) ∈ interpolationDomain R H0 := by
  obtain ⟨h0, hK⟩ := mem_inter_of_mem_overlapAnnulus hz
  exact ⟨h0, interpolatedTransition_mem_unitaryThickening R H0 (H.isSmoothUnitaryGauge_reference.mem_unitary z h0) (H.norm_sub_reference_lt_on_closedAnnulus n z hK).le⟩

theorem interpolatedGaugeOnExterior_eq_of_mem_overlapAnnulus (n : ℕ) {z : ℂ} (hz : z ∈ overlapAnnulus R) : interpolatedGaugeOnExterior R kN H0 (hs n) z = normalizedInterpolatedGauge R kN H0 (z, hs n z) := by
  have : ¬ ‖z‖ ≤ R + 1 / 2 := not_le.2 hz.1
  simp only [interpolatedGaugeOnExterior, if_neg this]

theorem interpolatedGaugeOnExterior_eq_of_norm_lt (H : GaugePatchingHypotheses R ρ K hs H0 kN) (n : ℕ) {z : ℂ} (hz : ‖z‖ < R + 5 / 8) :
    interpolatedGaugeOnExterior R kN H0 (hs n) z = kN z := by
  unfold interpolatedGaugeOnExterior
  split_ifs
  · rfl
  · exact normalizedInterpolatedGauge_eq_of_norm_le (by linarith [H.one_le_radius]) kN H0 _ hz.le

theorem contDiffOn_prodMk_overlapAnnulus (H : GaugePatchingHypotheses R ρ K hs H0 kN) (n : ℕ) :
    ContDiffOn ℝ ∞ (fun z => (z, hs n z)) (overlapAnnulus R) :=
  contDiffOn_id.prodMk ((H.isSmoothUnitaryGauge_seq n).contDiffOn.mono fun _ hz => (mem_inter_of_mem_overlapAnnulus hz).1)

theorem contDiffOn_interpolatedGaugeOnExterior (H : GaugePatchingHypotheses R ρ K hs H0 kN) (n : ℕ) :
    ContDiffOn ℝ ∞ (interpolatedGaugeOnExterior R kN H0 (hs n)) (ball 0 (R + 3 / 2)) := by
  apply contDiffOn_of_locally_contDiffOn
  intro x hx
  by_cases hxr : ‖x‖ < R + 5 / 8
  · refine ⟨ball 0 (R + 5 / 8), isOpen_ball, by simpa using hxr, ?_⟩
    refine (H.isSmoothUnitaryGauge_interpolant.contDiffOn.mono ?_).congr fun z hz => interpolatedGaugeOnExterior_eq_of_norm_lt H n (by simpa using hz.2)
    exact fun z hz => ball_subset_ball (by linarith) hz.1
  · refine ⟨{z | R + 1 / 2 < ‖z‖}, isOpen_lt continuous_const continuous_norm,
      show R + 1 / 2 < ‖x‖ by linarith, ?_⟩
    have hc := (contDiffOn_normalizedInterpolatedGauge H.isSmoothUnitaryGauge_reference H.isSmoothUnitaryGauge_interpolant).comp (contDiffOn_prodMk_overlapAnnulus H n) (fun z hz => mk_mem_interpolationDomain H n hz)
    refine (hc.mono fun z hz => ⟨hz.2, hz.1⟩).congr fun z hz => interpolatedGaugeOnExterior_eq_of_mem_overlapAnnulus n ⟨hz.2, hz.1⟩

theorem interpolatedGaugeOnExterior_mem_unitary (H : GaugePatchingHypotheses R ρ K hs H0 kN) (n : ℕ) {z : ℂ} (hz : z ∈ ball 0 (R + 3 / 2)) :
    interpolatedGaugeOnExterior R kN H0 (hs n) z ∈ unitary (GaugeAmbientAlgebra 2 2) := by
  have hz2 : z ∈ ball 0 (R + 2) := ball_subset_ball (by linarith) hz
  unfold interpolatedGaugeOnExterior
  split_ifs with h
  · exact H.isSmoothUnitaryGauge_interpolant.mem_unitary z hz2
  · have hAP : z ∈ overlapAnnulus R := ⟨not_le.1 h, hz⟩
    exact mul_mem (((Fact.out : FactorwiseNormalizeIsSmoothRetraction) 2 2).2.2.2.2.1 _ (mk_mem_interpolationDomain H n hAP).2) (H.isSmoothUnitaryGauge_interpolant.mem_unitary z hz2)

theorem isNegationEquivariant_interpolatedGaugeOnExterior (H : GaugePatchingHypotheses R ρ K hs H0 kN) (n : ℕ) : IsNegationEquivariantOn (ball 0 (R + 3 / 2)) (interpolatedGaugeOnExterior R kN H0 (hs n)) := by
  intro z hz
  have hz' : -z ∈ ball 0 (R + 3 / 2) := by simpa using hz
  have hz2 : z ∈ ball 0 (R + 2) := ball_subset_ball (by linarith) hz
  by_cases h : ‖z‖ ≤ R + 1 / 2
  · have h' : ‖-z‖ ≤ R + 1 / 2 := by rwa [norm_neg]
    simp only [interpolatedGaugeOnExterior, if_pos h, if_pos h']
    exact H.isNegationEquivariant_interpolant z hz2
  · have h' : ¬ ‖-z‖ ≤ R + 1 / 2 := by rwa [norm_neg]
    simp only [interpolatedGaugeOnExterior, if_neg h, if_neg h', normalizedInterpolatedGauge]
    have hA : z ∈ exteriorAnnulus R := (mem_inter_of_mem_overlapAnnulus (show z ∈ overlapAnnulus R from ⟨not_le.1 h, hz⟩)).1
    have hA' := neg_mem_exteriorAnnulus hA
    have hx : hs n z * star (H0 z) * imaginaryUnitGauge = imaginaryUnitGauge * (hs n (-z) * star (H0 (-z))) :=
      mul_mul_imaginaryUnitGauge_eq (H.isNegationEquivariant_seq n z hA) (star_mul_imaginaryUnitGauge_eq (H.isSmoothUnitaryGauge_reference.mem_unitary z hA) (H.isSmoothUnitaryGauge_reference.mem_unitary (-z) hA') (H.isNegationEquivariant_reference z hA))
    have hG : interpolatedTransition R H0 (z, hs n z) * imaginaryUnitGauge = imaginaryUnitGauge * interpolatedTransition R H0 (-z, hs n (-z)) := by
      simp only [interpolatedTransition, radialCutoff_neg]
      exact one_add_smul_sub_one_intertwines_imaginaryUnitGauge _ _ _ hx
    obtain ⟨-, -, -, -, -, hNmul, -⟩ := (Fact.out : FactorwiseNormalizeIsSmoothRetraction) 2 2
    have e1 : ∀ a, GaugeAmbientAlgebra.factorwiseNormalize (a * imaginaryUnitGauge) = GaugeAmbientAlgebra.factorwiseNormalize a * imaginaryUnitGauge := fun a => by
      simpa using hNmul 1 (one_mem _) imaginaryUnitGauge imaginaryUnitGauge_mem_unitary a
    have e2 : ∀ a, GaugeAmbientAlgebra.factorwiseNormalize (imaginaryUnitGauge * a) = imaginaryUnitGauge * GaugeAmbientAlgebra.factorwiseNormalize a := fun a => by
      simpa using hNmul imaginaryUnitGauge imaginaryUnitGauge_mem_unitary 1 (one_mem _) a
    rw [mul_assoc, H.isNegationEquivariant_interpolant z hz2, ← mul_assoc, ← e1, hG, e2, mul_assoc]

theorem interpolatedGaugeOnExterior_eq_one_of_norm_le (H : GaugePatchingHypotheses R ρ K hs H0 kN) (n : ℕ) {z : ℂ} (hz : ‖z‖ ≤ ρ) : interpolatedGaugeOnExterior R kN H0 (hs n) z = 1 := by
  have : ‖z‖ ≤ R + 1 / 2 := hz.trans H.innerRadius_le_radius_add_half
  simp only [interpolatedGaugeOnExterior, if_pos this, H.interpolant_eq_one_of_norm_le z hz]

theorem interpolatedGaugeOnExterior_eq_of_mem_closedExterior (H : GaugePatchingHypotheses R ρ K hs H0 kN) (n : ℕ) {z : ℂ} (hz : z ∈ closedExterior (R + 1) ∩ ball 0 (R + 3 / 2)) :
    interpolatedGaugeOnExterior R kN H0 (hs n) z = hs n z := by
  have h1 : R + 1 ≤ ‖z‖ := hz.1
  have hAP : z ∈ overlapAnnulus R := ⟨show R + 1 / 2 < ‖z‖ by linarith, hz.2⟩
  have hA := (mem_inter_of_mem_overlapAnnulus hAP).1
  have hz2 : z ∈ ball 0 (R + 2) := exteriorAnnulus_subset_ball R hA
  have hu : hs n z * star (H0 z) ∈ unitary (GaugeAmbientAlgebra 2 2) :=
    mul_mem ((H.isSmoothUnitaryGauge_seq n).mem_unitary z hA) (Unitary.star_mem (H.isSmoothUnitaryGauge_reference.mem_unitary z hA))
  rw [interpolatedGaugeOnExterior_eq_of_mem_overlapAnnulus n hAP, normalizedInterpolatedGauge, interpolatedTransition_eq_of_le_norm (by linarith [H.one_le_radius]) H0 _ h1,
    (((Fact.out : FactorwiseNormalizeIsSmoothRetraction) 2 2).2.1 _ hu).2.1, H.interpolant_eq_reference_on_closedExterior z ⟨show R + 1 / 2 ≤ ‖z‖ by linarith, hz2⟩,
    mul_assoc, Unitary.star_mul_self_of_mem (H.isSmoothUnitaryGauge_reference.mem_unitary z hA), mul_one]

end

end AnnulusGaugePatching
end MonopoleEquations
