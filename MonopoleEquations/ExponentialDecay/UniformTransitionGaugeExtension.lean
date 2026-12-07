import MonopoleEquations.ExponentialDecay.GaugePatchingDerivativeBounds
open scoped Quaternion Topology ContDiff
open Filter Metric Set
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations AnnulusGaugePatching

theorem existsUniformTransitionGaugeExtension [Fact GaugeExtensionByCutoff] [Fact FactorwiseNormalizeIsSmoothRetraction] [Fact SmoothLocalCompactness] [Fact TendstoSmoothLocallyProperties] : ExistsUniformTransitionGaugeExtension := by
  intro R gi go K hR hyp
  let h : ℕ → ℂ → GaugeAmbientAlgebra 2 2 := fun n z => go n z * star (gi n z)
  have hR0 : 0 ≤ R := by linarith
  have hAo : exteriorAnnulus R ⊆ openExterior R := inter_subset_left
  have hAi : exteriorAnnulus R ⊆ puncturedPlane ∩ ball 0 (R + 2) := exteriorAnnulus_subset_puncturedPlane_inter_ball hR0
  have hG : ∀ n, IsSmoothUnitaryGauge (exteriorAnnulus R) (h n) := fun n =>
    ⟨((hyp n).2.2.2.1.contDiffOn.mono hAo).mul (contDiffOn_star ((hyp n).1.contDiffOn.mono hAi)), fun z hz =>
      mul_mem ((hyp n).2.2.2.1.mem_unitary z (hAo hz)) (Unitary.star_mem ((hyp n).1.mem_unitary z (hAi hz)))⟩
  have hE : ∀ n, IsNegationEquivariantOn (exteriorAnnulus R) (h n) := fun n z hz =>
    mul_mul_imaginaryUnitGauge_eq ((hyp n).2.2.2.2.1 z (hAo hz))
      (star_mul_imaginaryUnitGauge_eq ((hyp n).1.mem_unitary z (hAi hz)) ((hyp n).1.mem_unitary (-z) (hAi (neg_mem_exteriorAnnulus hz))) ((hyp n).2.1 z (hAi hz)))
  have hsub : closedExterior (R + 1 / 4) ∩ ball 0 (R + 7 / 4) ⊆ exteriorAnnulus R := fun z hz => by
    have a1 : R + 1 / 4 ≤ ‖z‖ := hz.1
    have a2 : ‖z‖ < R + 7 / 4 := by simpa using hz.2
    exact ⟨show R < ‖z‖ by linarith, by simp; linarith⟩
  obtain ⟨S, hSi, hSc⟩ := exists_infinite_pairwise_close_on_closedAnnulus R h K (fun n => (hG n).contDiffOn.mono hsub) (fun n j => (hyp n).2.2.2.2.2.2 j)
  let φ : ℕ → ℕ := Nat.nth (· ∈ S)
  have hφm : StrictMono φ := Nat.nth_strictMono hSi
  have hφS : ∀ n, φ n ∈ S := Nat.nth_mem_of_infinite hSi
  obtain ⟨ρ, hρ, hρ2, kN, hkG, hkE, hk1, hkH⟩ := exists_interior_gauge_eq_one_near_zero_and_transition R hR (gi (φ 0)) (go (φ 0)) (hyp (φ 0)).1
    (hyp (φ 0)).2.1 (hyp (φ 0)).2.2.1 (hyp (φ 0)).2.2.2.1 (hyp (φ 0)).2.2.2.2.1 (hyp (φ 0)).2.2.2.2.2.1
  have H : GaugePatchingHypotheses R ρ K (fun n => h (φ n)) (h (φ 0)) kN :=
    { one_le_radius := hR, innerRadius_pos := hρ, innerRadius_le_radius_add_half := by linarith, isSmoothUnitaryGauge_seq := fun n => hG (φ n), isNegationEquivariant_seq := fun n => hE (φ n),
      isSmoothUnitaryGauge_reference := hG (φ 0), isNegationEquivariant_reference := hE (φ 0), norm_sub_reference_lt_on_closedAnnulus := fun n z hz => hSc (φ n) (hφS n) (φ 0) (hφS 0) z hz,
      iteratedFDerivBoundedOn_seq := fun n j => (hyp (φ n)).2.2.2.2.2.2 j, isSmoothUnitaryGauge_interpolant := hkG, isNegationEquivariant_interpolant := hkE, interpolant_eq_one_of_norm_le := hk1, interpolant_eq_reference_on_closedExterior := hkH }
  obtain ⟨C, hC⟩ := iteratedFDerivBoundedOn_interpolatedGaugeOnExterior H
  exact ⟨φ, fun n => interpolatedGaugeOnExterior R kN (h (φ 0)) (h (φ n)), ρ, C, hφm, hρ, fun n =>
    ⟨⟨contDiffOn_interpolatedGaugeOnExterior H n, fun z hz => interpolatedGaugeOnExterior_mem_unitary H n hz⟩, isNegationEquivariant_interpolatedGaugeOnExterior H n, fun z hz => interpolatedGaugeOnExterior_eq_one_of_norm_le H n hz,
      fun z hz => interpolatedGaugeOnExterior_eq_of_mem_closedExterior H n hz, fun j => hC n j⟩⟩

instance instFactExistsUniformTransitionGaugeExtension
    [Fact GaugeExtensionByCutoff] [Fact FactorwiseNormalizeIsSmoothRetraction] [Fact SmoothLocalCompactness] [Fact TendstoSmoothLocallyProperties] : Fact ExistsUniformTransitionGaugeExtension := ⟨existsUniformTransitionGaugeExtension⟩

end MonopoleEquations
