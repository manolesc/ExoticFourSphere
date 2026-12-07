import MonopoleEquations.LinearizationLimits.CutoffDefectBound
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ShiftedInverseEnergyEstimate

theorem tendsto_zero_of_forall_eventually_norm_le_mul {ι : Type} {l : Filter ι} {a : ι → ℝ} {D : ℝ}
    (h : ∀ δ > 0, ∀ᶠ n in l, ‖a n‖ ≤ δ * D) : Tendsto a l (𝓝 0) := by
  rw [NormedAddGroup.tendsto_nhds_zero]
  intro ε hε
  have hp : 0 < |D| + 1 := by positivity
  refine (h (ε / (|D| + 1)) (by positivity)).mono fun n hn => hn.trans_lt ?_
  rw [div_mul_eq_mul_div, div_lt_iff₀ hp]
  nlinarith [le_abs_self D]

theorem eventually_mem_unitary_of_isCompact {r s : ℕ} {ι : Type} {l : Filter ι} {g : ι → RealFourSpace → GaugeAmbientAlgebra r s} {U K : Set RealFourSpace}
    (h : EventuallyUnitaryLocally l g U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∀ᶠ n in l, ∀ x ∈ K, g n x ∈ unitary (GaugeAmbientAlgebra r s) := by
  refine hK.induction_on (p := fun K => ∀ᶠ n in l, ∀ x ∈ K, g n x ∈ unitary (GaugeAmbientAlgebra r s))
    (Eventually.of_forall fun _ _ hx => hx.elim) (fun s t hst ht => ht.mono fun n hn x hx => hn x (hst hx))
    (fun s t hs ht => (hs.and ht).mono fun n hn x hx => hx.elim (hn.1 x) (hn.2 x)) fun x hx => ?_
  obtain ⟨ρ, hρ, hu⟩ := h x (hKU hx)
  exact ⟨ball x ρ, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hρ),
    hu.mono fun n hn y hy => hn.mem_unitary y hy⟩

theorem eventually_norm_sub_le_of_isCompact [Fact TendstoSmoothLocallyProperties] {ι W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {l : Filter ι} {U K : Set RealFourSpace} {F : ι → RealFourSpace → W} {G : RealFourSpace → W} (h : TendstoSmoothLocally l U F G) (hK : IsCompact K)
    (hKU : K ⊆ U) : ∀ δ > 0, ∀ᶠ n in l, ∀ x ∈ K, ‖F n x - G x‖ ≤ δ := by
  have hu := ((((Fact.out : TendstoSmoothLocallyProperties) ι RealFourSpace W U F G).1 l h).2.2.2.1 K hKU hK).1
  rw [Metric.tendstoUniformlyOn_iff] at hu
  intro δ hδ
  filter_upwards [hu δ hδ] with n hn x hx
  rw [← dist_eq_norm, dist_comm]
  exact (hn x hx).le

theorem setIntegral_le_of_le_mul_add {K : Set RealFourSpace} (hK : IsCompact K) {F h₁ h₂ h₃ : RealFourSpace → ℝ} {c δ : ℝ}
    (h1 : ContinuousOn h₁ K) (h2 : ContinuousOn h₂ K) (h3 : ContinuousOn h₃ K) (hF0 : ∀ x ∈ K, 0 ≤ F x)
    (hle : ∀ x ∈ K, F x ≤ c * (h₁ x + h₂ x + δ + h₃ x)) :
    ∫ x in K, F x ≤ c * ((∫ x in K, h₁ x) + (∫ x in K, h₂ x) + δ * volume.real K + ∫ x in K, h₃ x) := by
  have i1 : IntegrableOn h₁ K := h1.integrableOn_compact hK
  have i2 : IntegrableOn h₂ K := h2.integrableOn_compact hK
  have i3 : IntegrableOn h₃ K := h3.integrableOn_compact hK
  have i0 : IntegrableOn (fun _ : RealFourSpace => δ) K := continuousOn_const.integrableOn_compact hK
  have hm := hK.measurableSet
  have hI : IntegrableOn (fun x => c * (h₁ x + h₂ x + δ + h₃ x)) K :=
    (((i1.add i2).add i0).add i3).const_mul c
  refine (integral_mono_of_nonneg ((ae_restrict_iff' hm).mpr (Eventually.of_forall hF0)) hI
    ((ae_restrict_iff' hm).mpr (Eventually.of_forall hle))).trans (le_of_eq ?_)
  rw [integral_const_mul, integral_add (f := fun x => h₁ x + h₂ x + δ) (g := h₃) ((i1.add i2).add i0) i3,
    integral_add (f := fun x => h₁ x + h₂ x) (g := fun _ => δ) (i1.add i2) i0,
    integral_add (f := h₁) (g := h₂) i1 i2, setIntegral_const, smul_eq_mul, mul_comm (volume.real K)]

end ShiftedInverseEnergyEstimate
end MonopoleEquations
