import MonopoleEquations.ThinTubeGluing.WindingClassLocalConstancy
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace WindingClassRadialStability

theorem hasWindingClass_of_framedDistSeedOrbit_lt [Fact ExistsOrbitTubularNeighborhood] {δ K R : ℝ} {Φ : ℂ → MatterSpace}
    (hex : ContinuousOn Φ {u | ‖u‖ = R} → 0 < R → (∀ θ : ℝ, ∃ g ∈ unitary (GaugeAmbientAlgebra 2 2),
      ‖Φ (R * Complex.exp (θ * Complex.I)) - bifundamentalDoubletFirstRep.quaternionMul (quaternionExpJ (-θ / 4)) (bifundamentalDoubletFirstRep.groupAction g basePointSpinor)‖ < δ / K) →
      HasWindingClass 1 R δ Φ ∨ HasWindingClass (-1) R δ Φ)
    (hR : 0 < R) (hc : ContinuousOn Φ {u | ‖u‖ = R})
    (hd : ∀ u, ‖u‖ = R → framedDistSeedOrbit (complexEmbedding u) (Φ u) < δ / K) :
    HasWindingClass 1 R δ Φ ∨ HasWindingClass (-1) R δ Φ :=
  hex hc hR fun θ => exists_norm_sub_lt_of_framedDistSeedOrbit_lt hR (hd _ (norm_ofReal_mul_exp_mul_I hR.le θ))

theorem hasWindingClass_mono {w R δ δ' : ℝ} {Φ : ℂ → MatterSpace} (hδ : δ ≤ δ') (h : HasWindingClass w R δ Φ) : HasWindingClass w R δ' Φ := by
  obtain ⟨g, hgc, hgu, hcl, hw⟩ := h
  exact ⟨g, hgc, hgu, fun θ hθ => (hcl θ hθ).trans_le hδ, hw⟩

theorem hasWindingClass_neg_bifundamentalSumConj {w R δ : ℝ} {Φ : ℂ → MatterSpace} (h : HasWindingClass w R δ Φ) : HasWindingClass (-w) R δ fun u => bifundamentalSumConj (Φ u) := by
  obtain ⟨g, hgc, hgu, hcl, hw⟩ := h
  have hcc := QuaternionicRepresentationFacts.conjFactorIsAutomorphism 2 2 0
  refine ⟨fun θ => GaugeAmbientAlgebra.conjFactor 0 (g θ) * seedSwap, ?_, fun θ => ?_, fun θ hθ => ?_, ?_⟩
  · exact (hcc.2.2.2.2.2.2.continuous.comp hgc).mul continuous_const
  · exact Submonoid.mul_mem _ ((hcc.2.1 (g θ)).2.2 (hgu θ)) seedSwap_mem_unitary
  · rw [← bifundamentalSumConj_orbit_basePointSpinor, ← map_sub, norm_bifundamentalSumConj]; exact hcl θ hθ
  · simp only [conjFactor_mul_seedSwap_apply_one]; rw [norm_mul_imaginaryUnits_sub_smul_eq]; exact hw

theorem threeHalvesRadius_complexEmbedding (u : ℂ) : threeHalvesRadius (complexEmbedding u) = ‖u‖ ^ (3 / 2 : ℝ) := by
  unfold threeHalvesRadius threeHalvesPow
  rw [complexCoord_complexEmbedding]
  rcases eq_or_ne u 0 with rfl | hu
  · rw [Complex.zero_cpow (by norm_num), norm_zero, Real.zero_rpow (by norm_num)]
  · rw [Complex.norm_cpow_of_ne_zero hu]
    have h1 : (3 / 2 : ℂ).re = 3 / 2 := by norm_num
    have h2 : (3 / 2 : ℂ).im = 0 := by norm_num
    rw [h1, h2, mul_zero, Real.exp_zero, div_one]

theorem continuous_complexEmbedding : Continuous complexEmbedding := by
  unfold complexEmbedding
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

theorem hasWindingClass_groupAction {w R δ J : ℝ} {Φ : ℂ → MatterSpace} {g : RealFourSpace → GaugeAmbientAlgebra 2 2} (hR : 0 < R) (hJ : R ^ (3 / 2 : ℝ) < J)
    (hg : IsSmoothUnitaryOn g (tube J)) (h : HasWindingClass w R δ Φ) : HasWindingClass w R δ fun u => bifundamentalDoubletFirstRep.groupAction (g (complexEmbedding u)) (Φ u) := by
  obtain ⟨g₀, hgc, hgu, hcl, hw⟩ := h
  have hmem : ∀ θ : ℝ, complexEmbedding ((R : ℂ) * Complex.exp (θ * Complex.I)) ∈ tube J := fun θ => by
    show threeHalvesRadius _ < J
    rw [threeHalvesRadius_complexEmbedding, norm_ofReal_mul_exp_mul_I hR.le]; exact hJ
  refine ⟨fun θ => g (complexEmbedding ((R : ℂ) * Complex.exp (θ * Complex.I))) * g₀ θ, ?_,
    fun θ => Submonoid.mul_mem _ (hg.mem_unitary _ (hmem θ)) (hgu θ), fun θ hθ => ?_, ?_⟩
  · exact (hg.contDiffOn.continuousOn.comp_continuous (continuous_complexEmbedding.comp (by fun_prop)) hmem).mul hgc
  · simp only
    rw [groupAction_mul, ← groupAction_quaternionMul, ← map_sub, norm_groupAction (hg.mem_unitary _ (hmem θ))]; exact hcl θ hθ
  · have e : (R : ℂ) * Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) =
        (R : ℂ) * Complex.exp (((0 : ℝ) : ℂ) * Complex.I) := by
      rw [show ((2 * Real.pi : ℝ) : ℂ) * Complex.I = 2 * Real.pi * Complex.I by push_cast; ring,
        Complex.exp_two_pi_mul_I]
      simp
    simp only [Prod.fst_mul, Pi.mul_apply]
    rw [e, norm_mul_imaginaryUnits_sub_smul_of_norm_eq_one (((mem_unitary_iff _).1 (hg.mem_unitary _ (hmem 0))).1 1)]; exact hw

theorem hasWindingClass_of_norm_sub_lt {K δ R w : ℝ} {Φ Φ' : ℂ → MatterSpace}
    (huq : ∀ w w', IsSign w → IsSign w' → HasWindingClass w R (2 * δ) Φ' → HasWindingClass w' R (2 * δ) Φ' → w = w')
    (hex : HasWindingClass 1 R δ Φ' ∨ HasWindingClass (-1) R δ Φ') (hK : 1 ≤ K) (hδ : 0 < δ) (hw : IsSign w)
    (hclose : ∀ u, ‖u‖ = R → ‖Φ' u - Φ u‖ < δ / K) (hR : 0 < R) (h : HasWindingClass w R δ Φ) : HasWindingClass w R δ Φ' := by
  have h2 : HasWindingClass w R (2 * δ) Φ' := by
    obtain ⟨g, hgc, hgu, hcl, hwd⟩ := h
    refine ⟨g, hgc, hgu, fun θ hθ => ?_, hwd⟩
    have a1 := hclose _ (norm_ofReal_mul_exp_mul_I hR.le θ)
    have a2 := hcl θ hθ
    have a3 : δ / K ≤ δ := div_le_self hδ.le hK
    calc _ ≤ ‖Φ' (R * Complex.exp (θ * Complex.I)) - Φ (R * Complex.exp (θ * Complex.I))‖ +
          ‖Φ (R * Complex.exp (θ * Complex.I)) - bifundamentalDoubletFirstRep.quaternionMul (quaternionExpJ (-θ / 4)) (bifundamentalDoubletFirstRep.groupAction (g θ) basePointSpinor)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < 2 * δ := by linarith
  rcases hex with h1 | h1
  · have := huq w 1 hw (Or.inl rfl) h2 (hasWindingClass_mono (by linarith) h1); rw [this]; exact h1
  · have := huq w (-1) hw (Or.inr rfl) h2 (hasWindingClass_mono (by linarith) h1); rw [this]; exact h1

end WindingClassRadialStability
open WindingClassRadialStability

theorem windingClassProperties_of_signClassWellDefined [Fact SignClassWellDefined] [Fact ExistsOrbitTubularNeighborhood] : WindingClassProperties := by
  obtain ⟨δ₀, hδ₀, K, hK, hC⟩ := (Fact.out : SignClassWellDefined)
  refine ⟨δ₀ / 2, by positivity, K, hK, fun δ hδ hδ3 R R' w Φ hR hRR hw hc hd => ?_⟩
  have hδ0 : δ ≤ δ₀ := by linarith
  have hann : ∀ r ∈ Icc R R', ContinuousOn Φ {u | ‖u‖ = r} := fun r hr => hc.mono fun u hu => by
    simp only [Set.mem_setOf_eq] at hu ⊢; rw [hu]; exact hr
  have hex : ∀ r ∈ Icc R R', HasWindingClass 1 r δ Φ ∨ HasWindingClass (-1) r δ Φ := fun r hr =>
    hasWindingClass_of_framedDistSeedOrbit_lt ((hC δ hδ0 r Φ).2.2) (hR.trans_le hr.1) (hann r hr)
      fun u hu => hd u (by rw [hu]; exact hr.1) (by rw [hu]; exact hr.2)
  have huq' : ∀ δ' ≤ δ₀, ∀ r (Ψ : ℂ → MatterSpace), ¬ (HasWindingClass 1 r δ' Ψ ∧ HasWindingClass (-1) r δ' Ψ) :=
    fun δ' h r Ψ ⟨h1, h2⟩ => by
      have := (hC δ' h r Ψ).1 1 (-1) (Or.inl rfl) (Or.inr rfl) h1 h2; norm_num at this
  have hR0 : R ∈ Icc R R' := ⟨le_rfl, hRR⟩
  refine ⟨hasWindingClass_iff_of_unique_sign hR hRR hc hex (fun r _ => huq' δ hδ0 r Φ) w hw, hex R hR0, huq' δ hδ0 R Φ, ?_,
    hasWindingClass_neg_bifundamentalSumConj, fun u => framedDistSeedOrbit_bifundamentalSumConj u (Φ u), fun J g hJ hg h => hasWindingClass_groupAction hR hJ hg h, ?_⟩
  · intro δ' h1 h2
    refine ⟨hasWindingClass_mono h1, fun h => ?_⟩
    rcases hex R hR0 with h3 | h3
    · have := (hC δ' (by linarith) R Φ).1 w 1 hw (Or.inl rfl) h (hasWindingClass_mono h1 h3); rw [this]; exact h3
    · have := (hC δ' (by linarith) R Φ).1 w (-1) hw (Or.inr rfl) h (hasWindingClass_mono h1 h3); rw [this]; exact h3
  · intro Φ' hc' hd' h
    exact hasWindingClass_of_norm_sub_lt (fun w w' a b => (hC (2 * δ) (by linarith) R Φ').1 w w' a b)
      (hasWindingClass_of_framedDistSeedOrbit_lt (hC δ hδ0 R Φ').2.2 hR hc' fun u hu => (hd' u hu).1) hK hδ hw
      (fun u hu => (hd' u hu).2) hR h

instance instFactWindingClassProperties [Fact SignClassWellDefined] [Fact ExistsOrbitTubularNeighborhood] : Fact WindingClassProperties := ⟨windingClassProperties_of_signClassWellDefined⟩

end MonopoleEquations
