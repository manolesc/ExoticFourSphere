import MonopoleEquations.SectionSpacesAndFibreAlgebras.HigherOrderCompactness
open scoped Topology RealInnerProductSpace ContDiff Manifold
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace JetNormCompactness

theorem exists_smooth_cutoff_eventuallyEq_one {K K' : Set RealFourSpace} (hK : IsCompact K) (hsub : K ⊆ interior K') (hK'c : IsClosed K') :
    ∃ χ : RealFourSpace → ℝ, ContDiff ℝ ∞ χ ∧ (∀ x ∈ K, χ =ᶠ[𝓝 x] fun _ => (1 : ℝ)) ∧ tsupport χ ⊆ K' := by
  obtain ⟨f, h1, h0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, RealFourSpace) (n := ⊤)
    hK.isClosed (t := interior K') (by rwa [interior_interior])
  refine ⟨f, contMDiff_iff_contDiff.mp f.contMDiff, fun x hx => h1.filter_mono (nhds_le_nhdsSet hx), ?_⟩
  refine closure_minimal (fun x hx => ?_) hK'c
  by_contra h
  exact hx (h0 x (fun h' => h (interior_subset h')))

theorem jetNormSq_congr_of_eventuallyEq {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {F G : RealFourSpace → V} {x : RealFourSpace}
    (h : F =ᶠ[𝓝 x] G) (k : ℕ) : jetNormSq k F x = jetNormSq k G x := by
  unfold jetNormSq
  exact Finset.sum_congr rfl fun j _ => by rw [(h.iteratedFDeriv ℝ j).eq_of_nhds]

end JetNormCompactness

open JetNormCompactness in
theorem flatCompactJetEmbedding_of_estimates [hJ : Fact LocalJetEstimates] [Fact MollifierConvolutionEstimates] [Fact FlatPointwiseJetBound] : FlatCompactJetEmbedding := by
  intro W _ _ _ K K' U k f C hN hf hC
  obtain ⟨χ, hχ, h1, hχs⟩ := exists_smooth_cutoff_eventuallyEq_one hN.isCompact_inner hN.subset_interior hN.isCompact_outer.isClosed
  let g : ℕ → RealFourSpace → W := fun n y => χ y • f n y
  have hg : ∀ n, ContDiff ℝ ∞ (g n) := by
    intro n
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ U
    · exact hχ.contDiffAt.smul ((hf n).contDiffAt (hN.isOpen.mem_nhds hx))
    · have hx' : x ∉ tsupport χ := fun h => hx (hN.subset_open (hχs h))
      have ev : g n =ᶠ[𝓝 x] fun _ => (0 : W) := by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hx'] with y hy
        simp [g, image_eq_zero_of_notMem_tsupport hy]
      exact contDiffAt_const.congr_of_eventuallyEq ev
  have hts : ∀ n, tsupport (g n) ⊆ K' := fun n =>
    (tsupport_smul_subset_left χ (f n)).trans hχs
  obtain ⟨hJ1, -, -, -, hJ5⟩ := hJ.out W W W K' U (k + 1) hN.isCompact_outer hN.isOpen hN.subset_open
  obtain ⟨Cj, hCj⟩ := hJ1 (fun y => χ y • ContinuousLinearMap.id ℝ W)
    ((hχ.smul contDiff_const).contDiffOn)
  have hbd : ∀ n, integralJetNormSq K' (k + 1) (g n) ≤ max Cj 0 * C := by
    intro n
    have hc5 := (hJ5 (f n) (f n) (hf n) (hf n)).1
    have e : integralJetNormSq K' (k + 1) (g n) ≤ ∫ x in K', max Cj 0 * jetNormSq (k + 1) (f n) x := by
      apply setIntegral_mono_on ((continuous_jetNormSq (hg n) (k + 1)).continuousOn.integrableOn_compact hN.isCompact_outer)
        ((continuousOn_const.mul (hc5.mono hN.subset_open)).integrableOn_compact hN.isCompact_outer)
        hN.isCompact_outer.isClosed.measurableSet
      intro x hx
      have := hCj (f n) (hf n) x hx
      have hgn : (fun y => (χ y • ContinuousLinearMap.id ℝ W) (f n y)) = g n := by
        funext y; simp [g]
      rw [hgn] at this
      exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (jetNormSq_nonneg _ _ _))
    rw [integral_const_mul] at e
    exact e.trans (mul_le_mul_of_nonneg_left (hC n) (le_max_right _ _))
  obtain ⟨φ, hφ, hc⟩ := exists_subseq_integralJetNormSq_sub_small k hN.isCompact_outer g (max Cj 0 * C) hg hts hbd
  refine ⟨φ, hφ, fun ε hε => ?_⟩
  obtain ⟨N, hN'⟩ := hc ε hε
  refine ⟨N, fun a ha b hb => ?_⟩
  have eq : integralJetNormSq K k (f (φ a) - f (φ b)) = integralJetNormSq K k (g (φ a) - g (φ b)) := by
    unfold integralJetNormSq
    refine setIntegral_congr_fun hN.isCompact_inner.isClosed.measurableSet (fun x hx => jetNormSq_congr_of_eventuallyEq ?_ k)
    filter_upwards [h1 x hx] with y hy
    simp [g, hy]
  rw [eq]
  exact (integralJetNormSq_mono_set hN.isCompact_outer (hN.subset_interior.trans interior_subset) ((hg _).sub (hg _)) k).trans_lt
    (hN' a ha b hb)

instance instFactFlatCompactEmbedding [Fact LocalJetEstimates] [Fact MollifierConvolutionEstimates]
    [Fact FlatPointwiseJetBound] : Fact FlatCompactJetEmbedding := ⟨flatCompactJetEmbedding_of_estimates⟩

end MonopoleEquations
