import MonopoleEquations.ThinTubeGluing.TubeBoxInclusions
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace TubeModelComparison

theorem iteratedFDeriv_congr_of_eqOn {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {f g : RealFourSpace → W} {U : Set RealFourSpace}
    (hU : IsOpen U) (h : EqOn f g U) {x : RealFourSpace} (hx : x ∈ U) (j : ℕ) :
    iteratedFDeriv ℝ j f x = iteratedFDeriv ℝ j g x := by
  have hev : f =ᶠ[𝓝 x] g := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact h hy
  exact (Filter.EventuallyEq.iteratedFDeriv ℝ hev j).eq_of_nhds

theorem norm_orthogonalSumFst_le_one : ‖orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    rw [one_mul]; exact WithLp.norm_fst_le (x := v)

theorem norm_orthogonalSumSnd_le_one : ‖orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    rw [one_mul]; exact WithLp.norm_snd_le (x := v)

theorem norm_iteratedFDeriv_potentialPart_le {f : RealFourSpace → FieldSpace} {x : RealFourSpace} (hf : ContDiffAt ℝ ∞ f x) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (potentialPart f) x‖ ≤ ‖iteratedFDeriv ℝ j f x‖ := by
  have h := (orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace).norm_iteratedFDeriv_comp_left hf (n := j) (by exact_mod_cast le_top)
  have h2 : (orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace ∘ f) = potentialPart f := rfl
  rw [h2] at h
  exact h.trans (mul_le_of_le_one_left (norm_nonneg _) norm_orthogonalSumFst_le_one)

theorem norm_iteratedFDeriv_spinorPart_le {f : RealFourSpace → FieldSpace} {x : RealFourSpace} (hf : ContDiffAt ℝ ∞ f x) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (spinorPart f) x‖ ≤ ‖iteratedFDeriv ℝ j f x‖ := by
  have h := (orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace).norm_iteratedFDeriv_comp_left hf (n := j) (by exact_mod_cast le_top)
  have h2 : (orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace ∘ f) = spinorPart f := rfl
  rw [h2] at h
  exact h.trans (mul_le_of_le_one_left (norm_nonneg _) norm_orthogonalSumSnd_le_one)

theorem jetNormSq_le_of_norm_iteratedFDeriv_le {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : RealFourSpace → W} {x : RealFourSpace} {k : ℕ} {θ : ℝ}
    (h : ∀ j ≤ k, ‖iteratedFDeriv ℝ j f x‖ ≤ θ) : jetNormSq k f x ≤ (k + 1) * θ ^ 2 := by
  unfold jetNormSq
  calc ∑ j ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ j f x‖ ^ 2
      ≤ ∑ _j ∈ Finset.range (k + 1), θ ^ 2 := Finset.sum_le_sum fun j hj =>
        pow_le_pow_left₀ (norm_nonneg _) (h j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))) 2
    _ = (k + 1) * θ ^ 2 := by simp

theorem integralJetNormSq_le_of_jetNormSq_le {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : RealFourSpace → W} {K : Set RealFourSpace} {k : ℕ} {C : ℝ}
    (hK : volume K < ⊤) (h : ∀ x ∈ K, jetNormSq k f x ≤ C) : integralJetNormSq K k f ≤ C * volume.real K := by
  have hnn : ∀ x, 0 ≤ jetNormSq k f x := fun x => Finset.sum_nonneg fun j _ => sq_nonneg _
  have := norm_setIntegral_le_of_norm_le_const (f := jetNormSq k f) hK (C := C) fun x hx => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn x)]; exact h x hx
  exact (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact this)

theorem mixedIntegralJetNormSq_le_of_norm_iteratedFDeriv_le {f : RealFourSpace → FieldSpace} {K : Set RealFourSpace} {θ : ℝ} (hK : volume K < ⊤) (hf : ∀ x ∈ K, ContDiffAt ℝ ∞ f x)
    (h : ∀ x ∈ K, ∀ j ≤ 9, ‖iteratedFDeriv ℝ j f x‖ ≤ θ) : DeckPeriodicTubeSolutions.mixedIntegralJetNormSq K 8 f ≤ 19 * θ ^ 2 * volume.real K := by
  unfold DeckPeriodicTubeSolutions.mixedIntegralJetNormSq
  have h1 := integralJetNormSq_le_of_jetNormSq_le (f := potentialPart f) (k := 8) hK (C := (8 + 1) * θ ^ 2) fun x hx =>
    jetNormSq_le_of_norm_iteratedFDeriv_le fun j hj => (norm_iteratedFDeriv_potentialPart_le (hf x hx) j).trans (h x hx j (by omega))
  have h2 := integralJetNormSq_le_of_jetNormSq_le (f := spinorPart f) (k := 9) hK (C := (9 + 1) * θ ^ 2) fun x hx =>
    jetNormSq_le_of_norm_iteratedFDeriv_le fun j hj => (norm_iteratedFDeriv_spinorPart_le (hf x hx) j).trans (h x hx j hj)
  nlinarith [h1, h2]

theorem isCompact_box [Fact CoverCoordinateDeckProperties] (a r : ℝ) : IsCompact (box a r) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h12, -⟩ := (Fact.out : CoverCoordinateDeckProperties)
  exact (h12 a r).1

theorem isCompact_annularBox [Fact CoverCoordinateDeckProperties] (a r₁ r₂ : ℝ) : IsCompact (annularBox a r₁ r₂) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h13, -⟩ := (Fact.out : CoverCoordinateDeckProperties)
  exact (h13 a r₁ r₂).1

theorem exists_small_pos_sq_mul_le {ε V : ℝ} (hε : 0 < ε) (hV : 0 ≤ V) :
    ∃ θ, 0 < θ ∧ θ ≤ ε ∧ θ ≤ 1 ∧ 19 * θ ^ 2 * V ≤ ε := by
  refine ⟨min (min ε 1) (ε / (19 * (V + 1))), lt_min (lt_min hε one_pos) (by positivity),
    (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), ?_⟩
  set θ := min (min ε 1) (ε / (19 * (V + 1)))
  have h1 : θ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have h2 : θ ≤ ε / (19 * (V + 1)) := min_le_right _ _
  have h0 : 0 ≤ θ := le_min (le_min hε.le zero_le_one) (by positivity)
  have h3 : θ * (19 * (V + 1)) ≤ ε := by rwa [le_div_iff₀ (by positivity)] at h2
  nlinarith [mul_le_mul_of_nonneg_left h1 h0, mul_nonneg h0 hV]

end TubeModelComparison
end MonopoleEquations
