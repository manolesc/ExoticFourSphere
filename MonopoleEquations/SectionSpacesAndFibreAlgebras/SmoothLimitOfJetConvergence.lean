import MonopoleEquations.SectionSpacesAndFibreAlgebras.FlatJetNormEstimates
open scoped Topology ContDiff
open Filter
noncomputable section
namespace MonopoleEquations
namespace SmoothLimitOfJetConvergence

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

lemma contDiffAt_nat_of_contDiffOn {U : Set RealFourSpace} (hU : IsOpen U) {f : RealFourSpace → W} (hf : ContDiffOn ℝ ∞ f U) {x : RealFourSpace}
    (hx : x ∈ U) (j : ℕ) : ContDiffAt ℝ j f x :=
  (hf.contDiffAt (hU.mem_nhds hx)).of_le (by exact_mod_cast le_top)

lemma iteratedFDeriv_sub_of_contDiffOn {U : Set RealFourSpace} (hU : IsOpen U) {f g : RealFourSpace → W} (hf : ContDiffOn ℝ ∞ f U)
    (hg : ContDiffOn ℝ ∞ g U) {x : RealFourSpace} (hx : x ∈ U) (j : ℕ) :
    iteratedFDeriv ℝ j (f - g) x = iteratedFDeriv ℝ j f x - iteratedFDeriv ℝ j g x :=
  iteratedFDeriv_sub_apply (contDiffAt_nat_of_contDiffOn hU hf hx j) (contDiffAt_nat_of_contDiffOn hU hg hx j)

lemma sq_norm_iteratedFDeriv_le_jetNormSq_of_le {h : RealFourSpace → W} {x : RealFourSpace} {j k : ℕ} (hjk : j ≤ k) :
    ‖iteratedFDeriv ℝ j h x‖ ^ 2 ≤ jetNormSq k h x :=
  Finset.single_le_sum (f := fun i => ‖iteratedFDeriv ℝ i h x‖ ^ 2) (fun i _ => sq_nonneg _)
    (Finset.mem_range.2 (by omega))

lemma iteratedFDeriv_sub_tendsto_zero_uniformlyOn {U : Set RealFourSpace} (hU : IsOpen U) {f : ℕ → RealFourSpace → W} (hf : ∀ n, ContDiffOn ℝ ∞ (f n) U)
    (h : ∀ K k, IsCompact K → K ⊆ U → ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∀ x ∈ K,
      jetNormSq k (f m - f n) x < ε)
    (j : ℕ) {K : Set RealFourSpace} (hK : IsCompact K) (hKU : K ⊆ U) :
    UniformCauchySeqOn (fun n => iteratedFDeriv ℝ j (f n)) atTop K := by
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := h K j hK hKU (ε ^ 2) (by positivity)
  refine ⟨N, fun m hm n hn x hx => ?_⟩
  have h1 := hN m hm n hn x hx
  have h2 : ‖iteratedFDeriv ℝ j (f m - f n) x‖ ^ 2 ≤ jetNormSq j (f m - f n) x := sq_norm_iteratedFDeriv_le_jetNormSq_of_le le_rfl
  rw [iteratedFDeriv_sub_of_contDiffOn hU (hf m) (hf n) (hKU hx)] at h2
  rw [dist_eq_norm]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le (h2.trans_lt h1)

def limIteratedFDeriv (f : ℕ → RealFourSpace → W) (j : ℕ) (x : RealFourSpace) : ContinuousMultilinearMap ℝ (fun _ : Fin j => RealFourSpace) W :=
  limUnder atTop (fun n => iteratedFDeriv ℝ j (f n) x)

section
variable {U : Set RealFourSpace} (hU : IsOpen U) {f : ℕ → RealFourSpace → W} (hf : ∀ n, ContDiffOn ℝ ∞ (f n) U)
    (h : ∀ K k, IsCompact K → K ⊆ U → ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∀ x ∈ K,
      jetNormSq k (f m - f n) x < ε)
include hU hf h

lemma tendsto_iteratedFDeriv_limIteratedFDeriv (j : ℕ) {x : RealFourSpace} (hx : x ∈ U) :
    Tendsto (fun n => iteratedFDeriv ℝ j (f n) x) atTop (𝓝 (limIteratedFDeriv f j x)) := by
  have := FiniteDimensional.complete ℝ W
  have hc := (iteratedFDeriv_sub_tendsto_zero_uniformlyOn hU hf h j isCompact_singleton (Set.singleton_subset_iff.2 hx)).cauchySeq
    (Set.mem_singleton x)
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hc
  exact tendsto_nhds_limUnder ⟨a, ha⟩

lemma tendstoLocallyUniformlyOn_iteratedFDeriv (j : ℕ) :
    TendstoLocallyUniformlyOn (fun n => iteratedFDeriv ℝ j (f n)) (limIteratedFDeriv f j) atTop U :=
  (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).2 fun _K hKU hK =>
    (iteratedFDeriv_sub_tendsto_zero_uniformlyOn hU hf h j hK hKU).tendstoUniformlyOn_of_tendsto fun _x hx => tendsto_iteratedFDeriv_limIteratedFDeriv hU hf h j (hKU hx)

lemma hasFDerivAt_limIteratedFDeriv (m : ℕ) {x : RealFourSpace} (hx : x ∈ U) :
    HasFDerivAt (limIteratedFDeriv f m) ((limIteratedFDeriv f (m + 1) x).curryLeft) x := by
  set e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => RealFourSpace) W
  have h1 : TendstoLocallyUniformlyOn (fun n => e ∘ iteratedFDeriv ℝ (m + 1) (f n))
      (e ∘ limIteratedFDeriv f (m + 1)) atTop U :=
    e.isometry.uniformContinuous.comp_tendstoLocallyUniformlyOn (tendstoLocallyUniformlyOn_iteratedFDeriv hU hf h (m + 1))
  have h2 : ∀ n, ∀ y ∈ U, HasFDerivAt (iteratedFDeriv ℝ m (f n))
      ((e ∘ iteratedFDeriv ℝ (m + 1) (f n)) y) y := by
    intro n y hy
    have hd := ((hf n).contDiffAt (hU.mem_nhds hy)).differentiableAt_iteratedFDeriv
      (m := m) (by exact_mod_cast ENat.natCast_lt_top m)
    have := hd.hasFDerivAt
    rwa [fderiv_iteratedFDeriv] at this
  exact hasFDerivAt_of_tendstoLocallyUniformlyOn hU h1 h2 (fun y hy => tendsto_iteratedFDeriv_limIteratedFDeriv hU hf h m hy) hx

def limitFunction (f : ℕ → RealFourSpace → W) (x : RealFourSpace) : W := (limIteratedFDeriv f 0 x).curry0

lemma hasIteratedDerivativesOn_lim_jetLimits : HasFTaylorSeriesUpToOn (⊤ : ℕ∞) (limitFunction f) (fun x m => limIteratedFDeriv f m x) U where
  zero_eq _ _ := rfl
  fderivWithin m _ _x hx := (hasFDerivAt_limIteratedFDeriv hU hf h m hx).hasFDerivWithinAt
  cont m _ := fun _x hx => (hasFDerivAt_limIteratedFDeriv hU hf h m hx).continuousAt.continuousWithinAt

lemma contDiffOn_limitFunction : ContDiffOn ℝ ∞ (limitFunction f) U := (hasIteratedDerivativesOn_lim_jetLimits hU hf h).contDiffOn

lemma iteratedFDeriv_limitFunction (j : ℕ) {x : RealFourSpace} (hx : x ∈ U) : iteratedFDeriv ℝ j (limitFunction f) x = limIteratedFDeriv f j x := by
  rw [← iteratedFDerivWithin_of_isOpen j hU hx]
  exact ((hasIteratedDerivativesOn_lim_jetLimits hU hf h).eq_iteratedFDerivWithin_of_uniqueDiffOn
    (by exact_mod_cast le_top) hU.uniqueDiffOn hx).symm

end
end SmoothLimitOfJetConvergence
end MonopoleEquations
