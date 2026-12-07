import MonopoleEquations.SectionSpacesAndFibreAlgebras.CoordinateBasisJetNorms
open scoped Topology ContDiff RealInnerProductSpace Manifold
open MeasureTheory Set Filter
noncomputable section
namespace MonopoleEquations
namespace CoordinateScaleExistence

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem natCast_le_top (j : ℕ) : ((j : ℕ∞) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top

theorem jetInner_add_left {k : ℕ} {f f' g : RealFourSpace → W} {x : RealFourSpace} (hf : ContDiffAt ℝ ∞ f x)
    (hf' : ContDiffAt ℝ ∞ f' x) : jetInner k (f + f') g x = jetInner k f g x + jetInner k f' g x := by
  simp only [jetInner, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun I _ => ?_
  rw [iteratedFDeriv_add_apply (hf.of_le (natCast_le_top j)) (hf'.of_le (natCast_le_top j))]
  simp [inner_add_left]

theorem jetInner_smul_left {k : ℕ} (c : ℝ) {f g : RealFourSpace → W} {x : RealFourSpace} (hf : ContDiffAt ℝ ∞ f x) :
    jetInner k (c • f) g x = c * jetInner k f g x := by
  simp only [jetInner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun I _ => ?_
  rw [iteratedFDeriv_const_smul_apply (hf.of_le (natCast_le_top j))]
  simp [inner_smul_left]

theorem continuousOn_iteratedFDeriv_of_contDiffOn {U : Set RealFourSpace} (hU : IsOpen U) {f : RealFourSpace → W} (hf : ContDiffOn ℝ ∞ f U) (j : ℕ) :
    ContinuousOn (iteratedFDeriv ℝ j f) U :=
  (hf.continuousOn_iteratedFDerivWithin (natCast_le_top j) hU.uniqueDiffOn).congr
    fun x hx => (iteratedFDerivWithin_of_isOpen j hU hx).symm

theorem continuousOn_jetInner {U : Set RealFourSpace} (hU : IsOpen U) {f g : RealFourSpace → W} (hf : ContDiffOn ℝ ∞ f U)
    (hg : ContDiffOn ℝ ∞ g U) (k : ℕ) : ContinuousOn (jetInner k f g) U := by
  unfold jetInner
  refine continuousOn_finsetSum _ fun j _ => continuousOn_finsetSum _ fun I _ => ?_
  exact ((continuous_eval_const (basisTuple I)).comp_continuousOn (continuousOn_iteratedFDeriv_of_contDiffOn hU hf j)).inner
    ((continuous_eval_const (basisTuple I)).comp_continuousOn (continuousOn_iteratedFDeriv_of_contDiffOn hU hg j))

theorem continuousOn_jetSqNormSum {U : Set RealFourSpace} (hU : IsOpen U) {f : RealFourSpace → W} (hf : ContDiffOn ℝ ∞ f U) (k : ℕ) :
    ContinuousOn (jetSqNormSum k f) U :=
  (continuousOn_jetInner hU hf hf k).congr fun x _ => (jetInner_self k f x).symm

theorem continuousOn_jetNormSq {U : Set RealFourSpace} (hU : IsOpen U) {f : RealFourSpace → W} (hf : ContDiffOn ℝ ∞ f U) (k : ℕ) :
    ContinuousOn (jetNormSq k f) U := by
  unfold jetNormSq
  exact continuousOn_finsetSum _ fun j _ => ((continuousOn_iteratedFDeriv_of_contDiffOn hU hf j).norm).pow 2

theorem exists_symm_bilinear_eq_integral {S : Type} [AddCommGroup S] [Module ℝ S] {α : Type} [MeasurableSpace α]
    (μ : Measure α) (Φ : S → S → α → ℝ) (hi : ∀ u v, Integrable (Φ u v) μ)
    (hs : ∀ u v, Φ u v = Φ v u) (hadd : ∀ u u' v, Φ (u + u') v =ᵐ[μ] Φ u v + Φ u' v)
    (hsmul : ∀ (c : ℝ) u v, Φ (c • u) v =ᵐ[μ] c • Φ u v) :
    ∃ B : S →ₗ[ℝ] S →ₗ[ℝ] ℝ, (∀ u v, B u v = ∫ x, Φ u v x ∂μ) ∧ ∀ u v, B u v = B v u := by
  refine ⟨LinearMap.mk₂ ℝ (fun u v => ∫ x, Φ u v x ∂μ) ?_ ?_ ?_ ?_, fun u v => rfl, ?_⟩
  · intro u u' v
    rw [integral_congr_ae (hadd u u' v)]
    exact integral_add (hi u v) (hi u' v)
  · intro c u v
    rw [integral_congr_ae (hsmul c u v)]
    exact integral_smul c (Φ u v)
  · intro u v v'
    simp only [hs u]
    rw [integral_congr_ae (hadd v v' u)]
    exact integral_add (hi v u) (hi v' u)
  · intro c u v
    simp only [hs u]
    rw [integral_congr_ae (hsmul c v u)]
    exact integral_smul c (Φ v u)
  · intro u v
    simp only [LinearMap.mk₂_apply, hs u v]

end CoordinateScaleExistence
end MonopoleEquations
