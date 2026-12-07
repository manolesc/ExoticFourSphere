import MonopoleEquations.BubbleTreeModels.TreeFrameOrthonormality
import MonopoleEquations.BubbleTreeModels.SpinorParameterInner
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion NNReal
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BubbleTreeCover
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}

theorem card_eq_of_orthonormal_of_mutual_span {W : Type} [AddCommGroup W] [Module ℝ W] (ip : W → W → ℝ) {k1 k2 : ℕ}
    (F : Fin k1 → W) (G : Fin k2 → W)
    (hF : ∀ i i', ip (F i) (F i') = if i = i' then 1 else 0)
    (hG : ∀ j j', ip (G j) (G j') = if j = j' then 1 else 0)
    (hFG : ∀ i, ∃ a : Fin k2 → ℝ, F i = ∑ j, a j • G j) (hGF : ∀ j, ∃ b : Fin k1 → ℝ, G j = ∑ i, b i • F i)
    (hlF : ∀ w, (w ∈ range F ∨ w ∈ range G) → ∀ c : Fin k1 → ℝ, ip w (∑ i, c i • F i) = ∑ i, c i * ip w (F i))
    (hlG : ∀ w, (w ∈ range F ∨ w ∈ range G) → ∀ c : Fin k2 → ℝ, ip w (∑ j, c j • G j) = ∑ j, c j * ip w (G j)) :
    k1 = k2 := by
  choose a ha using hFG
  choose b hb using hGF
  have c1 : ∀ i j, ip (G j) (F i) = a i j := by
    intro i j
    rw [ha i, hlG _ (Or.inr ⟨j, rfl⟩)]
    simp [hG]
  have c2 : ∀ j i', ip (F i') (G j) = b j i' := by
    intro j i'
    rw [hb j, hlF _ (Or.inl ⟨i', rfl⟩)]
    simp [hF]
  let Am : Matrix (Fin k1) (Fin k2) ℝ := fun i j => a i j
  let Bm : Matrix (Fin k2) (Fin k1) ℝ := fun j i => b j i
  have hAB : Am * Bm = 1 := by
    ext i i'
    have h := hF i' i
    rw [ha i, hlG _ (Or.inl ⟨i', rfl⟩)] at h
    simp only [c2] at h
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Am, Bm]
    rw [show (∑ j, a i j * b j i') = ∑ j, a i j * b j i' from rfl, h]
    by_cases hii : i = i' <;> simp [hii, eq_comm]
  have hBA : Bm * Am = 1 := by
    ext j j'
    have h := hG j' j
    rw [hb j, hlF _ (Or.inr ⟨j', rfl⟩)] at h
    simp only [c1] at h
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Am, Bm]
    rw [h]
    by_cases hjj : j = j' <;> simp [hjj, eq_comm]
  have e : (Fin k1 → ℝ) ≃ₗ[ℝ] (Fin k2 → ℝ) :=
    LinearEquiv.ofLinear Bm.mulVecLin Am.mulVecLin
      (by rw [← Matrix.mulVecLin_mul, hBA, Matrix.mulVecLin_one])
      (by rw [← Matrix.mulVecLin_mul, hAB, Matrix.mulVecLin_one])
  have := e.finrank_eq
  simpa using this

theorem integrable_inner_of_mem_chiralAdjointL2Kernel (v : TwoChartConnection r s) {ψ φ : RealFourSpace → V} (hψ : ψ ∈ v.chiralAdjointL2Kernel P) (hφ : φ ∈ v.chiralAdjointL2Kernel P) :
    Integrable (fun y => ⟪ψ y, φ y⟫) := by
  refine Integrable.mono' (hψ.2.2.add hφ.2.2)
    ((hψ.1.continuous.inner hφ.1.continuous).aestronglyMeasurable) (ae_of_all _ fun y => ?_)
  have h1 := abs_real_inner_le_norm (ψ y) (φ y)
  rw [Real.norm_eq_abs]
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (‖ψ y‖ - ‖φ y‖), norm_nonneg (ψ y), norm_nonneg (φ y)]

def IsOrthonormalFrameOfSum [MeasurableSpace X] (p : ThickeningChoice 𝒜 r s V) (M : CompatibleMetric B) (c0 : Configuration 𝒜 r s V) {n k : ℕ} (vx : Fin n → TwoChartConnection r s)
    (χ0 : Fin k → ThickenedTargetSpace 𝒜 V p.numWords) (χv : Fin k → Fin n → RealFourSpace → V) : Prop :=
  (∀ i, χ0 i ∈ p.chiralAdjointSolutionSet M c0 ∧ ∀ v, χv i v ∈ (vx v).chiralAdjointL2Kernel P) ∧
  (∀ i j, ThickeningChoice.spinorParameterInner M (χ0 i) (χ0 j) + ∑ v, ∫ y, ⟪χv i v y, χv j v y⟫ = if i = j then 1 else 0) ∧
  ∀ ξ ∈ p.chiralAdjointSolutionSet M c0, ∀ ψ : Fin n → RealFourSpace → V, (∀ v, ψ v ∈ (vx v).chiralAdjointL2Kernel P) →
    ∃ c : Fin k → ℝ, ξ = ∑ i, c i • χ0 i ∧ ∀ v, ψ v = ∑ i, c i • χv i v

section
variable [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X]
  [FiniteDimensional ℝ V] [Fact IntegralOfCompatibleFamily] [Fact HasSmoothSectionCalculus] [Fact HasAssociatedBundleCocycles]

theorem inner_sum_smul_eq_sum_mul_inner (hP : P.IsQuaternionicUnitary) (p : ThickeningChoice 𝒜 r s V) (M : CompatibleMetric B) (c0 : Configuration 𝒜 r s V) {n k : ℕ}
    (vx : Fin n → TwoChartConnection r s) (w : ThickenedTargetSpace 𝒜 V p.numWords × (Fin n → RealFourSpace → V)) (hw1 : w.1 ∈ p.chiralAdjointSolutionSet M c0)
    (hw2 : ∀ v, w.2 v ∈ (vx v).chiralAdjointL2Kernel P) (η0 : Fin k → ThickenedTargetSpace 𝒜 V p.numWords) (ηv : Fin k → Fin n → RealFourSpace → V)
    (h0 : ∀ i, η0 i ∈ p.chiralAdjointSolutionSet M c0) (hv : ∀ i v, ηv i v ∈ (vx v).chiralAdjointL2Kernel P) (c : Fin k → ℝ) :
    ThickeningChoice.spinorParameterInner M w.1 (∑ i, c i • (η0 i, ηv i)).1 + ∑ v, ∫ y, ⟪w.2 v y, (∑ i, c i • (η0 i, ηv i)).2 v y⟫ =
      ∑ i, c i * (ThickeningChoice.spinorParameterInner M w.1 (η0 i, ηv i).1 + ∑ v, ∫ y, ⟪w.2 v y, (η0 i, ηv i).2 v y⟫) := by
  have e1 : (∑ i, c i • (η0 i, ηv i)).1 = ∑ i, c i • η0 i := by simp [Prod.fst_sum]
  have e2 : ∀ v y, (∑ i, c i • (η0 i, ηv i)).2 v y = ∑ i, c i • ηv i v y := by
    intro v y; simp [Prod.snd_sum, Finset.sum_apply]
  rw [e1, ModuliLimitConvergence.spinorParameterInner_sum_smul_right hP M w.1 η0 c hw1.1 (fun i => (h0 i).1)]
  simp only [e2, inner_sum, inner_smul_right]
  have e3 : ∀ v, ∫ y, ∑ i, c i * ⟪w.2 v y, ηv i v y⟫ = ∑ i, c i * ∫ y, ⟪w.2 v y, ηv i v y⟫ := by
    intro v
    rw [integral_finset_sum _ (fun i _ => (integrable_inner_of_mem_chiralAdjointL2Kernel (vx v) (hw2 v) (hv i v)).const_mul (c i))]
    simp only [integral_const_mul]
  simp only [e3]
  rw [Finset.sum_comm (f := fun v i => c i * ∫ y, ⟪w.2 v y, ηv i v y⟫), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_add, Finset.mul_sum]

theorem card_eq_of_isOrthonormalFrameOfSum (hP : P.IsQuaternionicUnitary) (p : ThickeningChoice 𝒜 r s V) (M : CompatibleMetric B) (c0 : Configuration 𝒜 r s V) {n k1 k2 : ℕ}
    (vx : Fin n → TwoChartConnection r s) (χ0 : Fin k1 → ThickenedTargetSpace 𝒜 V p.numWords) (χv : Fin k1 → Fin n → RealFourSpace → V)
    (χ0' : Fin k2 → ThickenedTargetSpace 𝒜 V p.numWords) (χv' : Fin k2 → Fin n → RealFourSpace → V)
    (h1 : IsOrthonormalFrameOfSum p M c0 vx χ0 χv) (h2 : IsOrthonormalFrameOfSum p M c0 vx χ0' χv') : k1 = k2 := by
  have mem : ∀ w : ThickenedTargetSpace 𝒜 V p.numWords × (Fin n → RealFourSpace → V),
      (w ∈ range (fun i => (χ0 i, χv i)) ∨ w ∈ range (fun j => (χ0' j, χv' j))) →
      w.1 ∈ p.chiralAdjointSolutionSet M c0 ∧ ∀ v, w.2 v ∈ (vx v).chiralAdjointL2Kernel P := by
    rintro w (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact h1.1 i
    · exact h2.1 j
  refine card_eq_of_orthonormal_of_mutual_span (fun w w' => ThickeningChoice.spinorParameterInner M w.1 w'.1 + ∑ v, ∫ y, ⟪w.2 v y, w'.2 v y⟫)
    (fun i => (χ0 i, χv i)) (fun j => (χ0' j, χv' j)) h1.2.1 h2.2.1 (fun i => ?_) (fun j => ?_)
    (fun w hw c => inner_sum_smul_eq_sum_mul_inner hP p M c0 vx w (mem w hw).1 (mem w hw).2 χ0 χv (fun i => (h1.1 i).1)
      (fun i v => (h1.1 i).2 v) c)
    (fun w hw c => inner_sum_smul_eq_sum_mul_inner hP p M c0 vx w (mem w hw).1 (mem w hw).2 χ0' χv' (fun i => (h2.1 i).1)
      (fun i v => (h2.1 i).2 v) c)
  · obtain ⟨a, ha1, ha2⟩ := h2.2.2 (χ0 i) (h1.1 i).1 (χv i) (h1.1 i).2
    refine ⟨a, Prod.ext ?_ (funext fun v => ?_)⟩
    · simpa [Prod.fst_sum] using ha1
    · simpa [Prod.snd_sum, Finset.sum_apply] using ha2 v
  · obtain ⟨a, ha1, ha2⟩ := h1.2.2 (χ0' j) (h2.1 j).1 (χv' j) (h2.1 j).2
    refine ⟨a, Prod.ext ?_ (funext fun v => ?_)⟩
    · simpa [Prod.fst_sum] using ha1
    · simpa [Prod.snd_sum, Finset.sum_apply] using ha2 v
end

end BubbleTreeCover
end MonopoleEquations
