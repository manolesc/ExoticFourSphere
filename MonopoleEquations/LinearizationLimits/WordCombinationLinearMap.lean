import MonopoleEquations.LinearizationLimits.WordSpanProjectorThickening
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace WordCombinationLinearity

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W']

theorem fst_finset_sum {ι : Type} (S : Finset ι) (f : ι → OrthogonalSum W W') :
    (∑ i ∈ S, f i).fst = ∑ i ∈ S, (f i).fst := map_sum (WithLp.fstₗ 2 ℝ W W') f S
theorem snd_finset_sum {ι : Type} (S : Finset ι) (f : ι → OrthogonalSum W W') :
    (∑ i ∈ S, f i).snd = ∑ i ∈ S, (f i).snd := map_sum (WithLp.sndₗ 2 ℝ W W') f S

theorem orthogonalSumMk_add_smul (a a' : W) (b b' : W') (k : ℝ) :
    orthogonalSumMk a b + k • orthogonalSumMk a' b' = orthogonalSumMk (a + k • a') (b + k • b') := rfl

theorem differentiableAt_of_contDiffOn_isOpen {f : RealFourSpace → W} {U : Set RealFourSpace} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) {x : RealFourSpace} (hx : x ∈ U) :
    DifferentiableAt ℝ f x :=
  (hf.differentiableOn (by simp) x hx).differentiableAt (hU.mem_nhds hx)

theorem firstOrderOperator_add_smul (e : Frame) (Γ : Connection W) (γ : Fin 4 → (W →L[ℝ] W')) {u v : RealFourSpace → W} (k : ℝ) {x : RealFourSpace}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    covariantFirstOrderOperator e Γ γ (fun y => u y + k • v y) x = covariantFirstOrderOperator e Γ γ u x + k • covariantFirstOrderOperator e Γ γ v x := by
  have h1 : fderiv ℝ (fun y => u y + k • v y) x = fderiv ℝ u x + k • fderiv ℝ v x := by
    exact (hu.hasFDerivAt.add (hv.hasFDerivAt.const_smul k)).fderiv
  simp only [covariantFirstOrderOperator, covariantDerivAlong, Frame.directionalDeriv, h1, add_apply, smul_apply]
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_add, map_smul]
  module
end

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (P : QuaternionicRepresentation r s V)

theorem scaledMomentMap_add_smul_left (t : GaugeFactor r s → ℝ) (v v' w : V) (k : ℝ) :
    P.scaledMomentMap t (v + k • v') w = P.scaledMomentMap t v w + k • P.scaledMomentMap t v' w := by
  ext a; simp [QuaternionicRepresentation.scaledMomentMap]

theorem scaledMomentMap_add_smul_right (t : GaugeFactor r s → ℝ) (v w w' : V) (k : ℝ) :
    P.scaledMomentMap t v (w + k • w') = P.scaledMomentMap t v w + k • P.scaledMomentMap t v w' := by
  ext a; simp [QuaternionicRepresentation.scaledMomentMap]

theorem adjointOperatorPerturbation_orthogonalSumMk_zero_fst (α : CotangentTensor (InfinitesimalGaugeAlgebra r s)) (v : V) :
    (P.adjointOperatorPerturbation α (orthogonalSumMk v 0)).fst = -∑ i, P.adjointSymbol i (P.infinitesimalAction (α i) v) := by
  simp [QuaternionicRepresentation.adjointOperatorPerturbation, QuaternionicRepresentation.adjointDeformationSymbol, QuaternionicRepresentation.infinitesimalActionTarget, orthogonalSumProd, orthogonalSumFst, orthogonalSumSnd, orthogonalSumMk, fst_finset_sum]

theorem sum_smul_mul_comm_of_mul_comm {n : ℕ} (c : Fin n → ℝ) (π : Fin n → V →L[ℝ] V) (T : V →L[ℝ] V)
    (h : ∀ β, π β * T = T * π β) : (∑ β, c β • π β) * T = T * ∑ β, c β • π β := by
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [smul_mul_assoc, h, mul_smul_comm]
end

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}

def wordCombinationLinearMap (p : ThickeningChoice 𝒜 r s V) (M : CompatibleMetric B) (c : Configuration 𝒜 r s V) : StandardInnerSpace p.numWords →ₗ[ℝ] 𝒜.LocalFamily (DeformationDomainFiber r s V) where
  toFun γ := p.wordCombination M c γ
  map_add' γ γ' := by funext a x; simp [ThickeningChoice.wordCombination, add_smul, Finset.sum_add_distrib]
  map_smul' k γ := by funext a x; simp [ThickeningChoice.wordCombination, smul_smul, Finset.smul_sum]

theorem wordCombination_single (p : ThickeningChoice 𝒜 r s V) (M : CompatibleMetric B) (c : Configuration 𝒜 r s V) (j : Fin p.numWords) :
    p.wordCombination M c (EuclideanSpace.single j 1) = M.wordValue p.shift c (p.word j) := by
  funext a x; simp [ThickeningChoice.wordCombination]

theorem wordCombinationDeriv_zero (p : ThickeningChoice 𝒜 r s V) (M : CompatibleMetric B) (c : Configuration 𝒜 r s V) (u : 𝒜.LocalFamily (ConfigurationFibre r s V)) :
    p.wordCombinationDeriv M c 0 u = 0 := by
  funext a x; simp [ThickeningChoice.wordCombinationDeriv]

theorem wordCombination_snd_congr_of_phi (p : ThickeningChoice 𝒜 r s V) (M : CompatibleMetric B) (c : Configuration 𝒜 r s V) (γ γ' : StandardInnerSpace p.numWords)
    (h : ∀ i, γ i ≠ γ' i → p.word i = .field) (a : Fin 𝒜.numCharts) (x : RealFourSpace) :
    (p.wordCombination M c γ a x).snd = (p.wordCombination M c γ' a x).snd := by
  simp only [ThickeningChoice.wordCombination, snd_finset_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : γ i = γ' i
  · rw [hi]
  · rw [h i hi]
    simp [CompatibleMetric.wordValue, orthogonalSumMk]

theorem wordCombination_sum_smul_single_comp (p p' : ThickeningChoice 𝒜 r s V) (M : CompatibleMetric B) (c : Configuration 𝒜 r s V) (hm : p'.shift = p.shift)
    (φ : Fin p.numWords → Fin p'.numWords) (hφ : ∀ i, p'.word (φ i) = p.word i) (γ : StandardInnerSpace p.numWords) :
    p'.wordCombination M c (∑ i, γ i • EuclideanSpace.single (φ i) (1 : ℝ)) = p.wordCombination M c γ := by
  have e := map_sum (wordCombinationLinearMap p' M c) (fun i => γ i • EuclideanSpace.single (φ i) (1 : ℝ)) Finset.univ
  simp only [map_smul] at e
  change wordCombinationLinearMap p' M c _ = _
  rw [e]
  funext a x
  simp only [wordCombinationLinearMap, LinearMap.coe_mk, AddHom.coe_mk, wordCombination_single, hφ, hm, Finset.sum_apply, Pi.smul_apply, ThickeningChoice.wordCombination]
end

end WordCombinationLinearity
end MonopoleEquations
