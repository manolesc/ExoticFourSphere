import MonopoleEquations.BundlePairOrientation.OrientationSign
open scoped Topology
noncomputable section
namespace MonopoleEquations
namespace ScaleCompletionExtension
open InnerProductScale

section
variable {S S' S'' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
  [AddCommGroup S''] [Module ℝ S'']

theorem denseRange_toCompletedLevel [h : Fact ContinuousExtensionProperties] (σ : InnerProductScale S) (k : ℕ) : DenseRange (σ.toCompletedLevel k) :=
  (h.out S σ S σ k k).2.2.1

theorem continuousLinearMap_ext_toCompletedLevel [Fact ContinuousExtensionProperties] {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (σ : InnerProductScale S) (k : ℕ) (f g : σ.CompletedLevel k →L[ℝ] Y) (h : ∀ u, f (σ.toCompletedLevel k u) = g (σ.toCompletedLevel k u)) : f = g := by
  have := (denseRange_toCompletedLevel σ k).equalizer f.continuous g.continuous (funext h)
  exact DFunLike.coe_injective this

theorem continuousExtension_toCompletedLevel [h : Fact ContinuousExtensionProperties] {σ : InnerProductScale S} {σ' : InnerProductScale S'} {j k : ℕ} {P : S →ₗ[ℝ] S'}
    (hb : σ.IsBoundedLinear σ' j k P) (u : S) : σ.continuousExtension σ' j k P (σ.toCompletedLevel j u) = σ'.toCompletedLevel k (P u) :=
  (h.out S σ S' σ' j k).2.2.2.2.2.2.2.1 P hb u

theorem continuousExtension_add_smul [h : Fact ContinuousExtensionProperties] {σ : InnerProductScale S} {σ' : InnerProductScale S'} {j k : ℕ} {P P' : S →ₗ[ℝ] S'}
    (hb : σ.IsBoundedLinear σ' j k P) (hb' : σ.IsBoundedLinear σ' j k P') (c : ℝ) :
    σ.IsBoundedLinear σ' j k (P + c • P') ∧ σ.continuousExtension σ' j k (P + c • P') = σ.continuousExtension σ' j k P + c • σ.continuousExtension σ' j k P' :=
  (h.out S σ S' σ' j k).2.2.2.2.2.2.2.2.2.2.1 P P' c hb hb'

theorem isBoundedLinear_comp [h : Fact ContinuousExtensionProperties] {σ : InnerProductScale S} {σ' : InnerProductScale S'} {σ'' : InnerProductScale S''} {j k l : ℕ}
    {P : S →ₗ[ℝ] S'} {R : S' →ₗ[ℝ] S''} (hP : σ.IsBoundedLinear σ' j k P) (hR : σ'.IsBoundedLinear σ'' k l R) :
    σ.IsBoundedLinear σ'' j l (R ∘ₗ P) :=
  (((h.out S σ S' σ' j k).2.2.2.2.2.2.2.2.2.2.2 S'' σ'' l).1 P R hP hR).1

theorem isBoundedLinear_zero (σ : InnerProductScale S) (σ' : InnerProductScale S') (j k : ℕ) : σ.IsBoundedLinear σ' j k 0 :=
  ⟨0, fun u => by simp [InnerProductScale.levelNorm]⟩

theorem isBoundedLinear_smul [Fact ContinuousExtensionProperties] {σ : InnerProductScale S} {σ' : InnerProductScale S'} {j k : ℕ} {M : S →ₗ[ℝ] S'}
    (c : ℝ) (hM : σ.IsBoundedLinear σ' j k M) : σ.IsBoundedLinear σ' j k (c • M) := by
  have := (continuousExtension_add_smul (isBoundedLinear_zero σ σ' j k) hM c).1
  rwa [zero_add] at this

theorem isBoundedLinear_of_le [h : Fact ContinuousExtensionProperties] {σ : InnerProductScale S} {σ' : InnerProductScale S'} {j k : ℕ} {K : S →ₗ[ℝ] S'}
    (hK : σ.IsBoundedLinear σ' k k K) (hkj : k ≤ j) : σ.IsBoundedLinear σ' j k K := by
  obtain ⟨C, hC⟩ := hK
  refine ⟨max C 0, fun u => ?_⟩
  have h1 : σ.levelNorm k u ≤ σ.levelNorm j u := (h.out S σ S' σ' j k).2.2.2.2.1 u hkj
  have h0 : 0 ≤ σ.levelNorm k u := Real.sqrt_nonneg _
  calc σ'.levelNorm k (K u) ≤ C * σ.levelNorm k u := hC u
    _ ≤ max C 0 * σ.levelNorm k u := mul_le_mul_of_nonneg_right (le_max_left _ _) h0
    _ ≤ max C 0 * σ.levelNorm j u := mul_le_mul_of_nonneg_left h1 (le_max_right _ _)

theorem equivExtension_toCompletedLevel [h : Fact OrientationSignExtension] {σ : InnerProductScale S} {a : S ≃ₗ[ℝ] S} (k : ℕ) (ha : σ.IsOrderZeroEquiv σ a)
    (u : S) : σ.equivExtension k a (σ.toCompletedLevel k u) = σ.toCompletedLevel k (a u) :=
  ((h.out S σ S σ).1 a k ha).1 u
end

section
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

theorem isFiniteRankLimit_add [h : Fact ApproximableIsClosedIdeal] {K K' : E →L[ℝ] F} (hK : IsFiniteRankLimit K) (hK' : IsFiniteRankLimit K') : IsFiniteRankLimit (K + K') :=
  (h.out E F F).2.1 K K' hK hK'

theorem isFiniteRankLimit_sub [h : Fact ApproximableIsClosedIdeal] {K K' : E →L[ℝ] F} (hK : IsFiniteRankLimit K) (hK' : IsFiniteRankLimit K') : IsFiniteRankLimit (K - K') := by
  have h2 : IsFiniteRankLimit ((-1 : ℝ) • K') := (h.out E F F).2.2.1 (-1) K' hK'
  have := isFiniteRankLimit_add hK h2
  rwa [neg_one_smul, ← sub_eq_add_neg] at this

theorem isFiniteRankLimit_conjugate [h : Fact ApproximableIsClosedIdeal] (a : E ≃L[ℝ] E) (b : F ≃L[ℝ] F) {K : E →L[ℝ] F} (hK : IsFiniteRankLimit K) :
    IsFiniteRankLimit (conjugate a b K) := by
  have h1 : IsFiniteRankLimit (K ∘L (a.symm : E →L[ℝ] E)) := (h.out E E F).2.2.2.2.2.1 K _ hK
  exact (h.out E F F).2.2.2.2.1 _ (b : F →L[ℝ] F) h1

theorem conjugate_add (a : E ≃L[ℝ] E) (b : F ≃L[ℝ] F) (X Y : E →L[ℝ] F) :
    conjugate a b (X + Y) = conjugate a b X + conjugate a b Y := by
  simp only [conjugate, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]

theorem isFiniteRankLimit_conjugate_sub_self_of_sub [Fact ApproximableIsClosedIdeal] (a : E ≃L[ℝ] E) (b : F ≃L[ℝ] F) {B B' : E →L[ℝ] F}
    (hB : IsFiniteRankLimit (conjugate a b B - B)) (hD : IsFiniteRankLimit (B' - B)) : IsFiniteRankLimit (conjugate a b B' - B') := by
  have e : conjugate a b B' = conjugate a b B + conjugate a b (B' - B) := by
    rw [← conjugate_add]; congr 1; abel
  have e2 : conjugate a b B' - B' = (conjugate a b B - B) + (conjugate a b (B' - B) - (B' - B)) := by
    rw [e]; abel
  rw [e2]
  exact isFiniteRankLimit_add hB (isFiniteRankLimit_sub (isFiniteRankLimit_conjugate a b hD) hD)
end
end ScaleCompletionExtension
end MonopoleEquations
