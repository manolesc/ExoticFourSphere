import MonopoleEquations.WeightedAnalysis.WeightedScaleEstimates
import MonopoleEquations.WeightedAnalysis.MollifiersAndCoercivity
import MonopoleEquations.ThickenedFiniteIndexSystems.EllipticRegularity
import MonopoleEquations.SectionSpacesAndFibreAlgebras.PointEvaluationAndGeometricSystem
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
open WeightedPuncturedPlane

namespace WeightedJetNormEstimates

theorem scaledJetNormSq_nonneg {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (k : ℕ) (f : ℂ → A) (z : ℂ) :
    0 ≤ scaledJetNormSq k f z := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem scaledJetNormSq_zero_le {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (k : ℕ) (f : ℂ → A) (z : ℂ) :
    scaledJetNormSq 0 f z ≤ scaledJetNormSq k f z := by
  unfold scaledJetNormSq
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
    (fun _ _ _ => sq_nonneg _)

theorem one_le_slowWeight [Fact ScaleFunctionsProperties] (z : ℂ) : 1 ≤ slowWeight z := ((Fact.out : ScaleFunctionsProperties).2.2.1 z).2.2.1

theorem weightedNormIntegrand_nonneg [Fact ScaleFunctionsProperties] {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (p : ℝ) (k : ℕ)
    (f : ℂ → A) (z : ℂ) : 0 ≤ weightedNormIntegrand p k f z := by
  unfold weightedNormIntegrand
  have h1 := one_le_slowWeight z
  exact div_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _) (scaledJetNormSq_nonneg k f z)) (sq_nonneg _)

theorem weightedNormSq_nonneg [Fact ScaleFunctionsProperties] {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (p : ℝ) (k : ℕ)
    (f : ℂ → A) : 0 ≤ weightedNormSq p k f := integral_nonneg fun z => weightedNormIntegrand_nonneg p k f z

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {W' : Type} [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']

theorem integrable_weightedNormIntegrand [Fact ScaledDerivBoundedCalculus] {σ : W →L[ℝ] W} (u : rapidEquivariantSubmodule σ) (q : ℝ) (k : ℕ) :
    Integrable (weightedNormIntegrand q k u.1) :=
  (((Fact.out : ScaledDerivBoundedCalculus) W W W).2.2.2.1 (-2 - q) u.1 (u.2.1 (-2 - q))).2.2.2.2 q k (by linarith)

theorem weightedNormSq_zero_le [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] {σ : W →L[ℝ] W} (u : rapidEquivariantSubmodule σ) (q : ℝ) (k : ℕ) :
    weightedNormSq q 0 u.1 ≤ weightedNormSq q k u.1 := by
  refine integral_mono_of_nonneg (Eventually.of_forall fun z => weightedNormIntegrand_nonneg q 0 u.1 z)
    (integrable_weightedNormIntegrand u q k) (Eventually.of_forall fun z => ?_)
  unfold weightedNormIntegrand
  have h1 := one_le_slowWeight z
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (scaledJetNormSq_zero_le k u.1 z)
    (Real.rpow_nonneg (by linarith) _)) (sq_nonneg _)

theorem ae_mem_puncturedPlane : ∀ᵐ z : ℂ, z ∈ originComplement := compl_mem_ae_iff.2 (measure_singleton 0)

theorem exists_weightedNormSq_firstOrderOperator_le [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] [Fact WeightClassProperties] [Fact ScaledDerivBoundedCalculus] {σ : W →L[ℝ] W} {σ' : W' →L[ℝ] W'}
    (P : rapidEquivariantSubmodule σ →ₗ[ℝ] rapidEquivariantSubmodule σ') (γ : Fin 2 → W →L[ℝ] W') (B : ℂ → W →L[ℝ] W') (hP : WeightedPuncturedPlane.RepresentsFirstOrderOperator P γ B) (k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ u : rapidEquivariantSubmodule σ, weightedNormSq ((k + 1 : ℕ) : ℝ) k (firstOrderOperator γ B u.1) ≤ C * weightedNormSq (k : ℝ) k (P u).1 := by
  have hrho : IsWeight slowWeight := (Fact.out : ScaleFunctionsProperties).2.2.2.2.2.2.1
  have hinv : IsWeight (fun z => (slowWeight z)⁻¹) := (Fact.out : WeightClassProperties).2.2.2.1 slowWeight hrho
  obtain ⟨_, hev, _, _, _, _, hwt⟩ := (Fact.out : ScaledJetCalculus) W' W' W' k
  obtain ⟨C, hC⟩ := hwt _ hinv
  refine ⟨max C 0, le_max_right _ _, fun u => ?_⟩
  have hsm : ContDiffOn ℝ ∞ (P u).1 originComplement := ((P u).2.1 0).contDiffOn
  have hpt : ∀ z ∈ originComplement, weightedNormIntegrand ((k + 1 : ℕ) : ℝ) k (firstOrderOperator γ B u.1) z ≤ max C 0 * weightedNormIntegrand (k : ℝ) k (P u).1 z := by
    intro z hz
    have hr : 1 ≤ slowWeight z := one_le_slowWeight z
    have heq : scaledJetNormSq k (firstOrderOperator γ B u.1) z = scaledJetNormSq k (fun w => (slowWeight w)⁻¹ • (P u).1 w) z := by
      apply hev
      filter_upwards [isOpen_puncturedPlane.mem_nhds hz] with w hw
      have hw1 : slowWeight w ≠ 0 := by linarith [one_le_slowWeight w]
      rw [hP u w hw, smul_smul, inv_mul_cancel₀ hw1, one_smul]
    have h1 := (hC (P u).1 hsm z hz).1
    rw [← heq] at h1
    have hpow : slowWeight z ^ (2 * (((k + 1 : ℕ) : ℝ))) = slowWeight z ^ (2 * (k : ℝ)) * slowWeight z ^ 2 := by
      rw [← Real.rpow_natCast (slowWeight z) 2, ← Real.rpow_add (by linarith)]
      congr 1; push_cast; ring
    have hJ : slowWeight z ^ 2 * scaledJetNormSq k (firstOrderOperator γ B u.1) z ≤ max C 0 * scaledJetNormSq k (P u).1 z := by
      have hb := scaledJetNormSq_nonneg k (P u).1 z
      calc slowWeight z ^ 2 * scaledJetNormSq k (firstOrderOperator γ B u.1) z ≤ slowWeight z ^ 2 * (C * (slowWeight z)⁻¹ ^ 2 * scaledJetNormSq k (P u).1 z) :=
            mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
        _ = C * scaledJetNormSq k (P u).1 z := by field_simp
        _ ≤ max C 0 * scaledJetNormSq k (P u).1 z := mul_le_mul_of_nonneg_right (le_max_left _ _) hb
    have ha : 0 ≤ slowWeight z ^ (2 * (k : ℝ)) := Real.rpow_nonneg (by linarith) _
    unfold weightedNormIntegrand
    rw [hpow]
    calc slowWeight z ^ (2 * (k : ℝ)) * slowWeight z ^ 2 * scaledJetNormSq k (firstOrderOperator γ B u.1) z / lengthScale z ^ 2
        = slowWeight z ^ (2 * (k : ℝ)) * (slowWeight z ^ 2 * scaledJetNormSq k (firstOrderOperator γ B u.1) z) / lengthScale z ^ 2 := by ring
      _ ≤ slowWeight z ^ (2 * (k : ℝ)) * (max C 0 * scaledJetNormSq k (P u).1 z) / lengthScale z ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hJ ha) (sq_nonneg _)
      _ = max C 0 * (slowWeight z ^ (2 * (k : ℝ)) * scaledJetNormSq k (P u).1 z / lengthScale z ^ 2) := by ring
  unfold weightedNormSq
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun z => weightedNormIntegrand_nonneg _ _ _ z)
    ((integrable_weightedNormIntegrand (P u) k k).const_mul _) ?_
  filter_upwards [ae_mem_puncturedPlane] with z hz
  exact hpt z hz

theorem sqrt_le_sqrt_mul_add_sqrt (M x y : ℝ) (hM : 0 ≤ M) (hx : 0 ≤ x) (hy : 0 ≤ y) (a : ℝ) (ha : a ≤ M * (x + y)) :
    √a ≤ √M * (√x + √y) := by
  have h1 : (√x + √y) ^ 2 ≥ x + y := by
    nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy, mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)]
  have h2 : a ≤ (√M * (√x + √y)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hM]
    exact ha.trans (mul_le_mul_of_nonneg_left h1 hM)
  calc √a ≤ √((√M * (√x + √y)) ^ 2) := Real.sqrt_le_sqrt h2
    _ = √M * (√x + √y) := Real.sqrt_sq (by positivity)

theorem exists_levelNorm_succ_le [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] [Fact WeightClassProperties] [Fact ScaledDerivBoundedCalculus] [Fact WeightedEllipticEstimate]
    {σ : W →L[ℝ] W} (s : InnerProductScale (rapidEquivariantSubmodule σ)) (hs : IsStandardScale s) {σ' : W' →L[ℝ] W'} (s' : InnerProductScale (rapidEquivariantSubmodule σ'))
    (hs' : IsStandardScale s') (P : rapidEquivariantSubmodule σ →ₗ[ℝ] rapidEquivariantSubmodule σ') (γ : Fin 2 → W →L[ℝ] W') (B : ℂ → W →L[ℝ] W')
    (hP : WeightedPuncturedPlane.RepresentsFirstOrderOperator P γ B) (hB : IsScaledDerivBounded 0 B) (hγ : IsOrthonormalAnticommuting γ) (hc : IsGloballyCoercive σ γ B) (k : ℕ) :
    ∃ C, ∀ u, s.levelNorm (k + 1) u ≤ C * (s'.levelNorm k (P u) + s.levelNorm k u) := by
  obtain ⟨C1, hC1, h1⟩ := hs.exists_inner_self_comparable_weightedNormSq (k + 1)
  obtain ⟨C2, hC2, h2⟩ := hs.exists_inner_self_comparable_weightedNormSq k
  obtain ⟨C3, hC3, h3⟩ := hs'.exists_inner_self_comparable_weightedNormSq k
  obtain ⟨C4, h4⟩ := ((Fact.out : WeightedEllipticEstimate) W W' σ γ B hγ hB ((k + 1 : ℕ) : ℝ) k).2 hc
  obtain ⟨C5, hC5, h5⟩ := exists_weightedNormSq_firstOrderOperator_le P γ B hP k
  have hk : ((k + 1 : ℕ) : ℝ) - 1 = (k : ℝ) := by push_cast; ring
  set D := max C4 0 with hD
  have hD0 : 0 ≤ D := le_max_right _ _
  set M := C1 * D * max (C5 * C3) C2 with hM
  have hM0 : 0 ≤ M := mul_nonneg (mul_nonneg hC1.le hD0) (le_max_of_le_right hC2.le)
  refine ⟨√M, fun u => ?_⟩
  have hx : 0 ≤ s'.innerForm k (P u) (P u) := (s'.inner_zero_self_nonneg _).trans (s'.inner_zero_le k _)
  have hy : 0 ≤ s.innerForm k u u := (s.inner_zero_self_nonneg _).trans (s.inner_zero_le k _)
  refine sqrt_le_sqrt_mul_add_sqrt M _ _ hM0 hx hy _ ?_
  have e4 := h4 u.1 u.2
  rw [hk] at e4
  have e4' : weightedNormSq ((k + 1 : ℕ) : ℝ) (k + 1) u.1 ≤
      D * (weightedNormSq ((k + 1 : ℕ) : ℝ) k (firstOrderOperator γ B u.1) + weightedNormSq (k : ℝ) 0 u.1) :=
    e4.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (add_nonneg (weightedNormSq_nonneg _ _ _) (weightedNormSq_nonneg _ _ _)))
  have e5 := h5 u
  have e6 := weightedNormSq_zero_le u (k : ℝ) k
  have e7 := (h3 (P u)).2
  have e8 := (h2 u).2
  have e1 := (h1 u).1
  have hmx1 : C5 * C3 ≤ max (C5 * C3) C2 := le_max_left _ _
  have hmx2 : C2 ≤ max (C5 * C3) C2 := le_max_right _ _
  have hinner : weightedNormSq ((k + 1 : ℕ) : ℝ) k (firstOrderOperator γ B u.1) + weightedNormSq (k : ℝ) 0 u.1 ≤
      max (C5 * C3) C2 * (s'.innerForm k (P u) (P u) + s.innerForm k u u) := by
    have a1 : weightedNormSq ((k + 1 : ℕ) : ℝ) k (firstOrderOperator γ B u.1) ≤ C5 * C3 * s'.innerForm k (P u) (P u) := by
      calc _ ≤ C5 * weightedNormSq (k : ℝ) k (P u).1 := e5
        _ ≤ C5 * (C3 * s'.innerForm k (P u) (P u)) := mul_le_mul_of_nonneg_left e7 hC5
        _ = _ := by ring
    have a2 : weightedNormSq (k : ℝ) 0 u.1 ≤ C2 * s.innerForm k u u := e6.trans e8
    nlinarith [mul_le_mul_of_nonneg_right hmx1 hx, mul_le_mul_of_nonneg_right hmx2 hy]
  calc s.innerForm (k + 1) u u ≤ C1 * weightedNormSq ((k + 1 : ℕ) : ℝ) (k + 1) u.1 := by exact_mod_cast e1
    _ ≤ C1 * (D * (max (C5 * C3) C2 * (s'.innerForm k (P u) (P u) + s.innerForm k u u))) :=
        mul_le_mul_of_nonneg_left (e4'.trans (mul_le_mul_of_nonneg_left hinner hD0)) hC1.le
    _ = M * (s'.innerForm k (P u) (P u) + s.innerForm k u u) := by rw [hM]; ring

end WeightedJetNormEstimates
open WeightedJetNormEstimates

theorem standardScaleElliptic [Fact StandardScaleCompactInjective] [Fact StandardScaleComplete] [Fact StandardScaleOperatorBounds] [Fact StandardScaleExistsMollifiers] [Fact WeightedEllipticEstimate]
    [Fact ScaledJetCalculus] [Fact ScaleFunctionsProperties] [Fact WeightClassProperties] [Fact ScaledDerivBoundedCalculus] [Fact MollifierWeakRegularity] [Fact StrongRegularityOfMollifiers]
    [Fact EllipticRangeKernelDecomposition] : StandardScaleElliptic := by
  have good : ∀ (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
      (τ : X →L[ℝ] X) (t : InnerProductScale (rapidEquivariantSubmodule τ)), IsStandardScale t → t.IsAdmissible := fun X _ _ _ τ t ht =>
    ⟨((Fact.out : StandardScaleCompactInjective) X τ t ht).1, ((Fact.out : StandardScaleCompactInjective) X τ t ht).2,
      (Fact.out : StandardScaleComplete) X τ t ht⟩
  intro W _ _ _ σ s hs W' _ _ _ σ' s' hs'
  refine ⟨good W σ s hs, fun P γ B hP hB hγ hc => ?_⟩
  have hestP := exists_levelNorm_succ_le s hs s' hs' P γ B hP hB hγ hc
  have hbddP : ∀ k, s.IsBoundedLinear s' (k + 1) k P :=
    ((Fact.out : StandardScaleOperatorBounds) W σ s hs W' σ' s' hs').2.2.2.2.2.1 P γ B hP hB
  obtain ⟨J, Js, J', Js', hM⟩ := (Fact.out : StandardScaleExistsMollifiers) W σ s hs W' σ' s' hs' P γ B hP hB
  have hi := ((Fact.out : StandardScaleCompactInjective) W σ s hs).2
  have hi' := ((Fact.out : StandardScaleCompactInjective) W' σ' s' hs').2
  refine ⟨hestP, (Fact.out : StrongRegularityOfMollifiers) _ _ s s' P J Js J' Js' hi hi' hbddP hestP hM, ?_⟩
  intro Ps γ' B' hPs hB' hγ' hc' hadj
  have hestPs := exists_levelNorm_succ_le s' hs' s hs Ps γ' B' hPs hB' hγ' hc'
  have hbddPs : ∀ k, s'.IsBoundedLinear s (k + 1) k Ps :=
    ((Fact.out : StandardScaleOperatorBounds) W' σ' s' hs' W σ s hs).2.2.2.2.2.1 Ps γ' B' hPs hB'
  obtain ⟨K, Ks, K', Ks', hM'⟩ := (Fact.out : StandardScaleExistsMollifiers) W' σ' s' hs' W σ s hs Ps γ' B' hPs hB'
  have e1 : InnerProductScale.HasEllipticEstimate s s' P Ps := ⟨hadj, hbddP, hbddPs, hestP⟩
  have e2 : InnerProductScale.HasEllipticEstimate s' s Ps P :=
    ⟨fun u v => by rw [s.inner_symm 0 (Ps u) v, ← hadj v u, s'.inner_symm], hbddPs, hbddP, hestPs⟩
  have hE : InnerProductScale.IsElliptic s s' P Ps :=
    ⟨⟨e1, (Fact.out : MollifierWeakRegularity) _ s _ s' P Ps J Js J' Js' hi hi' e1 hM⟩,
      ⟨e2, (Fact.out : MollifierWeakRegularity) _ s' _ s Ps P K Ks K' Ks' hi' hi e2 hM'⟩⟩
  exact ⟨hE, ((Fact.out : EllipticRangeKernelDecomposition) _ s _ s' P Ps (good W σ s hs) (good W' σ' s' hs') hE).1⟩

instance instFactStandardModelElliptic
    [Fact StandardScaleCompactInjective] [Fact StandardScaleComplete] [Fact StandardScaleOperatorBounds] [Fact StandardScaleExistsMollifiers] [Fact WeightedEllipticEstimate]
    [Fact ScaledJetCalculus] [Fact ScaleFunctionsProperties] [Fact WeightClassProperties] [Fact ScaledDerivBoundedCalculus] [Fact MollifierWeakRegularity] [Fact StrongRegularityOfMollifiers]
    [Fact EllipticRangeKernelDecomposition] : Fact StandardScaleElliptic := ⟨standardScaleElliptic⟩

end MonopoleEquations
