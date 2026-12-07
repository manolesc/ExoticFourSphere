import MonopoleEquations.ThickenedFiniteIndexSystems.ThickeningData
import MonopoleEquations.SectionSpacesAndFibreAlgebras.FlatJetNormEstimates
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace WeightedPuncturedPlane

def diskCutoff (z : ℂ) : ℝ := Real.smoothTransition (2 - 2 * ‖z‖)

def lengthScale (z : ℂ) : ℝ := Real.exp (diskCutoff z * Real.log ‖z‖)

def slowWeight (z : ℂ) : ℝ := √(1 + ‖z‖ ^ 2) - diskCutoff z * Real.log ‖z‖

def originComplement : Set ℂ := {0}ᶜ

theorem isOpen_puncturedPlane : IsOpen originComplement := isOpen_compl_singleton

def coordDirection : Fin 2 → ℂ := ![1, Complex.I]

section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

def scaledJetNormSq (k : ℕ) (f : ℂ → A) (z : ℂ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), (lengthScale z ^ j * ‖iteratedFDeriv ℝ j f z‖) ^ 2

structure IsScaledDerivBounded (p : ℝ) (f : ℂ → A) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ f originComplement
  scaledJetNormSq_le : ∀ k, ∃ C, ∀ z ∈ originComplement, scaledJetNormSq k f z ≤ C * slowWeight z ^ (2 * p)

def IsRapidlyDecaying (f : ℂ → A) : Prop := ∀ p, IsScaledDerivBounded p f

structure IsWeight (m : ℂ → ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ m originComplement
  pos : ∀ z ∈ originComplement, 0 < m z
  scaledJetNormSq_le_sq : ∀ k, ∃ C, ∀ z ∈ originComplement, scaledJetNormSq k m z ≤ C * m z ^ 2

def weightedNormIntegrand (p : ℝ) (k : ℕ) (f : ℂ → A) (z : ℂ) : ℝ := slowWeight z ^ (2 * p) * scaledJetNormSq k f z / lengthScale z ^ 2

def weightedNormSq (p : ℝ) (k : ℕ) (f : ℂ → A) : ℝ := ∫ z, weightedNormIntegrand p k f z

structure IsScaledDerivBoundedFamily (p : ℝ) (β : ℝ → ℂ → A) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ (fun q : ℝ × ℂ => β q.1 q.2) (Set.univ ×ˢ originComplement)
  scaledJetNormSq_iteratedDeriv_le : ∀ (i k : ℕ) (T : ℝ), ∃ C, ∀ t, |t| ≤ T → ∀ z ∈ originComplement,
    scaledJetNormSq k (fun w => iteratedDeriv i (fun s => β s w) t) z ≤ C * slowWeight z ^ (2 * p)

structure IsWeightFamily (m : ℝ → ℂ → ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ (fun q : ℝ × ℂ => m q.1 q.2) (Set.univ ×ˢ originComplement)
  pos : ∀ t, ∀ z ∈ originComplement, 0 < m t z
  scaledJetNormSq_iteratedDeriv_le : ∀ (i k : ℕ) (T : ℝ), ∃ C, ∀ t, |t| ≤ T → ∀ z ∈ originComplement,
    scaledJetNormSq k (fun w => iteratedDeriv i (fun s => m s w) t) z ≤ C * slowWeight z ^ (2 * i) * m t z ^ 2

theorem scaledJetNormSq_add_le {f g : ℂ → A} (hf : ContDiffOn ℝ ∞ f originComplement) (hg : ContDiffOn ℝ ∞ g originComplement) (k : ℕ) {z : ℂ}
    (hz : z ∈ originComplement) : scaledJetNormSq k (f + g) z ≤ 2 * scaledJetNormSq k f z + 2 * scaledJetNormSq k g z := by
  unfold scaledJetNormSq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have h1 : ContDiffAt ℝ j f z :=
    (hf.contDiffAt (isOpen_puncturedPlane.mem_nhds hz)).of_le (by exact_mod_cast le_top)
  have h2 : ContDiffAt ℝ j g z :=
    (hg.contDiffAt (isOpen_puncturedPlane.mem_nhds hz)).of_le (by exact_mod_cast le_top)
  rw [iteratedFDeriv_add_apply h1 h2]
  have hl : 0 ≤ lengthScale z ^ j := pow_nonneg (Real.exp_pos _).le j
  have h3 := mul_le_mul_of_nonneg_left
    (norm_add_le (iteratedFDeriv ℝ j f z) (iteratedFDeriv ℝ j g z)) hl
  have h4 : 0 ≤ lengthScale z ^ j * ‖iteratedFDeriv ℝ j f z + iteratedFDeriv ℝ j g z‖ := by positivity
  nlinarith [sq_nonneg (lengthScale z ^ j * ‖iteratedFDeriv ℝ j f z‖ - lengthScale z ^ j * ‖iteratedFDeriv ℝ j g z‖)]

theorem scaledJetNormSq_smul {f : ℂ → A} (hf : ContDiffOn ℝ ∞ f originComplement) (c : ℝ) (k : ℕ) {z : ℂ} (hz : z ∈ originComplement) :
    scaledJetNormSq k (c • f) z = c ^ 2 * scaledJetNormSq k f z := by
  unfold scaledJetNormSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : ContDiffAt ℝ j f z :=
    (hf.contDiffAt (isOpen_puncturedPlane.mem_nhds hz)).of_le (by exact_mod_cast le_top)
  rw [iteratedFDeriv_const_smul_apply h1, norm_smul, Real.norm_eq_abs, mul_pow, mul_pow, mul_pow,
    sq_abs]
  ring

theorem IsScaledDerivBounded.add {p : ℝ} {f g : ℂ → A} (hf : IsScaledDerivBounded p f) (hg : IsScaledDerivBounded p g) : IsScaledDerivBounded p (f + g) :=
  ⟨hf.contDiffOn.add hg.contDiffOn, fun k => by
    obtain ⟨C, hC⟩ := hf.scaledJetNormSq_le k
    obtain ⟨D, hD⟩ := hg.scaledJetNormSq_le k
    exact ⟨2 * C + 2 * D, fun z hz => by
      have := scaledJetNormSq_add_le hf.contDiffOn hg.contDiffOn k hz
      nlinarith [hC z hz, hD z hz]⟩⟩

theorem IsScaledDerivBounded.smul {p : ℝ} {f : ℂ → A} (hf : IsScaledDerivBounded p f) (c : ℝ) : IsScaledDerivBounded p (c • f) :=
  ⟨hf.contDiffOn.const_smul c, fun k => by
    obtain ⟨C, hC⟩ := hf.scaledJetNormSq_le k
    exact ⟨c ^ 2 * C, fun z hz => by
      rw [scaledJetNormSq_smul hf.contDiffOn c k hz, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hC z hz) (sq_nonneg c)⟩⟩

theorem IsScaledDerivBounded.zero (p : ℝ) : IsScaledDerivBounded p (0 : ℂ → A) :=
  ⟨contDiffOn_const, fun k => ⟨0, fun z _ => by simp [scaledJetNormSq, iteratedFDeriv_zero]⟩⟩
end

section
variable {W W' W'' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
  [InnerProductSpace ℝ W'] [NormedAddCommGroup W''] [InnerProductSpace ℝ W'']

def rapidEquivariantSubmodule (σ : W →L[ℝ] W) : Submodule ℝ (ℂ → W) where
  carrier := {f | IsRapidlyDecaying f ∧ f 0 = 0 ∧ ∀ z, f z = σ (f (-z))}
  add_mem' := fun {f g} hf hg => ⟨fun p => (hf.1 p).add (hg.1 p), by simp [hf.2.1, hg.2.1], fun z => by
    simp only [Pi.add_apply, map_add, ← hf.2.2 z, ← hg.2.2 z]⟩
  zero_mem' := ⟨fun p => IsScaledDerivBounded.zero p, rfl, fun _ => by simp⟩
  smul_mem' := fun c f hf => ⟨fun p => (hf.1 p).smul c, by simp [hf.2.1], fun z => by
    simp only [Pi.smul_apply, map_smul, ← hf.2.2 z]⟩

structure IsStandardScale {σ : W →L[ℝ] W} (s : InnerProductScale (rapidEquivariantSubmodule σ)) : Prop where
  inner_zero_eq_integral : ∀ u v : rapidEquivariantSubmodule σ, s.innerForm 0 u v = ∫ z, ⟪u.1 z, v.1 z⟫ / lengthScale z ^ 2
  exists_inner_self_comparable_weightedNormSq : ∀ k : ℕ, ∃ C, 0 < C ∧ ∀ u : rapidEquivariantSubmodule σ, s.innerForm k u u ≤ C * weightedNormSq k k u.1 ∧ weightedNormSq k k u.1 ≤ C * s.innerForm k u u

def firstOrderOperator (γ : Fin 2 → W →L[ℝ] W') (B : ℂ → W →L[ℝ] W') (f : ℂ → W) (z : ℂ) : W' :=
  lengthScale z • ∑ i, γ i (fderiv ℝ f z (coordDirection i)) + B z (f z)

def RepresentsFirstOrderOperator {σ : W →L[ℝ] W} {σ' : W' →L[ℝ] W'} (P : rapidEquivariantSubmodule σ →ₗ[ℝ] rapidEquivariantSubmodule σ') (γ : Fin 2 → W →L[ℝ] W')
    (B : ℂ → W →L[ℝ] W') : Prop := ∀ u, ∀ z ∈ originComplement, (P u).1 z = slowWeight z • firstOrderOperator γ B u.1 z

def RepresentsMultiplication {σ : W →L[ℝ] W} {σ' : W' →L[ℝ] W'} (K : rapidEquivariantSubmodule σ →ₗ[ℝ] rapidEquivariantSubmodule σ') (B : ℂ → W →L[ℝ] W') : Prop :=
  ∀ u, ∀ z ∈ originComplement, (K u).1 z = B z (u.1 z)

def RepresentsBilinearMultiplication {σ : W →L[ℝ] W} {σ' : W' →L[ℝ] W'} {σ'' : W'' →L[ℝ] W''} (Q : rapidEquivariantSubmodule σ →ₗ[ℝ] rapidEquivariantSubmodule σ' →ₗ[ℝ] rapidEquivariantSubmodule σ'')
    (β : ℂ → W →L[ℝ] W' →L[ℝ] W'') : Prop := ∀ u v, ∀ z ∈ originComplement, (Q u v).1 z = β z (u.1 z) (v.1 z)

def IsOrthonormalAnticommuting (γ : Fin 2 → W →L[ℝ] W') : Prop :=
  ∀ i j v w, ⟪γ i v, γ j w⟫ + ⟪γ j v, γ i w⟫ = if i = j then 2 * ⟪v, w⟫ else 0

def IsCoerciveOn (S : Set ℂ) (σ : W →L[ℝ] W) (γ : Fin 2 → W →L[ℝ] W') (B : ℂ → W →L[ℝ] W') : Prop :=
  ∃ R c : ℝ, 0 < c ∧ ∀ f ∈ rapidEquivariantSubmodule σ, (∀ z, f z ≠ 0 → R < slowWeight z ∧ z ∈ S) →
    c * weightedNormSq 0 0 f ≤ weightedNormSq 0 0 (firstOrderOperator γ B f)

abbrev IsGloballyCoercive (σ : W →L[ℝ] W) (γ : Fin 2 → W →L[ℝ] W') (B : ℂ → W →L[ℝ] W') : Prop :=
  IsCoerciveOn Set.univ σ γ B

def innerDisk : Set ℂ := {z | ‖z‖ < 1 / 4}

def outsideUnitDisk : Set ℂ := {z | 1 < ‖z‖}

def IsAdjointPair (γ : W →L[ℝ] W') (γs : W' →L[ℝ] W) : Prop := ∀ v w, ⟪γ v, w⟫ = ⟪v, γs w⟫

def adjointZerothOrderTerm (γs : Fin 2 → W' →L[ℝ] W) (Bs : ℂ → W' →L[ℝ] W) (z : ℂ) : W' →L[ℝ] W :=
  Bs z + ∑ i, (fderiv ℝ lengthScale z (coordDirection i) - lengthScale z * fderiv ℝ slowWeight z (coordDirection i) / slowWeight z) • γs i

def angularRotation (J : W →L[ℝ] W) (z : ℂ) : W →L[ℝ] W := (z.re / ‖z‖) • (1 : W →L[ℝ] W) - (z.im / ‖z‖) • J

structure IsNondegenerateCylinderModel (σ J Λ : W →L[ℝ] W) : Prop where
  isAdjointPair_neg : IsAdjointPair J (-J)
  comp_self_eq_neg_one : J ∘L J = -1
  isAdjointPair_self : IsAdjointPair Λ Λ
  comp_comm : J ∘L Λ = Λ ∘L J
  eq_zero_of_twisted_fixed : ∀ v, σ (NormedSpace.exp ((-Real.pi) • (J ∘L Λ)) v) = v → v = 0

open Classical in
def evalAt {σ : W →L[ℝ] W} (s : InnerProductScale (rapidEquivariantSubmodule σ)) (m : ℕ) (z : ℂ) : s.CompletedLevel m →L[ℝ] W :=
  if h : ∃ T : s.CompletedLevel m →L[ℝ] W, ∀ u, T (s.toCompletedLevel m u) = u.1 z then h.choose else 0
end

def exhaustionCutoff (n : ℕ) (z : ℂ) : ℝ := by
  classical exact if z = 0 then 0 else Real.smoothTransition (2 - slowWeight z / (n + 1))

end WeightedPuncturedPlane
end MonopoleEquations
