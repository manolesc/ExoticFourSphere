import MonopoleEquations.ExponentialDecay.SmallDefectDiscSolutions
import MonopoleEquations.RadialAndCylinderGauges.RegularSolutionCount
import MonopoleEquations.RadialAndCylinderGauges.BranchedExtensionAndTypes
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace WeightedDefectEstimates
open PlanarFieldEquations

theorem one_add_abs_div_two_le_cosh (x : ℝ) : (1 + |x|) / 2 ≤ Real.cosh x := by
  rw [← Real.cosh_abs, Real.cosh_eq]
  have := Real.add_one_le_exp |x|
  have := Real.exp_pos (-|x|)
  linarith

theorem norm_div_four_le_coshWeight (z : ℂ) : ‖z‖ / 4 ≤ coshWeight z := by
  have h1 := one_add_abs_div_two_le_cosh z.re
  have h2 := one_add_abs_div_two_le_cosh z.im
  have h3 := Complex.norm_le_abs_re_add_abs_im z
  have a1 := abs_nonneg z.re
  have a2 := abs_nonneg z.im
  unfold coshWeight
  have : (1 + |z.re|) / 2 * ((1 + |z.im|) / 2) ≤ Real.cosh z.re * Real.cosh z.im :=
    mul_le_mul h1 h2 (by positivity) (by linarith)
  nlinarith

theorem doubletCouplings_pos (t₀ t' : ℝ) (h₀ : 1 ≤ t₀) (h' : 2 < t') (a : GaugeFactor 2 2) : 0 < doubletCouplings t₀ t' a := by
  rcases a with i | i <;> fin_cases i <;> simp [doubletCouplings] <;> linarith

theorem couplingWeightedNormSq_doubletCouplings_nonneg (t₀ t' : ℝ) (h₀ : 1 ≤ t₀) (h' : 2 < t') (η : SelfDualTensor GaugeAlgebra) : 0 ≤ couplingWeightedNormSq (doubletCouplings t₀ t') η := by
  unfold couplingWeightedNormSq
  exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun α _ =>
    div_nonneg (sq_nonneg _) (doubletCouplings_pos t₀ t' h₀ h' _).le

theorem doubletFirstDefect_nonneg (t₀ t' : ℝ) (h₀ : 1 ≤ t₀) (h' : 2 < t') (v : MatterSpace) : 0 ≤ doubletFirstDefect t₀ t' v := by
  unfold doubletFirstDefect doubletFirstSumOfSquares vectorEntriesSqSum normSqSum
  have h1 : 0 ≤ t₀ - 1 := by linarith
  have h2 : 0 ≤ t' - 2 := by linarith
  have := Finset.sum_nonneg (fun k (_ : k ∈ Finset.univ) => sq_nonneg (bifundamentalMomentCircle (fun i => v (.inl i)) k))
  have := Finset.sum_nonneg (fun k (_ : k ∈ Finset.univ) => sq_nonneg (doubletMomentCircle (fun b => v (.inr b)) k))
  have : 0 ≤ ∑ k, bifundamentalCrossInner (fun i => v (.inl i)) k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  have : 0 ≤ ∑ k, bifundamentalRightMomentCircle (fun i => v (.inl i)) k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  have : 0 ≤ ∑ i, ∑ b, ⟪(fun i => v (.inl i)) i, (fun b => v (.inr b)) b⟫ ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun b _ => sq_nonneg _
  have : 0 ≤ bifundamentalRowInner (fun i => v (.inl i)) ^ 2 := sq_nonneg _
  have : 0 ≤ (∑ i, ‖(fun i => v (.inl i)) i‖ ^ 2 - 2 * ∑ i, ‖(fun b => v (.inr b)) i‖ ^ 2) ^ 2 := sq_nonneg _
  have : 0 ≤ (bifundamentalRowNormSq (fun i => v (.inl i)) 0 - bifundamentalRowNormSq (fun i => v (.inl i)) 1) ^ 2 := sq_nonneg _
  have := mul_nonneg h1 (Finset.sum_nonneg (fun k (_ : k ∈ Finset.univ) => sq_nonneg (bifundamentalMomentCircle (fun i => v (.inl i)) k)))
  have := mul_nonneg h2 (Finset.sum_nonneg (fun k (_ : k ∈ Finset.univ) => sq_nonneg (doubletMomentCircle (fun b => v (.inr b)) k)))
  nlinarith

theorem defectDensity_nonneg (t₀ t' : ℝ) (h₀ : 1 ≤ t₀) (h' : 2 < t') (m : WarpedMetric) (c : ℂ → FieldSpace) (z : ℂ) :
    0 ≤ planarDefectDensity t₀ t' m c z := by
  unfold planarDefectDensity
  have := couplingWeightedNormSq_doubletCouplings_nonneg t₀ t' h₀ h' (antiSelfDualFieldStrength m.orthonormalFrame (liftedPotential c) (complexEmbedding z))
  have := doubletFirstDefect_nonneg t₀ t' h₀ h' (c z).snd
  positivity

theorem zero_eval (v : MatterSpace) : (0 : BoundedPolynomialMap).eval v = 0 := by
  simp [BoundedPolynomialMap.eval]

theorem linearCombination_eq_zero_of_forall {N : ℕ} (l : RealCoordinateSpace N) (e : Fin N → ℂ → BoundedPolynomialMap) (z : ℂ) (h : ∀ j, e j z = 0) :
    linearCombination l e z = 0 := by
  simp [linearCombination, h]

theorem conjugate_sum_smul {N : ℕ} (k : SpinGaugeMonoid 2 2) (l : RealCoordinateSpace N) (p : Fin N → BoundedPolynomialMap) :
    BoundedPolynomialMap.conjugate k (∑ j, l j • p j) = ∑ j, l j • BoundedPolynomialMap.conjugate k (p j) := by
  funext d
  ext v
  simp [BoundedPolynomialMap.conjugate, Finset.sum_apply, map_sum, map_smul]

theorem linearCombination_isEquivariant {N : ℕ} (l : RealCoordinateSpace N) (e : Fin N → ℂ → BoundedPolynomialMap) (z : ℂ) (h : ∀ j, (e j z).IsEquivariant) :
    (linearCombination l e z).IsEquivariant := by
  intro g hg
  unfold linearCombination
  rw [conjugate_sum_smul]
  exact Finset.sum_congr rfl fun j _ => by rw [h j g hg]

theorem contDiff_linearCombination {N : ℕ} (l : RealCoordinateSpace N) (e : Fin N → ℂ → BoundedPolynomialMap) (h : ∀ j, ContDiff ℝ ∞ (e j)) :
    ContDiff ℝ ∞ (linearCombination l e) := by
  unfold linearCombination
  exact ContDiff.sum fun j _ => (h j).const_smul (l j)

end WeightedDefectEstimates
end MonopoleEquations
