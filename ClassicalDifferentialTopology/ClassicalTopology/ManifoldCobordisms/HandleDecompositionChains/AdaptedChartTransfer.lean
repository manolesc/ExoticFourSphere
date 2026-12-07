import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.AlteredFieldOrbits
import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.CriticalPointSpheres
import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.IntersectionNumber

open scoped Manifold Topology ContDiff
open Set Function Filter Metric

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement

open ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {S S' : GradientSlabData I M}

namespace GradientSlabData

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
def AdaptedChart.transferOfEqAddConst {p : M} {lam : ℕ} (Ψ : S.AdaptedChart p lam) (hξ : ∀ x, S'.vectorField x = S.vectorField x) {c : ℝ} (hc : ∀ x ∈ Ψ.chart.source, S'.heightFunction x = S.heightFunction x + c)
    (hsub : Ψ.chart.source ⊆ S'.heightFunction ⁻¹' Icc (S'.lower + 2 * S'.margin) (S'.upper - 2 * S'.margin)) : S'.AdaptedChart p lam where
  chart := Ψ.chart
  mem_source := Ψ.mem_source
  apply_eq_zero := Ψ.apply_eq_zero
  contMDiffOn := Ψ.contMDiffOn
  contMDiffOn_symm := Ψ.contMDiffOn_symm
  eq_add_normalFormQuadratic x hx := by rw [hc x hx, hc p Ψ.mem_source, Ψ.eq_add_normalFormQuadratic x hx]; ring
  mfderiv_vectorField_eq x hx := by rw [hξ]; exact Ψ.mfderiv_vectorField_eq x hx
  source_subset_preimage_Icc := hsub

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
@[simp] lemma AdaptedChart.transferOfEqAddConst_chart {p : M} {lam : ℕ} (Ψ : S.AdaptedChart p lam) (hξ : ∀ x, S'.vectorField x = S.vectorField x) {c : ℝ} (hc) (hsub) :
    ⇑(Ψ.transferOfEqAddConst hξ (c := c) hc hsub).chart = Ψ.chart := rfl

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
@[simp] lemma AdaptedChart.transferOfEqAddConst_chart_symm {p : M} {lam : ℕ} (Ψ : S.AdaptedChart p lam) (hξ : ∀ x, S'.vectorField x = S.vectorField x) {c : ℝ} (hc) (hsub) :
    ⇑(Ψ.transferOfEqAddConst hξ (c := c) hc hsub).chart.symm = Ψ.chart.symm := rfl

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
lemma AdaptedChart.transferOfEqAddConst_chart_target {p : M} {lam : ℕ} (Ψ : S.AdaptedChart p lam) (hξ : ∀ x, S'.vectorField x = S.vectorField x) {c : ℝ} (hc) (hsub) :
    (Ψ.transferOfEqAddConst hξ (c := c) hc hsub).chart.target = Ψ.chart.target := rfl

end GradientSlabData

section

open ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.RegularValuePreimage

variable {n : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) N] [IsManifold (𝓡 (n + 1)) ∞ N]
  {F F' : N → ℝ} {b : ℝ} [IsRegularValue n F b] [IsRegularValue n F' b]
  {X : Type*} [TopologicalSpace X] {r : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin r)) X]
  {X' : Type*} [TopologicalSpace X'] {r' : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin r')) X']

def castLevelSet (hset : F' ⁻¹' {b} = F ⁻¹' {b}) (f : X → ↥(F ⁻¹' {b})) : X → ↥(F' ⁻¹' {b}) :=
  fun x => ⟨(f x).1, by rw [hset]; exact (f x).2⟩

omit [TopologicalSpace N] [TopologicalSpace X] in
@[simp] lemma coe_castLevelSet_apply (hset : F' ⁻¹' {b} = F ⁻¹' {b}) (f : X → ↥(F ⁻¹' {b})) (x : X) : ((castLevelSet hset f x : ↥(F' ⁻¹' {b})) : N) = (f x).1 := rfl

lemma range_mfderiv_val_comp {f : X → ↥(F ⁻¹' {b})} (hf : ContMDiff (𝓡 r) (𝓡 n) ∞ f) (x : X) :
    LinearMap.range (mfderiv (𝓡 r) (𝓡 (n + 1)) (Subtype.val ∘ f) x).toLinearMap =
      (LinearMap.range (mfderiv (𝓡 r) (𝓡 n) f x).toLinearMap).map (mfderiv (𝓡 n) (𝓡 (n + 1)) (Subtype.val : ↥(F ⁻¹' {b}) → N) (f x)).toLinearMap := by
  rw [mfderiv_comp x ((contMDiff_levelSet_inclusion (F := F) (b := b)).mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))]
  exact LinearMap.range_comp _ _

end

end ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement
