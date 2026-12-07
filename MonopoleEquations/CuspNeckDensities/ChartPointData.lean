import MonopoleEquations.CuspNeckDensities.CollarUniformDerivBounds
open scoped ContDiff Topology Real
open Set Metric Filter
noncomputable section
namespace MonopoleEquations.NeckCollarCharts
open MonopoleEquations MonopoleEquations.BubbleGluing

structure ChartPointData where
  modulus : ℝ
  centreTime : ℝ
  depth : ℝ
  side : ℝ
  pointTime : ℝ
  pointCoord : ℂ

def ChartPointData.IsAdmissible (A : ℝ) (q : ChartPointData) : Prop := 1 ≤ A ∧ 100 * A ≤ q.modulus ∧ 100 ≤ q.modulus ∧ 1 ≤ q.depth ∧ q.depth ≤ q.modulus / 2 ∧
  (q.side = 1 ∨ q.side = -1) ∧ |q.pointTime - q.centreTime| ≤ 1 ∧ ‖q.pointCoord‖ ≤ 1

abbrev AdmissibleChartPoint (A : ℝ) := {q : ChartPointData // q.IsAdmissible A}
def pointSet {A : ℝ} (q : AdmissibleChartPoint A) : Set (ℝ × ℂ) := {(q.1.pointTime, q.1.pointCoord)}

def modulusAtTime (q : ChartPointData) (σ : ℝ) : ℝ := q.modulus * Real.exp (q.centreTime - σ)
def chartRadius (q : ChartPointData) : ℝ := q.depth / 100
def depthCoord (q : ChartPointData) (ξ : ℂ) : ℝ := q.depth + q.side * chartRadius q * ξ.re
def pointDepth (q : ChartPointData) : ℝ := depthCoord q q.pointCoord

section
variable (G Gi : ℝ → ℝ)
def rescaledDepth (q : ChartPointData) (x : ℝ × ℂ) : ℝ := neckRescale G Gi q.modulus (modulusAtTime q x.1) (depthCoord q x.2)
def rescaledCentreDepth (q : ChartPointData) (x : ℝ × ℂ) : ℝ := neckRescale G Gi q.modulus (modulusAtTime q x.1) q.depth
def normalizedDepthOffset (q : ChartPointData) (x : ℝ × ℂ) : ℝ := q.side * (rescaledDepth G Gi q x - rescaledCentreDepth G Gi q x) / chartRadius q
def inverseScale (A : ℝ) (q : ChartPointData) (σ : ℝ) : ℝ := (2 * modulusAtTime q σ + 2 * A)⁻¹
def scaledPosition (A : ℝ) (q : ChartPointData) (x : ℝ × ℂ) : ℝ := inverseScale A q x.1 * (A + 2 * rescaledDepth G Gi q x)
def rescaledChartDensity (A : ℝ) (q : ChartPointData) (x : ℝ × ℂ) : ℝ := -2 * Real.log ((A + 2 * rescaledDepth G Gi q x) / chartRadius q) + 2 * Real.log A +
  regularizedLogSincProfile (scaledPosition G Gi A q x) - regularizedLogSincProfile (inverseScale A q x.1 * A) + logSincProfile (1 - scaledPosition G Gi A q x) - logSincProfile (1 - inverseScale A q x.1 * A)

abbrev ComparableScales := {p : ℝ × ℝ × ℝ // 0 < p.1 ∧ p.1 ≤ 4 * p.2.1 ∧ p.2.1 ≤ 4 * p.1 ∧ 0 < p.2.2 ∧ p.2.2 ≤ 2 / 3 * p.1}
def normalizedNeckRescale (p : ComparableScales) (t : ℝ × ℝ × ℝ) : ℝ := neckRescale G Gi (p.1.1 * t.1) (p.1.2.1 * t.2.1) (p.1.2.2 * t.2.2) / p.1.2.2
end

theorem exists_pos_le_deriv_neckRescale [hN : Fact NeckRescaleProperties] {G Gi : ℝ → ℝ} (hG : IsNeckCoordinate G Gi) : ∃ c > 0,
    HasUniformDerivBounds 15 (fun _ : ComparableScales => closedBall ((1, 1, 1) : ℝ × ℝ × ℝ) (1 / 10)) 1 (normalizedNeckRescale G Gi) ∧
    ∀ A A' x, 0 < A → A ≤ 8 * A' → A' ≤ 8 * A → 0 < x → x ≤ 5 / 6 * A →
      c ≤ deriv (neckRescale G Gi A A') x ∧ c * x ≤ neckRescale G Gi A A' x := by
  obtain ⟨c, hc, h1, h2⟩ := (hN.out G Gi hG).2.2 4 15 (by norm_num)
  exact ⟨c, hc, h1, fun A A' x a b d e f => h2 A A' x a (by linarith) (by linarith) e f⟩

theorem strictMonoOn_neckRescale [hN : Fact NeckRescaleProperties] {G Gi : ℝ → ℝ} (hG : IsNeckCoordinate G Gi) {A A' : ℝ} (hA : 0 < A) (hA' : 0 < A') :
    StrictMonoOn (neckRescale G Gi A A') (Ioo 0 A) := by
  have h := hN.out G Gi hG
  apply strictMonoOn_of_deriv_pos (convex_Ioo 0 A)
  · intro x hx
    have hc := h.2.1.continuousOn.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
      (s := Ioo 0 A) (fun y hy => ⟨hA, hA', hy.1, hy.2⟩)
    exact hc.continuousWithinAt hx
  · intro x hx
    rw [interior_Ioo] at hx
    exact (h.1 A A' x hA hA' hx).2.2.2.2.2

end MonopoleEquations.NeckCollarCharts
