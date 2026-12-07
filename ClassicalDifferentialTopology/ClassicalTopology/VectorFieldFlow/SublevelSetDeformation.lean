import ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow.RegularIntervalFlow
import ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow.ContinuousFlow
import Mathlib.Topology.Homotopy.Equiv

open scoped Manifold Topology ContDiff Bundle
open Set Filter Function

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow

open ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {f : M → ℝ} {a b : ℝ}

namespace RegularIntervalFlowData

variable (Φ : RegularIntervalFlowData I f a b)

theorem continuous_flowMap_uncurry : Continuous fun p : ℝ × M => Φ.flowMap p.1 p.2 :=
  continuous_flow_uncurry Φ.contMDiff_one_vectorField

theorem continuous_flowMap (t : ℝ) : Continuous (Φ.flowMap t) := continuous_flow_of_contMDiff Φ.contMDiff_one_vectorField t

theorem continuous_flowMap_comp {Y : Type*} [TopologicalSpace Y] {τ : Y → ℝ} {g : Y → M}
    (hτ : Continuous τ) (hg : Continuous g) : Continuous fun y => Φ.flowMap (τ y) (g y) :=
  Φ.continuous_flowMap_uncurry.comp (hτ.prodMk hg)

def flowMapHomeomorph (t : ℝ) : M ≃ₜ M := flowHomeomorph Φ.exists_integralCurve Φ.contMDiff_one_vectorField t

@[simp] lemma flowMapHomeomorph_apply (t : ℝ) (x : M) : Φ.flowMapHomeomorph t x = Φ.flowMap t x := rfl
@[simp] lemma flowMapHomeomorph_symm_apply (t : ℝ) (x : M) :
    (Φ.flowMapHomeomorph t).symm x = Φ.flowMap (-t) x := rfl

variable (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
include hf

def sublevelSetHomeomorph (hab : a ≤ b) : sublevelSet f b ≃ₜ sublevelSet f a where
  toEquiv := Φ.sublevelSetEquiv hf hab
  continuous_toFun := (Φ.continuous_flowMap (a - b)).subtype_map fun x hx => Φ.apply_flowMap_lower_sub_upper_le hf hab x hx
  continuous_invFun := (Φ.continuous_flowMap (b - a)).subtype_map fun x hx => Φ.apply_flowMap_upper_sub_lower_le hf hab x hx

lemma sublevelSetHomeomorph_apply (hab : a ≤ b) (x : sublevelSet f b) :
    (Φ.sublevelSetHomeomorph hf hab x : M) = Φ.flowMap (a - b) x := rfl

def levelSetHomeomorph (hab : a ≤ b) : f ⁻¹' {b} ≃ₜ f ⁻¹' {a} where
  toEquiv := Φ.levelSetEquiv hf hab
  continuous_toFun := (Φ.continuous_flowMap (a - b)).subtype_map fun x hx => Φ.apply_flowMap_lower_sub_upper_eq hf hab x hx
  continuous_invFun := (Φ.continuous_flowMap (b - a)).subtype_map fun x hx => Φ.apply_flowMap_upper_sub_lower_eq hf hab x hx

def levelSetProdIccHomeomorph : (f ⁻¹' {a}) × Icc (0 : ℝ) (b - a) ≃ₜ f ⁻¹' Icc a b where
  toEquiv := Φ.levelSetProdIccEquiv hf
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact Φ.continuous_flowMap_comp (continuous_subtype_val.comp continuous_snd)
      (continuous_subtype_val.comp continuous_fst)
  continuous_invFun := by
    have hfc : Continuous f := hf.continuous
    refine Continuous.prodMk ?_ ?_
    · apply Continuous.subtype_mk
      exact Φ.continuous_flowMap_comp ((hfc.comp continuous_subtype_val).sub continuous_const).neg
        continuous_subtype_val
    · exact ((hfc.comp continuous_subtype_val).sub continuous_const).subtype_mk _

omit hf in
def _root_.ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow.retractionTime (f : M → ℝ) (a : ℝ) (x : M) : ℝ := max 0 (f x - a)

omit [CompleteSpace E] [T2Space M] [TopologicalSpace M] hf in
lemma retractionTime_nonneg (x : M) : 0 ≤ retractionTime f a x := le_max_left _ _

omit [CompleteSpace E] [T2Space M] [TopologicalSpace M] hf in
lemma retractionTime_eq_zero {x : M} (hx : f x ≤ a) : retractionTime f a x = 0 :=
  max_eq_left (sub_nonpos.2 hx)

omit [CompleteSpace E] [T2Space M] [I.Boundaryless] [IsManifold I ∞ M] in
lemma continuous_retractionTime : Continuous (retractionTime f a) :=
  continuous_const.max ((hf.continuous).sub continuous_const)

def sublevelSetRetraction (_hab : a ≤ b) : C(sublevelSet f b, sublevelSet f a) where
  toFun x := ⟨Φ.flowMap (-retractionTime f a x) x, by
    rw [mem_sublevelSet]
    by_cases hx : f (x : M) ≤ a
    · rw [retractionTime_eq_zero (f := f) (a := a) hx, neg_zero, flowMap_zero]; exact hx
    · push Not at hx
      have hσ : retractionTime f a x = f x - a := max_eq_right (by linarith)
      rw [hσ, Φ.apply_flowMap_neg_eq_sub hf x ⟨hx.le, x.2⟩ ⟨by linarith, le_rfl⟩]
      linarith⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact Φ.continuous_flowMap_comp ((continuous_retractionTime (a := a) hf).comp continuous_subtype_val).neg
      continuous_subtype_val

omit [CompleteSpace E] [T2Space M] [I.Boundaryless] [IsManifold I ∞ M] hf in
def _root_.ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow.sublevelSetInclusion (hab : a ≤ b) : C(sublevelSet f a, sublevelSet f b) where
  toFun x := ⟨x, le_trans x.2 hab⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

lemma sublevelSetRetraction_sublevelSetInclusion (hab : a ≤ b) (x : sublevelSet f a) :
    Φ.sublevelSetRetraction hf hab (sublevelSetInclusion hab x) = x := by
  ext
  show Φ.flowMap (-retractionTime f a x) x = x
  rw [retractionTime_eq_zero (f := f) (a := a) x.2, neg_zero, flowMap_zero]

def retractionHomotopy (hab : a ≤ b) :
    ContinuousMap.Homotopy (ContinuousMap.id (sublevelSet f b))
      ((sublevelSetInclusion hab).comp (Φ.sublevelSetRetraction hf hab)) where
  toFun p := ⟨Φ.flowMap (-((p.1 : ℝ) * retractionTime f a p.2)) p.2, by
    rw [mem_sublevelSet]
    exact le_trans (Φ.apply_flowMap_neg_le hf _ (mul_nonneg p.1.2.1 (retractionTime_nonneg _))) p.2.2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact Φ.continuous_flowMap_comp
      ((continuous_subtype_val.comp continuous_fst).mul
        ((continuous_retractionTime (a := a) hf).comp (continuous_subtype_val.comp continuous_snd))).neg
      (continuous_subtype_val.comp continuous_snd)
  map_zero_left x := by ext; simp
  map_one_left x := by
    ext
    show Φ.flowMap (-((1 : ℝ) * retractionTime f a x)) x = Φ.flowMap (-retractionTime f a x) x
    rw [one_mul]

lemma retractionHomotopy_apply_of_le (hab : a ≤ b) (τ : unitInterval) (x : sublevelSet f b) (hx : f (x : M) ≤ a) :
    (Φ.retractionHomotopy hf hab (τ, x) : M) = x := by
  show Φ.flowMap (-((τ : ℝ) * retractionTime f a x)) x = x
  rw [retractionTime_eq_zero (f := f) (a := a) hx, mul_zero, neg_zero, flowMap_zero]

def sublevelSetHomotopyEquiv (hab : a ≤ b) : ContinuousMap.HomotopyEquiv (sublevelSet f a) (sublevelSet f b) where
  toFun := sublevelSetInclusion hab
  invFun := Φ.sublevelSetRetraction hf hab
  left_inv := by
    have : (Φ.sublevelSetRetraction hf hab).comp (sublevelSetInclusion hab) = ContinuousMap.id _ := by
      ext x; exact congrArg Subtype.val (Φ.sublevelSetRetraction_sublevelSetInclusion hf hab x)
    rw [this]
  right_inv := ⟨(Φ.retractionHomotopy hf hab).symm⟩

end RegularIntervalFlowData

theorem exists_sublevelSetHomeomorph_of_not_isCriticalPoint [FiniteDimensional ℝ E] [CompactSpace M]
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hab : a ≤ b)
    (hcrit : ∀ x, f x ∈ Icc a b → ¬ IsCriticalPoint I f x) :
    Nonempty (sublevelSet f b ≃ₜ sublevelSet f a) ∧ Nonempty (f ⁻¹' {b} ≃ₜ f ⁻¹' {a}) ∧
      Nonempty ((f ⁻¹' {a}) × Icc (0:ℝ) (b - a) ≃ₜ f ⁻¹' Icc a b) ∧
      ∃ e : ContinuousMap.HomotopyEquiv (sublevelSet f a) (sublevelSet f b),
        e.toFun = sublevelSetInclusion hab := by
  obtain ⟨Φ⟩ := RegularIntervalFlowData.nonempty_of_not_isCriticalPoint hf hcrit
  exact ⟨⟨Φ.sublevelSetHomeomorph hf hab⟩, ⟨Φ.levelSetHomeomorph hf hab⟩, ⟨Φ.levelSetProdIccHomeomorph hf⟩,
    ⟨Φ.sublevelSetHomotopyEquiv hf hab, rfl⟩⟩

end ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow
