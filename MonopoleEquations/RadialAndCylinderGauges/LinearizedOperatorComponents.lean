import MonopoleEquations.RadialAndCylinderGauges.CovariantDerivativeComponents
import MonopoleEquations.RadialAndCylinderGauges.MetricAndCovarianceProperties
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter
noncomputable section
namespace MonopoleEquations
namespace AnnularCutoffEstimates
open PlanarFieldEquations

section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
lemma derivAlongReal_smul (β : ℂ → ℝ) (f : ℂ → A) (z : ℂ) (hβ : DifferentiableAt ℝ β z)
    (hf : DifferentiableAt ℝ f z) : derivAlongReal (fun x => β x • f x) z = derivAlongReal β z • f z + β z • derivAlongReal f z := by
  unfold derivAlongReal; rw [fderiv_fun_smul hβ hf]; simp [add_comm]
lemma derivAlongImag_smul (β : ℂ → ℝ) (f : ℂ → A) (z : ℂ) (hβ : DifferentiableAt ℝ β z)
    (hf : DifferentiableAt ℝ f z) : derivAlongImag (fun x => β x • f x) z = derivAlongImag β z • f z + β z • derivAlongImag f z := by
  unfold derivAlongImag; rw [fderiv_fun_smul hβ hf]; simp [add_comm]
end

lemma withLp_prod_ext {α β : Type} {x y : WithLp 2 (α × β)} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) :
    x = y := (WithLp.ext_iff (p := 2)).2 (Prod.ext h1 h2)

def frameComponentProj (i : Fin 4) : FieldSpace →L[ℝ] GaugeAlgebra := PiLp.proj 2 (fun _ : Fin 4 => GaugeAlgebra) i ∘L WithLp.fstL 2 ℝ _ _
lemma frameComponentProj_apply (i : Fin 4) (w : FieldSpace) : frameComponentProj i w = w.fst i := rfl
def spinorProj : FieldSpace →L[ℝ] MatterSpace := WithLp.sndL 2 ℝ _ _
lemma spinorProj_apply (w : FieldSpace) : spinorProj w = w.snd := rfl

lemma logConformalFactor_hyperbolicPlaneProductMetric (z : ℂ) : hyperbolicPlaneProductMetric.logConformalFactor z = 0 := rfl
lemma potentialRe_hyperbolicPlaneProductMetric (v : ℂ → FieldSpace) : potentialRe hyperbolicPlaneProductMetric v = fun x => (v x).fst 0 := by funext x; simp [potentialRe, logConformalFactor_hyperbolicPlaneProductMetric]
lemma potentialIm_hyperbolicPlaneProductMetric (v : ℂ → FieldSpace) : potentialIm hyperbolicPlaneProductMetric v = fun x => (v x).fst 2 := by funext x; simp [potentialIm, logConformalFactor_hyperbolicPlaneProductMetric]
lemma firstFiberPotential_eq (v : ℂ → FieldSpace) : firstFiberPotential v = fun x => (v x).fst 1 := rfl
lemma secondFiberPotential_eq (v : ℂ → FieldSpace) : secondFiberPotential v = fun x => (v x).fst 3 := rfl
lemma spinorField_eq (v : ℂ → FieldSpace) : spinorField v = fun x => (v x).snd := rfl

lemma differentiableAt_fst_apply {v : ℂ → FieldSpace} {z : ℂ} (hv : DifferentiableAt ℝ v z) (i : Fin 4) :
    DifferentiableAt ℝ (fun x => (v x).fst i) z := ((frameComponentProj i).differentiableAt).comp z hv
lemma differentiableAt_snd_of_differentiableAt {v : ℂ → FieldSpace} {z : ℂ} (hv : DifferentiableAt ℝ v z) :
    DifferentiableAt ℝ (fun x => (v x).snd) z := (spinorProj.differentiableAt).comp z hv

lemma adjointCovDerivRe_smul (m : WarpedMetric) (c : ℂ → FieldSpace) (β : ℂ → ℝ) (f : ℂ → GaugeAlgebra) (z : ℂ) (hβ : DifferentiableAt ℝ β z)
    (hf : DifferentiableAt ℝ f z) : adjointCovDerivRe m c (fun x => β x • f x) z = derivAlongReal β z • f z + β z • adjointCovDerivRe m c f z := by
  simp only [adjointCovDerivRe, derivAlongReal_smul β f z hβ hf, map_smul, smul_add]; abel
lemma adjointCovDerivIm_smul (m : WarpedMetric) (c : ℂ → FieldSpace) (β : ℂ → ℝ) (f : ℂ → GaugeAlgebra) (z : ℂ) (hβ : DifferentiableAt ℝ β z)
    (hf : DifferentiableAt ℝ f z) : adjointCovDerivIm m c (fun x => β x • f x) z = derivAlongImag β z • f z + β z • adjointCovDerivIm m c f z := by
  simp only [adjointCovDerivIm, derivAlongImag_smul β f z hβ hf, map_smul, smul_add]; abel
lemma matterCovDerivRe_smul (m : WarpedMetric) (c : ℂ → FieldSpace) (β : ℂ → ℝ) (f : ℂ → MatterSpace) (z : ℂ) (hβ : DifferentiableAt ℝ β z)
    (hf : DifferentiableAt ℝ f z) : matterCovDerivRe m c (fun x => β x • f x) z = derivAlongReal β z • f z + β z • matterCovDerivRe m c f z := by
  simp only [matterCovDerivRe, derivAlongReal_smul β f z hβ hf, map_smul, smul_add]; abel
lemma matterCovDerivIm_smul (m : WarpedMetric) (c : ℂ → FieldSpace) (β : ℂ → ℝ) (f : ℂ → MatterSpace) (z : ℂ) (hβ : DifferentiableAt ℝ β z)
    (hf : DifferentiableAt ℝ f z) : matterCovDerivIm m c (fun x => β x • f x) z = derivAlongImag β z • f z + β z • matterCovDerivIm m c f z := by
  simp only [matterCovDerivIm, derivAlongImag_smul β f z hβ hf, map_smul, smul_add]; abel
lemma scaledChiralOperator_smul (m : WarpedMetric) (c : ℂ → FieldSpace) (β : ℂ → ℝ) (f : ℂ → MatterSpace) (z : ℂ) (hβ : DifferentiableAt ℝ β z)
    (hf : DifferentiableAt ℝ f z) : scaledChiralOperator m c (fun x => β x • f x) z =
      β z • scaledChiralOperator m c f z + (derivAlongReal β z • f z - derivAlongImag β z • imaginaryUnitAction 1 (f z)) := by
  simp only [scaledChiralOperator, matterCovDerivRe_smul m c β f z hβ hf, matterCovDerivIm_smul m c β f z hβ hf, map_smul, map_add]
  module

lemma selfDualTensor_ext {x y : SelfDualTensor GaugeAlgebra} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  refine PiLp.ext fun i => ?_
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

def principalSymbol (a b : ℝ) (w : FieldSpace) : DeformationTarget := WithLp.toLp 2 (WithLp.toLp 2 (-(a • w.fst 0 + b • w.fst 2),
  WithLp.toLp 2 ![a • w.fst 1 + b • w.fst 3, a • w.fst 2 - b • w.fst 0, a • w.fst 3 - b • w.fst 1]),
  a • w.snd - b • imaginaryUnitAction 1 w.snd)

lemma infinitesimalActionDual_smul_right (Φ x : MatterSpace) (r : ℝ) : bifundamentalDoubletFirstRep.infinitesimalActionDual Φ (r • x) = r • bifundamentalDoubletFirstRep.infinitesimalActionDual Φ x := by
  ext α; simp [QuaternionicRepresentation.infinitesimalActionDual, real_inner_smul_right]
lemma scaledMomentMap_smul_right (t : GaugeFactor 2 2 → ℝ) (Φ x : MatterSpace) (r : ℝ) : bifundamentalDoubletFirstRep.scaledMomentMap t Φ (r • x) = r • bifundamentalDoubletFirstRep.scaledMomentMap t Φ x := by
  ext a; simp [QuaternionicRepresentation.scaledMomentMap, map_smul]
lemma deformationMassPart_smul (t : GaugeFactor 2 2 → ℝ) (Φ : MatterSpace) (r : ℝ) (w : FieldSpace) : deformationMassPart t Φ (r • w) = r • deformationMassPart t Φ w := by
  apply withLp_prod_ext
  · apply withLp_prod_ext
    · simp [deformationMassPart, infinitesimalActionDual_smul_right, smul_comm r]
    · simp [deformationMassPart, scaledMomentMap_smul_right, smul_comm r]
  · simp [deformationMassPart, Finset.smul_sum, map_smul]

section
variable {v : ℂ → FieldSpace} {β : ℂ → ℝ} {z : ℂ} (hv : DifferentiableAt ℝ v z) (hβ : DifferentiableAt ℝ β z)
include hv hβ
lemma adjointCovDerivRe_smul_fst (m : WarpedMetric) (c : ℂ → FieldSpace) (i : Fin 4) : adjointCovDerivRe m c (fun x => β x • (v x).fst i) z =
    derivAlongReal β z • (v z).fst i + β z • adjointCovDerivRe m c (fun x => (v x).fst i) z :=
  adjointCovDerivRe_smul m c β (fun x => (v x).fst i) z hβ (differentiableAt_fst_apply hv i)
lemma adjointCovDerivIm_smul_fst (m : WarpedMetric) (c : ℂ → FieldSpace) (i : Fin 4) : adjointCovDerivIm m c (fun x => β x • (v x).fst i) z =
    derivAlongImag β z • (v z).fst i + β z • adjointCovDerivIm m c (fun x => (v x).fst i) z :=
  adjointCovDerivIm_smul m c β (fun x => (v x).fst i) z hβ (differentiableAt_fst_apply hv i)
lemma scaledChiralOperator_smul_snd (m : WarpedMetric) (c : ℂ → FieldSpace) : scaledChiralOperator m c (fun x => β x • (v x).snd) z =
    β z • scaledChiralOperator m c (fun x => (v x).snd) z + (derivAlongReal β z • (v z).snd - derivAlongImag β z • imaginaryUnitAction 1 ((v z).snd)) :=
  scaledChiralOperator_smul m c β (fun x => (v x).snd) z hβ (differentiableAt_snd_of_differentiableAt hv)
end

theorem deformationFirstOrderPart_smul (hL : LinearizationCoordFormulas) (hS : hyperbolicPlaneProductMetric.IsSmoothPositiveOn Set.univ) (t : GaugeFactor 2 2 → ℝ) (v : ℂ → FieldSpace) (β : ℂ → ℝ)
    (z : ℂ) (hc : DifferentiableAt ℝ hyperbolicProductSeed z) (hv : DifferentiableAt ℝ v z) (hβ : DifferentiableAt ℝ β z) :
    deformationFirstOrderPart hyperbolicPlaneProductMetric hyperbolicProductSeed (fun x => β x • v x) z = β z • deformationFirstOrderPart hyperbolicPlaneProductMetric hyperbolicProductSeed v z + principalSymbol (derivAlongReal β z) (derivAlongImag β z) (v z) := by
  have hu : DifferentiableAt ℝ (fun x => β x • v x) z := hβ.smul hv
  obtain ⟨-, -, u1, u2, u3, u4, u5, -⟩ := hL hyperbolicPlaneProductMetric Set.univ hS t hyperbolicProductSeed (fun x => β x • v x) z trivial hc hu
  obtain ⟨-, -, w₁, w₂, hv₃, w₄, hv₅, -⟩ := hL hyperbolicPlaneProductMetric Set.univ hS t hyperbolicProductSeed v z trivial hc hv
  simp only [logConformalFactor_hyperbolicPlaneProductMetric, mul_zero, Real.exp_zero, one_smul, potentialRe_hyperbolicPlaneProductMetric, potentialIm_hyperbolicPlaneProductMetric, firstFiberPotential_eq, secondFiberPotential_eq, spinorField_eq, WithLp.smul_fst,
    WithLp.smul_snd, PiLp.smul_apply] at u1 u2 u3 u4 u5 w₁ w₂ hv₃ w₄ hv₅
  simp only [adjointCovDerivRe_smul_fst hv hβ, adjointCovDerivIm_smul_fst hv hβ, scaledChiralOperator_smul_snd hv hβ, map_smul] at u1 u2 u3 u4 u5
  apply withLp_prod_ext
  · apply withLp_prod_ext
    · rw [WithLp.add_fst, WithLp.add_fst, WithLp.smul_fst, WithLp.smul_fst, u1, w₁]
      simp only [principalSymbol, WithLp.toLp_fst, WithLp.toLp_snd]
      module
    · apply selfDualTensor_ext
      · rw [WithLp.add_fst, WithLp.smul_fst, WithLp.add_snd, WithLp.smul_snd, PiLp.add_apply,
          PiLp.smul_apply, u3, hv₃]
        simp only [principalSymbol, WithLp.toLp_fst, WithLp.toLp_snd, PiLp.toLp_apply, Matrix.cons_val_zero]
        module
      · rw [WithLp.add_fst, WithLp.smul_fst, WithLp.add_snd, WithLp.smul_snd, PiLp.add_apply,
          PiLp.smul_apply, u2, w₂]
        simp only [principalSymbol, WithLp.toLp_fst, WithLp.toLp_snd, PiLp.toLp_apply, Matrix.cons_val_one,
          Matrix.cons_val_zero]
        module
      · rw [WithLp.add_fst, WithLp.smul_fst, WithLp.add_snd, WithLp.smul_snd, PiLp.add_apply,
          PiLp.smul_apply, u4, w₄]
        simp only [principalSymbol, WithLp.toLp_fst, WithLp.toLp_snd, PiLp.toLp_apply, Matrix.cons_val_two,
          Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.tail_cons, Matrix.head_cons]
        module
  · rw [WithLp.add_snd, WithLp.smul_snd, u5, hv₅]
    simp only [principalSymbol, WithLp.toLp_fst, WithLp.toLp_snd]

lemma norm_smul_add_smul_sq_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (a b W : ℝ) (X Y : E)
    (hX : ‖X‖ ≤ W) (hY : ‖Y‖ ≤ W) : ‖a • X + b • Y‖ ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) * W ^ 2 := by
  have h1 : ‖a • X + b • Y‖ ≤ (|a| + |b|) * W := by
    calc ‖a • X + b • Y‖ ≤ ‖a • X‖ + ‖b • Y‖ := norm_add_le _ _
      _ = |a| * ‖X‖ + |b| * ‖Y‖ := by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ |a| * W + |b| * W := by gcongr
      _ = (|a| + |b|) * W := by ring
  have h0 : 0 ≤ ‖a • X + b • Y‖ := norm_nonneg _
  have h2 : ‖a • X + b • Y‖ ^ 2 ≤ ((|a| + |b|) * W) ^ 2 := pow_le_pow_left₀ h0 h1 2
  have h3 : (|a| + |b|) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
    have := sq_nonneg (|a| - |b|); rw [← sq_abs a, ← sq_abs b]; nlinarith
  have hW : 0 ≤ W ^ 2 := sq_nonneg W
  calc ‖a • X + b • Y‖ ^ 2 ≤ ((|a| + |b|) * W) ^ 2 := h2
    _ = (|a| + |b|) ^ 2 * W ^ 2 := by ring
    _ ≤ 2 * (a ^ 2 + b ^ 2) * W ^ 2 := by gcongr
lemma norm_smul_sub_smul_sq_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (a b W : ℝ) (X Y : E)
    (hX : ‖X‖ ≤ W) (hY : ‖Y‖ ≤ W) : ‖a • X - b • Y‖ ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) * W ^ 2 := by
  have := norm_smul_add_smul_sq_le a (-b) W X Y hX hY
  rw [neg_smul, ← sub_eq_add_neg, neg_sq] at this; exact this

def symbolBoundConstant : ℝ := 10 * (1 + ‖imaginaryUnitAction 1‖) ^ 2

lemma norm_principalSymbol_sq_le (a b : ℝ) (w : FieldSpace) : ‖principalSymbol a b w‖ ^ 2 ≤ symbolBoundConstant * (a ^ 2 + b ^ 2) * ‖w‖ ^ 2 := by
  set M : ℝ := 1 + ‖imaginaryUnitAction 1‖
  have hM : 1 ≤ M := by simp [M]
  have hw : 0 ≤ ‖w‖ := norm_nonneg _
  have hMw : ‖w‖ ≤ M * ‖w‖ := by nlinarith
  have hA : ∀ i, ‖w.fst i‖ ≤ M * ‖w‖ := fun i =>
    ((PiLp.norm_apply_le _ i).trans (WithLp.norm_fst_le (x := w))).trans hMw
  have hp : ‖w.snd‖ ≤ M * ‖w‖ := (WithLp.norm_snd_le (x := w)).trans hMw
  have hq : ‖imaginaryUnitAction 1 w.snd‖ ≤ M * ‖w‖ := by
    calc ‖imaginaryUnitAction 1 w.snd‖ ≤ ‖imaginaryUnitAction 1‖ * ‖w.snd‖ := (imaginaryUnitAction 1).le_opNorm _
      _ ≤ ‖imaginaryUnitAction 1‖ * ‖w‖ := by gcongr; exact WithLp.norm_snd_le (x := w)
      _ ≤ M * ‖w‖ := by gcongr; simp [M]
  have e : ‖principalSymbol a b w‖ ^ 2 = ‖a • w.fst 0 + b • w.fst 2‖ ^ 2 + (‖a • w.fst 1 + b • w.fst 3‖ ^ 2 +
      ‖a • w.fst 2 - b • w.fst 0‖ ^ 2 + ‖a • w.fst 3 - b • w.fst 1‖ ^ 2) + ‖a • w.snd - b • imaginaryUnitAction 1 w.snd‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2 _ (principalSymbol a b w).fst.snd, Fin.sum_univ_three]
    simp [principalSymbol, norm_neg]
    rw [← norm_neg]; congr 1; abel
  have k : symbolBoundConstant * (a ^ 2 + b ^ 2) * ‖w‖ ^ 2 = 5 * (2 * (a ^ 2 + b ^ 2) * (M * ‖w‖) ^ 2) := by
    simp only [symbolBoundConstant, M]; ring
  rw [e, k]
  have := norm_smul_add_smul_sq_le a b _ _ _ (hA 0) (hA 2)
  have := norm_smul_add_smul_sq_le a b _ _ _ (hA 1) (hA 3)
  have := norm_smul_sub_smul_sq_le a b _ _ _ (hA 2) (hA 0)
  have := norm_smul_sub_smul_sq_le a b _ _ _ (hA 3) (hA 1)
  have := norm_smul_sub_smul_sq_le a b _ _ _ hp hq
  linarith

lemma norm_sq_deformationTarget_toLp (g : GaugeAlgebra) (l : EquationSpace) :
    ‖(WithLp.toLp 2 (WithLp.toLp 2 (g, l.fst), l.snd) : DeformationTarget)‖ ^ 2 = ‖l‖ ^ 2 + ‖g‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2 l]
  simp; ring

theorem norm_sq_linearized_add_gaugeFixing_smul_le (hL : LinearizationCoordFormulas) (hS : hyperbolicPlaneProductMetric.IsSmoothPositiveOn Set.univ) (t : GaugeFactor 2 2 → ℝ) (v : ℂ → FieldSpace) (β : ℂ → ℝ)
    (z : ℂ) (hc : DifferentiableAt ℝ hyperbolicProductSeed z) (hv : DifferentiableAt ℝ v z) (hβ : DifferentiableAt ℝ β z)
    (h0 : linearizedEquations t hyperbolicPlaneProductMetric hyperbolicProductSeed v z = 0) (hg : gaugeFixingCondition t hyperbolicPlaneProductMetric hyperbolicProductSeed v z = 0) :
    ‖linearizedEquations t hyperbolicPlaneProductMetric hyperbolicProductSeed (fun x => β x • v x) z‖ ^ 2 + ‖gaugeFixingCondition t hyperbolicPlaneProductMetric hyperbolicProductSeed (fun x => β x • v x) z‖ ^ 2 ≤
      symbolBoundConstant * (derivAlongReal β z ^ 2 + derivAlongImag β z ^ 2) * ‖v z‖ ^ 2 := by
  have hu : DifferentiableAt ℝ (fun x => β x • v x) z := hβ.smul hv
  obtain ⟨-, pu, -⟩ := hL hyperbolicPlaneProductMetric Set.univ hS t hyperbolicProductSeed (fun x => β x • v x) z trivial hc hu
  obtain ⟨-, pv, -⟩ := hL hyperbolicPlaneProductMetric Set.univ hS t hyperbolicProductSeed v z trivial hc hv
  rw [h0, hg] at pv
  have z0 : deformationFirstOrderPart hyperbolicPlaneProductMetric hyperbolicProductSeed v z + deformationMassPart t (spinorField hyperbolicProductSeed z) (v z) = 0 := by rw [← pv]; rfl
  have e : deformationFirstOrderPart hyperbolicPlaneProductMetric hyperbolicProductSeed (fun x => β x • v x) z + deformationMassPart t (spinorField hyperbolicProductSeed z) (β z • v z) = principalSymbol (derivAlongReal β z) (derivAlongImag β z) (v z) := by
    rw [deformationFirstOrderPart_smul hL hS t v β z hc hv hβ, deformationMassPart_smul]
    calc β z • deformationFirstOrderPart hyperbolicPlaneProductMetric hyperbolicProductSeed v z + principalSymbol (derivAlongReal β z) (derivAlongImag β z) (v z) + β z • deformationMassPart t (spinorField hyperbolicProductSeed z) (v z)
        = β z • (deformationFirstOrderPart hyperbolicPlaneProductMetric hyperbolicProductSeed v z + deformationMassPart t (spinorField hyperbolicProductSeed z) (v z)) + principalSymbol (derivAlongReal β z) (derivAlongImag β z) (v z) := by module
      _ = _ := by rw [z0, smul_zero, zero_add]
  rw [e] at pu
  rw [← norm_sq_deformationTarget_toLp, pu]
  exact norm_principalSymbol_sq_le _ _ _

end AnnularCutoffEstimates
end MonopoleEquations
