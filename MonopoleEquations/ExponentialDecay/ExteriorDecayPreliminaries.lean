import MonopoleEquations.ExponentialDecay.ExteriorUnitaryGaugeDecay
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace ExteriorDecayEstimate
open PlanarFieldEquations

def ofComponents (a : Fin 4 → GaugeAlgebra) (φ : MatterSpace) : FieldSpace := WithLp.toLp 2 (WithLp.toLp 2 a, φ)

theorem fieldSpace_ext {v w : FieldSpace} (h : ∀ i, v.fst i = w.fst i) (h2 : v.snd = w.snd) : v = w := by
  apply WithLp.ofLp_injective 2
  refine Prod.ext ?_ h2
  apply WithLp.ofLp_injective 2
  funext i; exact h i

@[simp] theorem fieldSpace_add_fst (v w : FieldSpace) (i : Fin 4) : (v + w).fst i = v.fst i + w.fst i := rfl
@[simp] theorem fieldSpace_add_snd (v w : FieldSpace) : (v + w).snd = v.snd + w.snd := rfl
@[simp] theorem fieldSpace_smul_fst (r : ℝ) (v : FieldSpace) (i : Fin 4) : (r • v).fst i = r • v.fst i := rfl
@[simp] theorem smul_snd (r : ℝ) (v : FieldSpace) : (r • v).snd = r • v.snd := rfl
@[simp] theorem neg_fst (v : FieldSpace) (i : Fin 4) : (-v).fst i = -v.fst i := rfl
@[simp] theorem neg_snd (v : FieldSpace) : (-v).snd = -v.snd := rfl
@[simp] theorem zero_fst (i : Fin 4) : (0 : FieldSpace).fst i = 0 := rfl
@[simp] theorem zero_snd : (0 : FieldSpace).snd = 0 := rfl
@[simp] theorem ofComponents_fst (a : Fin 4 → GaugeAlgebra) (φ : MatterSpace) (i : Fin 4) : (ofComponents a φ).fst i = a i := rfl
@[simp] theorem ofComponents_snd (a : Fin 4 → GaugeAlgebra) (φ : MatterSpace) : (ofComponents a φ).snd = φ := rfl
theorem fieldSymmetryAction_snd (k : SpinGaugeMonoid 2 2) (v : FieldSpace) : (fieldSymmetryAction k v).snd = bifundamentalDoubletFirstRep.positiveAction k v.snd := rfl

theorem hyperbolicProductSeed_eq_ofComponents (z : ℂ) : hyperbolicProductSeed z = ofComponents ![0, (Real.tanh z.re / 2) • diagonalBasisSum, 0, (Real.tanh z.im / 2) • diagonalBasisSum] basePointSpinor := rfl

def halfDiagonalFieldComponentOne : FieldSpace := ofComponents ![0, (1 / 2 : ℝ) • diagonalBasisSum, 0, 0] 0
def halfDiagonalFieldComponentThree : FieldSpace := ofComponents ![0, 0, 0, (1 / 2 : ℝ) • diagonalBasisSum] 0
def basePointField : FieldSpace := ofComponents 0 basePointSpinor

theorem hyperbolicProductSeed_eq_tanh_smul_add : hyperbolicProductSeed = fun z => (Real.tanh (Complex.reCLM z) • halfDiagonalFieldComponentOne + Real.tanh (Complex.imCLM z) • halfDiagonalFieldComponentThree) + basePointField := by
  funext z
  apply fieldSpace_ext
  · intro i; fin_cases i <;> simp [hyperbolicProductSeed_eq_ofComponents, halfDiagonalFieldComponentOne, halfDiagonalFieldComponentThree, basePointField, smul_smul, div_eq_mul_inv]
  · show basePointSpinor = _
    simp only [fieldSpace_add_snd, smul_snd, halfDiagonalFieldComponentOne, halfDiagonalFieldComponentThree, basePointField, ofComponents_snd]; simp

theorem contDiff_tanh : ContDiff ℝ ∞ Real.tanh := by
  rw [show Real.tanh = fun x => Real.sinh x / Real.cosh x from funext Real.tanh_eq_sinh_div_cosh]
  exact Real.contDiff_sinh.div Real.contDiff_cosh fun x => (Real.cosh_pos x).ne'

theorem contDiff_hyperbolicProductSeed : ContDiff ℝ ∞ hyperbolicProductSeed := by
  rw [hyperbolicProductSeed_eq_tanh_smul_add]
  exact (((contDiff_tanh.comp Complex.reCLM.contDiff).smul contDiff_const).add
    ((contDiff_tanh.comp Complex.imCLM.contDiff).smul contDiff_const)).add contDiff_const

theorem coshWeight_pos (z : ℂ) : 0 < coshWeight z := mul_pos (Real.cosh_pos _) (Real.cosh_pos _)
theorem continuous_coshWeight : Continuous coshWeight :=
  (Real.continuous_cosh.comp Complex.continuous_re).mul (Real.continuous_cosh.comp Complex.continuous_im)
theorem isOpen_openExterior (R : ℝ) : IsOpen (openExterior R) := isOpen_lt continuous_const continuous_norm
theorem isClosed_closedExterior (R : ℝ) : IsClosed (closedExterior R) := isClosed_le continuous_const continuous_norm
theorem closedExterior_subset_openExterior {R r : ℝ} (h : R < r) : closedExterior r ⊆ openExterior R := fun z hz => by
  simp only [openExterior, closedExterior, Set.mem_ofPred_eq] at *; linarith
theorem openExterior_subset_closedExterior {R r : ℝ} (h : r ≤ R) : openExterior R ⊆ closedExterior r := fun z hz => by
  simp only [openExterior, closedExterior, Set.mem_ofPred_eq] at *; linarith
theorem closedExterior_anti {r s : ℝ} (h : r ≤ s) : closedExterior s ⊆ closedExterior r := fun z hz => by
  simp only [closedExterior, Set.mem_ofPred_eq] at *; linarith
theorem openExterior_anti {r s : ℝ} (h : r ≤ s) : openExterior s ⊆ openExterior r := fun z hz => by
  simp only [openExterior, Set.mem_ofPred_eq] at *; linarith

theorem isEquivariant_zero : (0 : BoundedPolynomialMap).IsEquivariant := by
  intro g hg; funext d; ext m; simp [BoundedPolynomialMap.conjugate]
theorem perturbedEquations_zero_eq_fieldEquations (t : GaugeFactor 2 2 → ℝ) (m : WarpedMetric) (c : ℂ → FieldSpace) (z : ℂ) :
    perturbedEquations t m (fun _ => (0 : BoundedPolynomialMap)) c z = fieldEquations t m c z := by simp [perturbedEquations, BoundedPolynomialMap.eval]
theorem iteratedFDerivBoundedOn_zero (j : ℕ) (S : Set ℂ) : IteratedFDerivBoundedOn j 0 (fun _ : ℂ => (0 : BoundedPolynomialMap)) S := by
  intro i _ x _; rw [iteratedFDeriv_fun_zero]; simp

theorem le_mul_exp_of_le_mul_add_one (G : ℝ → ℝ) (a θ B : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hstep : ∀ r ≥ a, G (r + 1) ≤ θ * G r) (hbase : ∀ r ≥ a, G r ≤ B) (hB : 0 ≤ B) :
    ∀ ρ ≥ a, G ρ ≤ B * Real.exp (-Real.log θ * (a + 1)) * Real.exp (-(-Real.log θ * ρ)) := by
  have hind : ∀ n : ℕ, ∀ s ≥ a, G (s + n) ≤ θ ^ n * B := by
    intro n
    induction n with
    | zero => intro s hs; simpa using hbase s hs
    | succ n ih =>
      intro s hs
      have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
      have h1 := hstep (s + n) (by linarith)
      have h2 := ih s hs
      push_cast
      rw [show s + ((n : ℝ) + 1) = s + n + 1 by ring, pow_succ]
      calc G (s + n + 1) ≤ θ * G (s + n) := h1
        _ ≤ θ * (θ ^ n * B) := mul_le_mul_of_nonneg_left h2 hθ0.le
        _ = θ ^ n * θ * B := by ring
  intro ρ hρ
  have hn1 : ((⌊ρ - a⌋₊ : ℕ) : ℝ) ≤ ρ - a := Nat.floor_le (by linarith)
  have hn2 : ρ - a < ((⌊ρ - a⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
  have h := hind ⌊ρ - a⌋₊ (ρ - ⌊ρ - a⌋₊) (by linarith)
  rw [show ρ - (⌊ρ - a⌋₊ : ℝ) + (⌊ρ - a⌋₊ : ℝ) = ρ by ring] at h
  have hpow : θ ^ ⌊ρ - a⌋₊ = Real.exp (Real.log θ * ⌊ρ - a⌋₊) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hθ0]
  have hl : Real.log θ < 0 := Real.log_neg hθ0 hθ1
  have hexp : θ ^ ⌊ρ - a⌋₊ ≤ Real.exp (-Real.log θ * (a + 1)) * Real.exp (-(-Real.log θ * ρ)) := by
    rw [hpow, ← Real.exp_add]; apply Real.exp_le_exp.2; nlinarith
  calc G ρ ≤ θ ^ ⌊ρ - a⌋₊ * B := h
    _ ≤ (Real.exp (-Real.log θ * (a + 1)) * Real.exp (-(-Real.log θ * ρ))) * B :=
        mul_le_mul_of_nonneg_right hexp hB
    _ = _ := by ring

end ExteriorDecayEstimate
end MonopoleEquations
