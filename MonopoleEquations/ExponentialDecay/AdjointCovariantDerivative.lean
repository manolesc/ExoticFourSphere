import MonopoleEquations.ExponentialDecay.CouplingWeightedInner
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace AdjointMatterCovariantDeriv
open PlanarFieldEquations

def adjointCovariantDeriv (u : ℂ) (A f : ℂ → GaugeAlgebra) (x : ℂ) : GaugeAlgebra := fderiv ℝ f x u + InfinitesimalGaugeAlgebra.bracket (A x) (f x)
def matterCovariantDeriv (u : ℂ) (A : ℂ → GaugeAlgebra) (f : ℂ → MatterSpace) (x : ℂ) : MatterSpace := fderiv ℝ f x u + infinitesimalRepresentation (A x) (f x)

section
variable {U : Set ℂ}
theorem contDiffOn_bracket {f g : ℂ → GaugeAlgebra} (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) :
    ContDiffOn ℝ ∞ (fun z => InfinitesimalGaugeAlgebra.bracket (f z) (g z)) U :=
  (InfinitesimalGaugeAlgebra.bracket.contDiff.comp_contDiffOn hf).clm_apply hg

theorem contDiffOn_adjointCovariantDeriv (ho : IsOpen U) (u : ℂ) {A f : ℂ → GaugeAlgebra} (hA : ContDiffOn ℝ ∞ A U) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (adjointCovariantDeriv u A f) U :=
  (contDiffOn_fderiv_apply hf ho u).add (contDiffOn_bracket hA hf)
end

theorem differentiableAt_couplingWeightedInner (t : GaugeFactor 2 2 → ℝ) {f g : ℂ → GaugeAlgebra} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) : DifferentiableAt ℝ (fun y => couplingWeightedInner t (f y) (g y)) z := by
  have : (fun y => couplingWeightedInner t (f y) (g y)) = fun y => invCouplingInner t (f y) (g y) :=
    funext fun y => (invCouplingInner_apply t _ _).symm
  rw [this]; exact (invCouplingInner t).differentiableAt.comp z hf |>.clm_apply hg

theorem fderiv_couplingWeightedInner_eq_add_bracket (t : GaugeFactor 2 2 → ℝ) {f g : ℂ → GaugeAlgebra} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) (v : ℂ) (B : GaugeAlgebra) :
    fderiv ℝ (fun y => couplingWeightedInner t (f y) (g y)) z v =
      couplingWeightedInner t (fderiv ℝ f z v + InfinitesimalGaugeAlgebra.bracket B (f z)) (g z) + couplingWeightedInner t (f z) (fderiv ℝ g z v + InfinitesimalGaugeAlgebra.bracket B (g z)) := by
  have : (fun y => couplingWeightedInner t (f y) (g y)) = fun y => invCouplingInner t (f y) (g y) :=
    funext fun y => (invCouplingInner_apply t _ _).symm
  rw [this, fderiv_bilinear_apply (invCouplingInner t) hf hg v]
  simp only [invCouplingInner_apply]
  rw [couplingWeightedInner_add_left, couplingWeightedInner_add_right, couplingWeightedInner_bracket_left]; ring

theorem adjointCovariantDeriv_congr {U : Set ℂ} (ho : IsOpen U) {z : ℂ} (hz : z ∈ U) (u : ℂ) (A : ℂ → GaugeAlgebra) {f g : ℂ → GaugeAlgebra}
    (h : ∀ x ∈ U, f x = g x) : adjointCovariantDeriv u A f z = adjointCovariantDeriv u A g z := by
  simp only [adjointCovariantDeriv, fderiv_apply_congr_of_eqOn ho hz h u, h z hz]

theorem adjointCovariantDeriv_sub {z : ℂ} (u : ℂ) (A : ℂ → GaugeAlgebra) {f g : ℂ → GaugeAlgebra} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) : adjointCovariantDeriv u A (fun x => f x - g x) z = adjointCovariantDeriv u A f z - adjointCovariantDeriv u A g z := by
  simp only [adjointCovariantDeriv, fderiv_sub_apply hf hg, map_sub]; abel

theorem adjointCovariantDeriv_neg_section {z : ℂ} (u : ℂ) (A : ℂ → GaugeAlgebra) (f : ℂ → GaugeAlgebra) :
    adjointCovariantDeriv u A (fun x => -f x) z = -adjointCovariantDeriv u A f z := by
  simp only [adjointCovariantDeriv, fderiv_neg_apply, map_neg]; abel

theorem adjointCovariantDeriv_neg_direction {z : ℂ} (u : ℂ) (A : ℂ → GaugeAlgebra) (f : ℂ → GaugeAlgebra) :
    adjointCovariantDeriv (-u) (fun x => -A x) f z = -adjointCovariantDeriv u A f z := by
  simp only [adjointCovariantDeriv, map_neg, ContinuousLinearMap.neg_apply]; abel

theorem matterCovariantDeriv_neg_direction {z : ℂ} (u : ℂ) (A : ℂ → GaugeAlgebra) (f : ℂ → MatterSpace) :
    matterCovariantDeriv (-u) (fun x => -A x) f z = -matterCovariantDeriv u A f z := by
  simp only [matterCovariantDeriv, map_neg, ContinuousLinearMap.neg_apply]; abel

theorem adjointCovariantDeriv_real_smul {z : ℂ} (u : ℂ) (A : ℂ → GaugeAlgebra) {p : ℂ → ℝ} {h : ℂ → GaugeAlgebra} (hp : DifferentiableAt ℝ p z)
    (hh : DifferentiableAt ℝ h z) (hp0 : p z ≠ 0) :
    adjointCovariantDeriv u A (fun x => p x • h x) z = p z • (adjointCovariantDeriv u A h z + fderiv ℝ (fun x => Real.log (p x)) z u • h z) := by
  simp only [adjointCovariantDeriv, fderiv_smul_apply hp hh, fderiv_log_apply hp hp0, map_smul, smul_add, smul_smul]
  rw [mul_div_cancel₀ _ hp0]; abel

theorem fderiv_mul_fderiv_couplingWeightedInner_self (t : GaugeFactor 2 2 → ℝ) {U : Set ℂ} (ho : IsOpen U) {z : ℂ} (hz : z ∈ U) (u : ℂ) {N : ℂ → ℝ}
    {A a : ℂ → GaugeAlgebra} (hN : ContDiffOn ℝ ∞ N U) (hA : ContDiffOn ℝ ∞ A U) (ha : ContDiffOn ℝ ∞ a U) :
    fderiv ℝ (fun x => N x * fderiv ℝ (fun y => couplingWeightedInner t (a y) (a y)) x u) z u =
      2 * (N z * couplingWeightedInner t (adjointCovariantDeriv u A a z) (adjointCovariantDeriv u A a z)) +
        2 * couplingWeightedInner t (a z) (adjointCovariantDeriv u A (fun x => N x • adjointCovariantDeriv u A a x) z) := by
  have hG : ContDiffOn ℝ ∞ (fun x => N x • adjointCovariantDeriv u A a x) U := hN.smul (contDiffOn_adjointCovariantDeriv ho u hA ha)
  have e1 : ∀ x ∈ U, N x * fderiv ℝ (fun y => couplingWeightedInner t (a y) (a y)) x u =
      2 * couplingWeightedInner t (a x) (N x • adjointCovariantDeriv u A a x) := by
    intro x hx
    have hax := differentiableAt_of_contDiffOn_of_isOpen ha ho hx
    rw [fderiv_couplingWeightedInner_eq_add_bracket t hax hax u (A x)]
    simp only [adjointCovariantDeriv, couplingWeightedInner_smul_right]
    rw [couplingWeightedInner_comm t _ (a x)]; ring
  rw [fderiv_apply_congr_of_eqOn ho hz e1, fderiv_const_mul_apply (differentiableAt_couplingWeightedInner t (differentiableAt_of_contDiffOn_of_isOpen ha ho hz) (differentiableAt_of_contDiffOn_of_isOpen hG ho hz)) 2,
    fderiv_couplingWeightedInner_eq_add_bracket t (differentiableAt_of_contDiffOn_of_isOpen ha ho hz) (differentiableAt_of_contDiffOn_of_isOpen hG ho hz) u (A z), couplingWeightedInner_smul_right]
  simp only [adjointCovariantDeriv]; ring

theorem adjointCovariantDeriv_comm {U : Set ℂ} (ho : IsOpen U) {z : ℂ} (hz : z ∈ U) (u₁ u₂ : ℂ) {A₁ A₂ b : ℂ → GaugeAlgebra}
    (hA₁ : ContDiffOn ℝ ∞ A₁ U) (hA₂ : ContDiffOn ℝ ∞ A₂ U) (hb : ContDiffOn ℝ ∞ b U) :
    adjointCovariantDeriv u₁ A₁ (adjointCovariantDeriv u₂ A₂ b) z - adjointCovariantDeriv u₂ A₂ (adjointCovariantDeriv u₁ A₁ b) z =
      InfinitesimalGaugeAlgebra.bracket (fderiv ℝ A₂ z u₁ - fderiv ℝ A₁ z u₂ + InfinitesimalGaugeAlgebra.bracket (A₁ z) (A₂ z)) (b z) := by
  have hbz := differentiableAt_of_contDiffOn_of_isOpen hb ho hz
  have h1 := differentiableAt_of_contDiffOn_of_isOpen (contDiffOn_fderiv_apply hb ho u₂) ho hz
  have h2 := differentiableAt_of_contDiffOn_of_isOpen (contDiffOn_fderiv_apply hb ho u₁) ho hz
  have e1 : fderiv ℝ (adjointCovariantDeriv u₂ A₂ b) z u₁ = fderiv ℝ (fun y => fderiv ℝ b y u₂) z u₁ +
      (InfinitesimalGaugeAlgebra.bracket (fderiv ℝ A₂ z u₁) (b z) + InfinitesimalGaugeAlgebra.bracket (A₂ z) (fderiv ℝ b z u₁)) := by
    show fderiv ℝ (fun x => fderiv ℝ b x u₂ + InfinitesimalGaugeAlgebra.bracket (A₂ x) (b x)) z u₁ = _
    rw [fderiv_add_apply h1 (by exact (InfinitesimalGaugeAlgebra.bracket.differentiableAt.comp z (differentiableAt_of_contDiffOn_of_isOpen hA₂ ho hz)).clm_apply hbz),
      fderiv_bilinear_apply InfinitesimalGaugeAlgebra.bracket (differentiableAt_of_contDiffOn_of_isOpen hA₂ ho hz) hbz]
  have e2 : fderiv ℝ (adjointCovariantDeriv u₁ A₁ b) z u₂ = fderiv ℝ (fun y => fderiv ℝ b y u₁) z u₂ +
      (InfinitesimalGaugeAlgebra.bracket (fderiv ℝ A₁ z u₂) (b z) + InfinitesimalGaugeAlgebra.bracket (A₁ z) (fderiv ℝ b z u₂)) := by
    show fderiv ℝ (fun x => fderiv ℝ b x u₁ + InfinitesimalGaugeAlgebra.bracket (A₁ x) (b x)) z u₂ = _
    rw [fderiv_add_apply h2 (by exact (InfinitesimalGaugeAlgebra.bracket.differentiableAt.comp z (differentiableAt_of_contDiffOn_of_isOpen hA₁ ho hz)).clm_apply hbz),
      fderiv_bilinear_apply InfinitesimalGaugeAlgebra.bracket (differentiableAt_of_contDiffOn_of_isOpen hA₁ ho hz) hbz]
  have hs := fderiv_fderiv_apply_comm hb ho hz u₁ u₂
  simp only [adjointCovariantDeriv] at e1 e2 ⊢
  rw [e1, e2, hs]
  simp only [map_add, map_sub, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, InfinitesimalGaugeAlgebra.bracket_bracket,
    ContinuousLinearMap.mul_apply]
  abel

end AdjointMatterCovariantDeriv
end MonopoleEquations
