import MonopoleEquations.BubblingCompactness.ScaleWeightedJetBounds
open scoped ContDiff Topology RealInnerProductSpace
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace FieldStrengthDivergence

section
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {e : Frame} {Γ : Connection W}
  {x : RealFourSpace}

theorem differentiableAt_of_contDiffOn_of_isOpen {U : Set RealFourSpace} (hU : IsOpen U) {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {f : RealFourSpace → A} (hf : ContDiffOn ℝ ∞ f U) (hx : x ∈ U) : DifferentiableAt ℝ f x :=
  (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)

theorem covariantDerivAlong_congr (i : Fin 4) {f g : RealFourSpace → W} (h : f =ᶠ[𝓝 x] g) :
    covariantDerivAlong e Γ i f x = covariantDerivAlong e Γ i g x := by
  simp only [covariantDerivAlong, Frame.directionalDeriv, h.fderiv_eq, h.eq_of_nhds]

theorem covariantDerivAlong_add (i : Fin 4) {f g : RealFourSpace → W} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    covariantDerivAlong e Γ i (fun y => f y + g y) x = covariantDerivAlong e Γ i f x + covariantDerivAlong e Γ i g x := by
  simp only [covariantDerivAlong, Frame.directionalDeriv, fderiv_fun_add hf hg, ContinuousLinearMap.add_apply, map_add]
  abel

theorem covariantDerivAlong_sub (i : Fin 4) {f g : RealFourSpace → W} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    covariantDerivAlong e Γ i (fun y => f y - g y) x = covariantDerivAlong e Γ i f x - covariantDerivAlong e Γ i g x := by
  simp only [covariantDerivAlong, Frame.directionalDeriv, fderiv_fun_sub hf hg, ContinuousLinearMap.sub_apply, map_sub]
  abel

theorem covariantDerivAlong_neg (i : Fin 4) (f : RealFourSpace → W) :
    covariantDerivAlong e Γ i (fun y => -f y) x = -covariantDerivAlong e Γ i f x := by
  simp only [covariantDerivAlong, Frame.directionalDeriv, fderiv_fun_neg, ContinuousLinearMap.neg_apply, map_neg]
  abel

theorem covariantDerivAlong_sum (i : Fin 4) {κ : Type} (S : Finset κ) (f : κ → RealFourSpace → W)
    (hf : ∀ a ∈ S, DifferentiableAt ℝ (f a) x) :
    covariantDerivAlong e Γ i (fun y => ∑ a ∈ S, f a y) x = ∑ a ∈ S, covariantDerivAlong e Γ i (f a) x := by
  simp only [covariantDerivAlong, Frame.directionalDeriv, fderiv_fun_sum hf, ContinuousLinearMap.sum_apply, map_sum,
    Finset.sum_add_distrib]

theorem covariantDerivAlong_zero (i : Fin 4) : covariantDerivAlong e Γ i (fun _ => (0 : W)) x = 0 := by
  simp [covariantDerivAlong, Frame.directionalDeriv]
end

theorem structureCoeff_swap (e : Frame) (i j k : Fin 4) (x : RealFourSpace) : e.structureCoeff i j k x = -e.structureCoeff j i k x := by
  simp only [Frame.structureCoeff]
  rw [VectorField.lieBracket_swap]
  simp

variable {r s : ℕ}

theorem fieldStrength_apply_swap (hbr : ∀ ξ η : InfinitesimalGaugeAlgebra r s, InfinitesimalGaugeAlgebra.bracket ξ η = -InfinitesimalGaugeAlgebra.bracket η ξ) (e : Frame) (A : GaugePotential r s)
    (x : RealFourSpace) (i j : Fin 4) : fieldStrength e A x i j = -fieldStrength e A x j i := by
  simp only [fieldStrength, PiLp.toLp_apply]
  rw [hbr (A x i) (A x j)]
  have : ∀ k, e.structureCoeff i j k x • A x k = -(e.structureCoeff j i k x • A x k) := fun k => by
    rw [structureCoeff_swap e i j k x, neg_smul]
  simp only [this, Finset.sum_neg_distrib]
  abel

end FieldStrengthDivergence
end MonopoleEquations

namespace MonopoleEquations
namespace FieldStrengthDivergence
section
variable {ι W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {F : FramedScaleFamily ι}
  {Γ : ι → Connection W} {s s' : ι → RealFourSpace → W} {w d : ℕ}

theorem hasWeight_congr [Fact HasWeightLinearityRules] (h : F.HasWeight Γ s w d) (h' : ∀ n, EqOn (s' n) (s n) (F.domain n)) :
    F.HasWeight Γ s' w d :=
  ((Fact.out : HasWeightLinearityRules) ι W W F Γ Γ).1 s s' w d h h'

theorem hasWeight_mono [Fact HasWeightLinearityRules] {d' : ℕ} (h : F.HasWeight Γ s w d) (hd : d ≤ d') : F.HasWeight Γ s w d' :=
  ((Fact.out : HasWeightLinearityRules) ι W W F Γ Γ).2.1 s w d d' h hd

theorem hasWeight_cast {w' d' : ℕ} (h : F.HasWeight Γ s w d) (hw : w = w') (hd : d = d') : F.HasWeight Γ s w' d' := by
  subst hw hd; exact h

theorem hasWeight_add [Fact HasWeightLinearityRules] (h : F.HasWeight Γ s w d) (h' : F.HasWeight Γ s' w d) :
    F.HasWeight Γ (fun n x => s n x + s' n x) w d :=
  ((Fact.out : HasWeightLinearityRules) ι W W F Γ Γ).2.2.1 s s' w d h h'

theorem hasWeight_sum [Fact HasWeightLinearityRules] {κ : Type} (S : Finset κ) (f : κ → ι → RealFourSpace → W)
    (hΓ : ∀ n, ContDiffOn ℝ ∞ (Γ n) (F.domain n)) (h : ∀ a ∈ S, F.HasWeight Γ (f a) w d) :
    F.HasWeight Γ (fun n x => ∑ a ∈ S, f a n x) w d :=
  ((Fact.out : HasWeightLinearityRules) ι W W F Γ Γ).2.2.2.1 κ S f w d hΓ h

theorem hasWeight_neg [Fact HasWeightLinearityRules] (h : F.HasWeight Γ s w d) : F.HasWeight Γ (fun n x => -s n x) w d := by
  have := ((Fact.out : HasWeightLinearityRules) ι W W F Γ Γ).2.2.2.2.1 (-ContinuousLinearMap.id ℝ W) s w d h.contDiffOn_connection
    (fun n x i v => by simp) h
  exact hasWeight_congr this (fun n x _ => by simp)

theorem hasWeight_sub [Fact HasWeightLinearityRules] (h : F.HasWeight Γ s w d) (h' : F.HasWeight Γ s' w d) :
    F.HasWeight Γ (fun n x => s n x - s' n x) w d :=
  hasWeight_congr (hasWeight_add h (hasWeight_neg h')) (fun n x _ => by simp [sub_eq_add_neg])

theorem hasWeight_covariantDerivAlong [Fact HasWeightLinearityRules] (h : F.HasWeight Γ s w d) (i : Fin 4) :
    F.HasWeight Γ (fun n => covariantDerivAlong (F.frame n) (Γ n) i (s n)) (w + 1) (d + 1) :=
  ((Fact.out : HasWeightLinearityRules) ι W W F Γ Γ).2.2.2.2.2 s w d i h

theorem hasWeight_smul [Fact HasWeightBilinearRule] [Fact HasWeightLinearityRules] {c : ι → RealFourSpace → ℝ} {w₁ w₂ : ℕ}
    (hc : F.HasWeight (fun _ => (0 : Connection ℝ)) c w₁ d) (h : F.HasWeight Γ s w₂ d) :
    F.HasWeight Γ (fun n x => c n x • s n x) (w₁ + w₂) d := by
  have := (Fact.out : HasWeightBilinearRule) ι ℝ W W F (fun _ => 0) Γ Γ (ContinuousLinearMap.lsmul ℝ ℝ) h.contDiffOn_connection
    (fun n x i u v => by simp) c s w₁ w₂ d hc h
  exact hasWeight_congr this (fun n x _ => by simp)

theorem hasWeight_bilinear [Fact HasWeightBilinearRule] [Fact HasWeightLinearityRules] (B : W →L[ℝ] W →L[ℝ] W)
    (hB : ∀ n x i u v, Γ n x i (B u v) = B (Γ n x i u) v + B u (Γ n x i v)) {w₁ w₂ : ℕ}
    (h : F.HasWeight Γ s w₁ d) (h' : F.HasWeight Γ s' w₂ d) :
    F.HasWeight Γ (fun n x => B (s n x) (s' n x)) (w₁ + w₂) d :=
  (Fact.out : HasWeightBilinearRule) ι W W W F Γ Γ Γ B h.contDiffOn_connection hB s s' w₁ w₂ d h h'
end
end FieldStrengthDivergence
end MonopoleEquations
