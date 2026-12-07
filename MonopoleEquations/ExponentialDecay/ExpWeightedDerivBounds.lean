import MonopoleEquations.ExponentialDecay.ExteriorUnitaryGaugeDecay
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
import MonopoleEquations.GaugeRepresentations.ExplicitMomentMaps
open scoped ContDiff Topology Nat
open Set Metric Filter
noncomputable section
namespace MonopoleEquations
namespace LogStripDerivativeBounds
open PlanarFieldEquations

variable {A A' A'' : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup A'] [NormedSpace ℝ A']
  [NormedAddCommGroup A''] [NormedSpace ℝ A'']

lemma natCast_le_top (n : ℕ) : (n : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top

structure ExpWeightedDerivBounds (S : Set ℂ) (a : ℝ) (C : ℕ → ℝ) (f : ℂ → A) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ f S
  const_nonneg : ∀ j, 0 ≤ C j
  iteratedFDerivNorm_le : ∀ j, ∀ w ∈ S, iteratedFDerivNorm j f w ≤ C j * Real.exp (a * w.re)

variable {S : Set ℂ} {a b : ℝ} {C D : ℕ → ℝ}

lemma iteratedFDerivNorm_congr_of_eqOn {f g : ℂ → A} (hS : IsOpen S) (e : EqOn f g S) {w : ℂ} (hw : w ∈ S) (j : ℕ) :
    iteratedFDerivNorm j f w = iteratedFDerivNorm j g w := by
  have he : f =ᶠ[𝓝 w] g := Filter.eventuallyEq_of_mem (hS.mem_nhds hw) e
  simp only [iteratedFDerivNorm]; rw [(he.iteratedFDeriv ℝ j).eq_of_nhds]

lemma ExpWeightedDerivBounds.of_eqOn {f g : ℂ → A} (hS : IsOpen S) (h : ExpWeightedDerivBounds S a C f) (e : EqOn f g S) : ExpWeightedDerivBounds S a C g :=
  ⟨h.contDiffOn.congr (fun x hx => (e hx).symm), h.const_nonneg, fun j w hw => by
    rw [← iteratedFDerivNorm_congr_of_eqOn hS e hw j]; exact h.iteratedFDerivNorm_le j w hw⟩

lemma ExpWeightedDerivBounds.mono_bound {f : ℂ → A} (h : ExpWeightedDerivBounds S a C f) (hC : ∀ j, C j ≤ D j) : ExpWeightedDerivBounds S a D f :=
  ⟨h.contDiffOn, fun j => (h.const_nonneg j).trans (hC j), fun j w hw =>
    (h.iteratedFDerivNorm_le j w hw).trans (mul_le_mul_of_nonneg_right (hC j) (Real.exp_pos _).le)⟩

lemma ExpWeightedDerivBounds.mono_set {f : ℂ → A} {S' : Set ℂ} (h : ExpWeightedDerivBounds S a C f) (hS : S' ⊆ S) : ExpWeightedDerivBounds S' a C f :=
  ⟨h.contDiffOn.mono hS, h.const_nonneg, fun j w hw => h.iteratedFDerivNorm_le j w (hS hw)⟩

lemma ExpWeightedDerivBounds.mono_weight {f : ℂ → A} {a' K : ℝ} (h : ExpWeightedDerivBounds S a C f) (hK : 0 ≤ K)
    (hw : ∀ w ∈ S, Real.exp (a * w.re) ≤ K * Real.exp (a' * w.re)) : ExpWeightedDerivBounds S a' (fun j => K * C j) f :=
  ⟨h.contDiffOn, fun j => mul_nonneg hK (h.const_nonneg j), fun j w hw' => by
    refine (h.iteratedFDerivNorm_le j w hw').trans ?_
    calc C j * Real.exp (a * w.re) ≤ C j * (K * Real.exp (a' * w.re)) :=
          mul_le_mul_of_nonneg_left (hw w hw') (h.const_nonneg j)
      _ = K * C j * Real.exp (a' * w.re) := by ring⟩

lemma ExpWeightedDerivBounds.continuousLinearMap_comp {f : ℂ → A} (hS : IsOpen S) (h : ExpWeightedDerivBounds S a C f) (L : A →L[ℝ] A') :
    ExpWeightedDerivBounds S a (fun j => ‖L‖ * C j) (fun w => L (f w)) := by
  refine ⟨L.contDiff.comp_contDiffOn h.contDiffOn, fun j => mul_nonneg (norm_nonneg _) (h.const_nonneg j), fun j w hw => ?_⟩
  have hfa : ContDiffAt ℝ ∞ f w := h.contDiffOn.contDiffAt (hS.mem_nhds hw)
  have key := L.norm_iteratedFDeriv_comp_left hfa (n := j) (natCast_le_top j)
  calc iteratedFDerivNorm j (fun w => L (f w)) w ≤ ‖L‖ * iteratedFDerivNorm j f w := key
    _ ≤ ‖L‖ * (C j * Real.exp (a * w.re)) := mul_le_mul_of_nonneg_left (h.iteratedFDerivNorm_le j w hw) (norm_nonneg _)
    _ = ‖L‖ * C j * Real.exp (a * w.re) := by ring

lemma ExpWeightedDerivBounds.add {f g : ℂ → A} (hS : IsOpen S) (h : ExpWeightedDerivBounds S a C f) (h' : ExpWeightedDerivBounds S a D g) :
    ExpWeightedDerivBounds S a (fun j => C j + D j) (fun w => f w + g w) := by
  refine ⟨h.contDiffOn.add h'.contDiffOn, fun j => add_nonneg (h.const_nonneg j) (h'.const_nonneg j), fun j w hw => ?_⟩
  have hfa : ContDiffAt ℝ ∞ f w := h.contDiffOn.contDiffAt (hS.mem_nhds hw)
  have hga : ContDiffAt ℝ ∞ g w := h'.contDiffOn.contDiffAt (hS.mem_nhds hw)
  have he : (fun w => f w + g w) = f + g := rfl
  simp only [iteratedFDerivNorm]
  rw [he, iteratedFDeriv_add_apply (hfa.of_le (natCast_le_top j)) (hga.of_le (natCast_le_top j)), add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h.iteratedFDerivNorm_le j w hw) (h'.iteratedFDerivNorm_le j w hw))

lemma ExpWeightedDerivBounds.sub {f g : ℂ → A} (hS : IsOpen S) (h : ExpWeightedDerivBounds S a C f) (h' : ExpWeightedDerivBounds S a D g) :
    ExpWeightedDerivBounds S a (fun j => C j + D j) (fun w => f w - g w) := by
  refine ⟨h.contDiffOn.sub h'.contDiffOn, fun j => add_nonneg (h.const_nonneg j) (h'.const_nonneg j), fun j w hw => ?_⟩
  have hfa : ContDiffAt ℝ ∞ f w := h.contDiffOn.contDiffAt (hS.mem_nhds hw)
  have hga : ContDiffAt ℝ ∞ g w := h'.contDiffOn.contDiffAt (hS.mem_nhds hw)
  have he : (fun w => f w - g w) = f - g := rfl
  simp only [iteratedFDerivNorm]
  rw [he, iteratedFDeriv_sub_apply (hfa.of_le (natCast_le_top j)) (hga.of_le (natCast_le_top j)), add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (h.iteratedFDerivNorm_le j w hw) (h'.iteratedFDerivNorm_le j w hw))

lemma ExpWeightedDerivBounds.bilinear_comp {f : ℂ → A} {g : ℂ → A'} (hS : IsOpen S) (h : ExpWeightedDerivBounds S a C f) (h' : ExpWeightedDerivBounds S b D g)
    (L : A →L[ℝ] A' →L[ℝ] A'') :
    ExpWeightedDerivBounds S (a + b) (fun n => ‖L‖ * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * C i * D (n - i))
      (fun w => L (f w) (g w)) := by
  refine ⟨(L.contDiff.comp_contDiffOn h.contDiffOn).clm_apply h'.contDiffOn, fun n => mul_nonneg (norm_nonneg _)
    (Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (h.const_nonneg i)) (h'.const_nonneg _)),
    fun n w hw => ?_⟩
  have key := L.norm_iteratedFDerivWithin_le_of_bilinear h.contDiffOn h'.contDiffOn hS.uniqueDiffOn hw (n := n) (natCast_le_top n)
  simp only [iteratedFDerivWithin_of_isOpen _ hS hw] at key
  simp only [iteratedFDerivNorm]
  refine key.trans ?_
  calc ‖L‖ * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f w‖ *
        ‖iteratedFDeriv ℝ (n - i) g w‖
      ≤ ‖L‖ * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (C i * Real.exp (a * w.re)) *
        (D (n - i) * Real.exp (b * w.re)) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        refine Finset.sum_le_sum fun i _ => ?_
        have hch : (0 : ℝ) ≤ n.choose i := Nat.cast_nonneg _
        exact mul_le_mul (mul_le_mul_of_nonneg_left (h.iteratedFDerivNorm_le i w hw) hch) (h'.iteratedFDerivNorm_le _ w hw) (norm_nonneg _)
          (mul_nonneg hch (mul_nonneg (h.const_nonneg i) (Real.exp_pos _).le))
    _ = (‖L‖ * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * C i * D (n - i)) *
        Real.exp ((a + b) * w.re) := by
        rw [mul_assoc, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [add_mul, Real.exp_add]; ring

lemma expWeightedDerivBounds_const (x : A) : ExpWeightedDerivBounds S 0 (fun _ => ‖x‖) (fun _ => x) := by
  refine ⟨contDiffOn_const, fun _ => norm_nonneg _, fun j w _ => ?_⟩
  simp only [zero_mul, Real.exp_zero, mul_one, iteratedFDerivNorm]
  rcases j with _ | j
  · simp
  · rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j)]; simp

end LogStripDerivativeBounds
end MonopoleEquations
