import MonopoleEquations.WeightedAnalysis.GenericPerturbations
import MonopoleEquations.WeightedAnalysis.WeightedScaleEstimates
import MonopoleEquations.WeightedAnalysis.ModelCoefficientProperties
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
open WeightedPuncturedPlane
namespace GaugeRayLimit

section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

theorem scaledJetNormSq_nonneg (k : ℕ) (f : ℂ → A) (z : ℂ) : 0 ≤ scaledJetNormSq k f z := by
  unfold scaledJetNormSq; positivity

theorem scaledJetNormSq_mono {k k' : ℕ} (h : k ≤ k') (f : ℂ → A) (z : ℂ) : scaledJetNormSq k f z ≤ scaledJetNormSq k' f z := by
  unfold scaledJetNormSq
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi; simp only [Finset.mem_range] at *; omega
  · intros; positivity

theorem scaledJetNormSq_zero_eq_norm_sq (f : ℂ → A) (z : ℂ) : scaledJetNormSq 0 f z = ‖f z‖ ^ 2 := by
  simp [scaledJetNormSq]

theorem scaledJetNormSq_zero_fun (k : ℕ) (z : ℂ) : scaledJetNormSq k (0 : ℂ → A) z = 0 := by
  simp [scaledJetNormSq]

theorem exists_bound_scaledJetNormSq_of_isScaledDerivBounded_zero {c : ℂ → A} (hc : IsScaledDerivBounded 0 c) (k : ℕ) : ∃ M, 0 ≤ M ∧ ∀ z ∈ originComplement, scaledJetNormSq k c z ≤ M := by
  obtain ⟨C, hC⟩ := hc.scaledJetNormSq_le k
  exact ⟨|C|, abs_nonneg _, fun z hz => by
    have := hC z hz
    simp only [mul_zero, Real.rpow_zero, mul_one] at this
    exact this.trans (le_abs_self C)⟩

theorem isOpen_puncturedBall (δ : ℝ) : IsOpen {w : ℂ | w ≠ 0 ∧ ‖w‖ < δ} :=
  (isOpen_compl_singleton).inter (isOpen_lt continuous_norm continuous_const)

theorem puncturedBall_mem_nhds {δ : ℝ} {z : ℂ} (hz : z ≠ 0) (hδ : ‖z‖ < δ) : {w : ℂ | w ≠ 0 ∧ ‖w‖ < δ} ∈ 𝓝 z :=
  (isOpen_puncturedBall δ).mem_nhds ⟨hz, hδ⟩
end

section
variable [Fact ScaledJetCalculus]
variable {A A' A'' : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup A'] [NormedSpace ℝ A']
  [NormedAddCommGroup A''] [NormedSpace ℝ A'']

theorem continuousOn_scaledJetNormSq (k : ℕ) {f : ℂ → A} (hf : ContDiffOn ℝ ∞ f originComplement) : ContinuousOn (scaledJetNormSq k f) originComplement :=
  (((Fact.out : ScaledJetCalculus) A A A k).1 f hf).1

theorem scaledJetNormSq_congr (k : ℕ) {f g : ℂ → A} {z : ℂ} (h : f =ᶠ[𝓝 z] g) : scaledJetNormSq k f z = scaledJetNormSq k g z :=
  ((Fact.out : ScaledJetCalculus) A A A k).2.1 f g z h

theorem scaledJetNormSq_bilinear_le (k : ℕ) (L : A →L[ℝ] A' →L[ℝ] A'') : ∃ C, ∀ (f : ℂ → A) (g : ℂ → A'),
    ContDiffOn ℝ ∞ f originComplement → ContDiffOn ℝ ∞ g originComplement →
    ∀ z ∈ originComplement, scaledJetNormSq k (fun w => L (f w) (g w)) z ≤ C * ∑ i ∈ Finset.range (k + 1), scaledJetNormSq i f z * scaledJetNormSq (k - i) g z :=
  ((Fact.out : ScaledJetCalculus) A A' A'' k).2.2.2.1 L

theorem scaledJetNormSq_clm_apply_le (k : ℕ) (L : A →L[ℝ] A') {f : ℂ → A} (hf : ContDiffOn ℝ ∞ f originComplement) {z : ℂ} (hz : z ∈ originComplement) :
    scaledJetNormSq k (fun w => L (f w)) z ≤ ‖L‖ ^ 2 * scaledJetNormSq k f z :=
  ((Fact.out : ScaledJetCalculus) A A' A' k).2.2.2.2.1 L f hf z hz

theorem scaledJetNormSq_succ_le (k : ℕ) : ∃ C, ∀ f : ℂ → A, ContDiffOn ℝ ∞ f originComplement → ∀ z ∈ originComplement,
    scaledJetNormSq (k + 1) f z ≤ C * (‖f z‖ ^ 2 + ∑ i, scaledJetNormSq k (fun w => lengthScale w • fderiv ℝ f w (coordDirection i)) z) := by
  obtain ⟨C, hC⟩ := ((Fact.out : ScaledJetCalculus) A A A k).2.2.2.2.2.1
  exact ⟨C, fun f hf z hz => (hC f hf z hz).2.2⟩

theorem scaledJetNormSq_weight_smul_comparable (k : ℕ) {m : ℂ → ℝ} (hm : IsWeight m) : ∃ C, ∀ f : ℂ → A, ContDiffOn ℝ ∞ f originComplement → ∀ z ∈ originComplement,
    scaledJetNormSq k (fun w => m w • f w) z ≤ C * m z ^ 2 * scaledJetNormSq k f z ∧ m z ^ 2 * scaledJetNormSq k f z ≤ C * scaledJetNormSq k (fun w => m w • f w) z :=
  ((Fact.out : ScaledJetCalculus) A A A k).2.2.2.2.2.2 m hm

theorem scaledJetNormSq_bilinear_le_of_bounds (k : ℕ) (L : A →L[ℝ] A' →L[ℝ] A'') {f : ℂ → A} {g : ℂ → A'} (hf : ContDiffOn ℝ ∞ f originComplement)
    (hg : ContDiffOn ℝ ∞ g originComplement) {S : Set ℂ} (hS : S ⊆ originComplement) {M : ℝ} (hM : ∀ z ∈ S, scaledJetNormSq k f z ≤ M)
    (β : ℂ → ℝ) {B : ℝ} (hB : ∀ z ∈ S, scaledJetNormSq k g z ≤ B * β z) :
    ∃ C, ∀ z ∈ S, scaledJetNormSq k (fun w => L (f w) (g w)) z ≤ C * (M * (B * β z)) := by
  obtain ⟨C, hC⟩ := scaledJetNormSq_bilinear_le k L
  refine ⟨|C| * (k + 1), fun z hz => ?_⟩
  have h1 := hC f g hf hg z (hS hz)
  have hsum : ∑ i ∈ Finset.range (k + 1), scaledJetNormSq i f z * scaledJetNormSq (k - i) g z ≤ (k + 1) * (M * (B * β z)) := by
    calc ∑ i ∈ Finset.range (k + 1), scaledJetNormSq i f z * scaledJetNormSq (k - i) g z
        ≤ ∑ i ∈ Finset.range (k + 1), M * (B * β z) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi' : i ≤ k := by simp only [Finset.mem_range] at hi; omega
          have a1 : scaledJetNormSq i f z ≤ M := (scaledJetNormSq_mono hi' f z).trans (hM z hz)
          have a2 : scaledJetNormSq (k - i) g z ≤ B * β z := (scaledJetNormSq_mono (Nat.sub_le k i) g z).trans (hB z hz)
          exact mul_le_mul a1 a2 (scaledJetNormSq_nonneg _ _ _) ((scaledJetNormSq_nonneg _ _ _).trans a1)
      _ = (k + 1) * (M * (B * β z)) := by simp
  have hs0 : 0 ≤ ∑ i ∈ Finset.range (k + 1), scaledJetNormSq i f z * scaledJetNormSq (k - i) g z :=
    Finset.sum_nonneg fun i _ => mul_nonneg (scaledJetNormSq_nonneg _ _ _) (scaledJetNormSq_nonneg _ _ _)
  calc scaledJetNormSq k (fun w => L (f w) (g w)) z ≤ C * ∑ i ∈ Finset.range (k + 1), scaledJetNormSq i f z * scaledJetNormSq (k - i) g z := h1
    _ ≤ |C| * ∑ i ∈ Finset.range (k + 1), scaledJetNormSq i f z * scaledJetNormSq (k - i) g z :=
        mul_le_mul_of_nonneg_right (le_abs_self C) hs0
    _ ≤ |C| * ((k + 1) * (M * (B * β z))) := mul_le_mul_of_nonneg_left hsum (abs_nonneg C)
    _ = |C| * (k + 1) * (M * (B * β z)) := by ring
end

end GaugeRayLimit
end MonopoleEquations

namespace MonopoleEquations
open WeightedPuncturedPlane
namespace GaugeRayLimit
section
variable [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus]
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

theorem one_le_slowWeight (z : ℂ) : 1 ≤ slowWeight z := by
  obtain ⟨-, -, hER, -⟩ := (Fact.out : ScaleFunctionsProperties)
  exact (hER z).2.2.1

theorem isScaledDerivBounded_of_bound_near_origin {p δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {f : ℂ → A} (hf : ContDiffOn ℝ ∞ f originComplement)
    (h1 : ∀ z : ℂ, 1 ≤ ‖z‖ → f z = 0)
    (ht : ∀ k, ∃ C, ∀ z : ℂ, z ≠ 0 → ‖z‖ < δ → scaledJetNormSq k f z ≤ C * slowWeight z ^ (2 * p)) : IsScaledDerivBounded p f := by
  obtain ⟨-, -, -, -, -, -, hrho, -⟩ := (Fact.out : ScaleFunctionsProperties)
  refine ⟨hf, fun k => ?_⟩
  obtain ⟨C₁, hC₁⟩ := ht k
  set K : Set ℂ := {z | δ ≤ ‖z‖ ∧ ‖z‖ ≤ 2} with hKdef
  have hK : IsCompact K := (isCompact_closedBall (0 : ℂ) 2).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
    (fun z hz => by simpa using hz.2)
  have hKO : K ⊆ originComplement := fun z hz (h : z = 0) => by
    subst h; have := hz.1; rw [norm_zero] at this; linarith
  have hKne : K.Nonempty := ⟨1, by simp only [hKdef, Set.mem_setOf_eq, norm_one]; constructor <;> linarith⟩
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn ((continuousOn_scaledJetNormSq k hf).mono hKO)
  have hrc : ContinuousOn (fun z => slowWeight z ^ (2 * p)) K :=
    ((hrho.contDiffOn.continuousOn).mono hKO).rpow_const (fun z _ => Or.inl (by linarith [one_le_slowWeight z]))
  obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hKne hrc
  set c := slowWeight x₀ ^ (2 * p)
  have hc : 0 < c := Real.rpow_pos_of_pos (by linarith [one_le_slowWeight x₀]) _
  refine ⟨|C₁| + |M| / c, fun z hz => ?_⟩
  have hr0 : 0 ≤ slowWeight z ^ (2 * p) := Real.rpow_nonneg (by linarith [one_le_slowWeight z]) _
  have hA : 0 ≤ |M| / c * slowWeight z ^ (2 * p) := by positivity
  have hB : 0 ≤ |C₁| * slowWeight z ^ (2 * p) := by positivity
  rw [add_mul]
  by_cases h1' : ‖z‖ < δ
  · have := hC₁ z hz h1'
    have : C₁ * slowWeight z ^ (2 * p) ≤ |C₁| * slowWeight z ^ (2 * p) := mul_le_mul_of_nonneg_right (le_abs_self _) hr0
    linarith
  by_cases h2 : ‖z‖ ≤ 2
  · have hzK : z ∈ K := ⟨le_of_not_gt h1', h2⟩
    have e1 : scaledJetNormSq k f z ≤ |M| := (le_abs_self _).trans ((hM z hzK).trans (le_abs_self M))
    have e2 : c ≤ slowWeight z ^ (2 * p) := hmin hzK
    have e3 : |M| ≤ |M| / c * slowWeight z ^ (2 * p) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      exact mul_le_mul_of_nonneg_left e2 (abs_nonneg M)
    linarith
  · have hev : f =ᶠ[𝓝 z] (0 : ℂ → A) := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (show (1 : ℝ) < ‖z‖ by linarith)]
        with w hw
      exact h1 w hw.le
    rw [scaledJetNormSq_congr k hev, scaledJetNormSq_zero_fun]
    linarith

theorem scaledJetNormSq_bound_of_fderiv_eq {δ : ℝ} (hδ : δ ≤ 1 / 2) {f N1 N2 : ℂ → A} (K : A →L[ℝ] A) {c1 c2 : ℂ → ℝ} (β : ℂ → ℝ)
    (hf : ContDiffOn ℝ ∞ f originComplement) (hN1 : ContDiffOn ℝ ∞ N1 originComplement) (hN2 : ContDiffOn ℝ ∞ N2 originComplement)
    (hc1 : IsScaledDerivBounded 0 c1) (hc2 : IsScaledDerivBounded 0 c2)
    (e1 : ∀ w : ℂ, w ≠ 0 → ‖w‖ < 1 / 2 → lengthScale w • fderiv ℝ f w (coordDirection 0) = N1 w + c1 w • K (f w))
    (e2 : ∀ w : ℂ, w ≠ 0 → ‖w‖ < 1 / 2 → lengthScale w • fderiv ℝ f w (coordDirection 1) = N2 w + c2 w • K (f w))
    (h0 : ∃ C, ∀ z : ℂ, z ≠ 0 → ‖z‖ < δ → ‖f z‖ ^ 2 ≤ C * β z)
    (hN : ∀ k, ∃ C, ∀ z : ℂ, z ≠ 0 → ‖z‖ < δ → scaledJetNormSq k N1 z ≤ C * β z ∧ scaledJetNormSq k N2 z ≤ C * β z) :
    ∀ k, ∃ C, ∀ z : ℂ, z ≠ 0 → ‖z‖ < δ → scaledJetNormSq k f z ≤ C * β z := by
  intro k
  induction k with
  | zero =>
    obtain ⟨C, hC⟩ := h0
    exact ⟨C, fun z hz hzd => by rw [scaledJetNormSq_zero_eq_norm_sq]; exact hC z hz hzd⟩
  | succ k ih =>
    obtain ⟨Ck, hCk⟩ := ih
    obtain ⟨C0, hC0⟩ := h0
    obtain ⟨CN, hCN⟩ := hN k
    obtain ⟨Cd, hCd⟩ := scaledJetNormSq_succ_le (A := A) k
    have hKf : ContDiffOn ℝ ∞ (fun w => K (f w)) originComplement := K.contDiff.comp_contDiffOn hf
    set S := {w : ℂ | w ≠ 0 ∧ ‖w‖ < δ} with hSdef
    have hS : S ⊆ originComplement := fun w hw => hw.1
    obtain ⟨M1, -, hM1⟩ := exists_bound_scaledJetNormSq_of_isScaledDerivBounded_zero hc1 k
    obtain ⟨Mk, -, hMk⟩ := exists_bound_scaledJetNormSq_of_isScaledDerivBounded_zero hc2 k
    have hKb : ∀ z ∈ S, scaledJetNormSq k (fun w => K (f w)) z ≤ (‖K‖ ^ 2 * Ck) * β z := fun z hz =>
      (scaledJetNormSq_clm_apply_le k K hf (hS hz)).trans (by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hCk z hz.1 hz.2) (sq_nonneg _))
    obtain ⟨D1, hD1⟩ := scaledJetNormSq_bilinear_le_of_bounds k (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] A →L[ℝ] A) hc1.contDiffOn hKf hS
      (fun z hz => hM1 z (hS hz)) β hKb
    obtain ⟨D2, hD2⟩ := scaledJetNormSq_bilinear_le_of_bounds k (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] A →L[ℝ] A) hc2.contDiffOn hKf hS
      (fun z hz => hMk z (hS hz)) β hKb
    have ls : ∀ c : ℂ → ℝ, (fun w => (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] A →L[ℝ] A) (c w) (K (f w))) =
        fun w => c w • K (f w) := fun c => by ext w; simp
    rw [ls] at hD1 hD2
    refine ⟨|Cd| * (C0 + (2 * CN + 2 * (D1 * (M1 * (‖K‖ ^ 2 * Ck)))) +
      (2 * CN + 2 * (D2 * (Mk * (‖K‖ ^ 2 * Ck))))), fun z hz hzd => ?_⟩
    have hzS : z ∈ S := ⟨hz, hzd⟩
    have hz2 : ‖z‖ < 1 / 2 := lt_of_lt_of_le hzd hδ
    have T0 : scaledJetNormSq k (fun w => lengthScale w • fderiv ℝ f w (coordDirection 0)) z ≤
        2 * CN * β z + 2 * (D1 * (M1 * (‖K‖ ^ 2 * Ck * β z))) := by
      have hev : (fun w => lengthScale w • fderiv ℝ f w (coordDirection 0)) =ᶠ[𝓝 z] N1 + fun w => c1 w • K (f w) := by
        filter_upwards [puncturedBall_mem_nhds hz hz2] with w hw
        simp only [Pi.add_apply]; exact e1 w hw.1 hw.2
      rw [scaledJetNormSq_congr k hev]
      have := scaledJetNormSq_add_le (g := fun w => c1 w • K (f w)) hN1 (hc1.contDiffOn.smul hKf) k (hS hzS)
      have h2 := hD1 z hzS
      have h3 := (hCN z hz hzd).1
      linarith
    have T1 : scaledJetNormSq k (fun w => lengthScale w • fderiv ℝ f w (coordDirection 1)) z ≤
        2 * CN * β z + 2 * (D2 * (Mk * (‖K‖ ^ 2 * Ck * β z))) := by
      have hev : (fun w => lengthScale w • fderiv ℝ f w (coordDirection 1)) =ᶠ[𝓝 z] N2 + fun w => c2 w • K (f w) := by
        filter_upwards [puncturedBall_mem_nhds hz hz2] with w hw
        simp only [Pi.add_apply]; exact e2 w hw.1 hw.2
      rw [scaledJetNormSq_congr k hev]
      have := scaledJetNormSq_add_le (g := fun w => c2 w • K (f w)) hN2 (hc2.contDiffOn.smul hKf) k (hS hzS)
      have h2 := hD2 z hzS
      have h3 := (hCN z hz hzd).2
      linarith
    have hX : ‖f z‖ ^ 2 + ∑ i, scaledJetNormSq k (fun w => lengthScale w • fderiv ℝ f w (coordDirection i)) z ≤
        (C0 + (2 * CN + 2 * (D1 * (M1 * (‖K‖ ^ 2 * Ck)))) + (2 * CN + 2 * (D2 * (Mk * (‖K‖ ^ 2 * Ck))))) * β z := by
      rw [Fin.sum_univ_two]
      have := hC0 z hz hzd
      have e : ∀ a b c d : ℝ, a * (b * (c * d)) = a * (b * c) * d := fun a b c d => by ring
      rw [e D1, e D2] at *
      nlinarith
    have hX0 : 0 ≤ ‖f z‖ ^ 2 + ∑ i, scaledJetNormSq k (fun w => lengthScale w • fderiv ℝ f w (coordDirection i)) z :=
      add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => scaledJetNormSq_nonneg _ _ _)
    calc scaledJetNormSq (k + 1) f z ≤ Cd * (‖f z‖ ^ 2 + ∑ i, scaledJetNormSq k (fun w => lengthScale w • fderiv ℝ f w (coordDirection i)) z) :=
          hCd f hf z hz
      _ ≤ |Cd| * (‖f z‖ ^ 2 + ∑ i, scaledJetNormSq k (fun w => lengthScale w • fderiv ℝ f w (coordDirection i)) z) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hX0
      _ ≤ |Cd| * ((C0 + (2 * CN + 2 * (D1 * (M1 * (‖K‖ ^ 2 * Ck)))) +
            (2 * CN + 2 * (D2 * (Mk * (‖K‖ ^ 2 * Ck))))) * β z) := mul_le_mul_of_nonneg_left hX (abs_nonneg _)
      _ = _ := by ring
end
end GaugeRayLimit
end MonopoleEquations
