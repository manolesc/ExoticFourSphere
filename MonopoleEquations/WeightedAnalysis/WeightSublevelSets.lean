import MonopoleEquations.WeightedAnalysis.WeightedScaleEstimates
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace CompactEmbedding
open WeightedPuncturedPlane

abbrev weightSublevelSet (R : ℝ) : Set ℂ := {z | z ∈ originComplement ∧ slowWeight z ≤ R}

theorem ae_volume_mem_puncturedPlane : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ originComplement := by
  rw [ae_iff]
  simp [originComplement]

theorem scaledJetNormSq_nonneg {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (j : ℕ) (f : ℂ → A) (z : ℂ) :
    0 ≤ scaledJetNormSq j f z := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem scaledJetNormSq_le_succ {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (j : ℕ) (f : ℂ → A) (z : ℂ) :
    scaledJetNormSq j f z ≤ scaledJetNormSq (j + 1) f z := by
  unfold scaledJetNormSq
  rw [Finset.sum_range_succ _ (j + 1)]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem exists_strictMono_forall_of_exists_subseq (P : ℕ → (ℕ → ℕ) → Prop)
    (hext : ∀ j (g : ℕ → ℕ), ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ P j (g ∘ ψ))
    (hcl : ∀ j (g h : ℕ → ℕ), (∃ K, ∀ m ≥ K, ∃ a ≥ m, h m = g a) → P j g → P j h) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ j, P j φ := by
  choose Ψ hΨm hΨ using hext
  let Φ : ℕ → ℕ → ℕ := fun j => Nat.rec (motive := fun _ => ℕ → ℕ) id (fun i F => F ∘ Ψ i F) j
  have hΦs : ∀ j, Φ (j + 1) = Φ j ∘ Ψ j (Φ j) := fun j => rfl
  have hΦm : ∀ j, StrictMono (Φ j) := by
    intro j
    induction j with
    | zero => exact strictMono_id
    | succ j ih => rw [hΦs]; exact ih.comp (hΨm _ _)
  have hsub : ∀ j i m, ∃ a ≥ m, Φ (j + i) m = Φ j a := by
    intro j i
    induction i with
    | zero => exact fun m => ⟨m, le_rfl, rfl⟩
    | succ i ih =>
      intro m
      obtain ⟨a, ha, he⟩ := ih (Ψ (j + i) (Φ (j + i)) m)
      refine ⟨a, ((hΨm _ _).id_le m).trans ha, ?_⟩
      rw [← add_assoc, hΦs, Function.comp_apply, he]
  refine ⟨fun n => Φ n n, strictMono_nat_of_lt_succ fun n => ?_, fun j => ?_⟩
  · show Φ n n < Φ (n + 1) (n + 1)
    rw [hΦs, Function.comp_apply]
    exact hΦm n (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) ((hΨm _ _).id_le _))
  · refine hcl j (Φ (j + 1)) _ ⟨j + 1, fun m hm => ?_⟩ (hΨ j (Φ j))
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hm
    exact hsub (j + 1) i (j + 1 + i)

section
variable [Fact ScaleFunctionsProperties]

theorem isCompact_weightSublevelSet (R : ℝ) : IsCompact (weightSublevelSet R) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h, -⟩ := (Fact.out : ScaleFunctionsProperties)
  exact h R

theorem measurableSet_weightSublevelSet (R : ℝ) : MeasurableSet (weightSublevelSet R) := (isCompact_weightSublevelSet R).isClosed.measurableSet

theorem lengthScale_pos_le_one_and_one_le_slowWeight (z : ℂ) : 0 < lengthScale z ∧ lengthScale z ≤ 1 ∧ 1 ≤ slowWeight z := by
  obtain ⟨-, -, h, -⟩ := (Fact.out : ScaleFunctionsProperties)
  exact ⟨(h z).1, (h z).2.1, (h z).2.2.1⟩

theorem exists_pos_le_lengthScale_of_mem_weightSublevelSet (R : ℝ) : ∃ c > 0, ∀ z ∈ weightSublevelSet R, c ≤ lengthScale z := by
  obtain ⟨-, -, -, -, -, hell, -⟩ := (Fact.out : ScaleFunctionsProperties)
  rcases (weightSublevelSet R).eq_empty_or_nonempty with h | h
  · exact ⟨1, one_pos, by simp [h]⟩
  · obtain ⟨z0, -, hmin⟩ := (isCompact_weightSublevelSet R).exists_isMinOn h
      (hell.contDiffOn.continuousOn.mono fun z hz => hz.1)
    exact ⟨lengthScale z0, (lengthScale_pos_le_one_and_one_le_slowWeight z0).1, fun z hz => isMinOn_iff.1 hmin z hz⟩

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

theorem slowWeight_rpow_nonneg (z : ℂ) (p : ℝ) : 0 ≤ slowWeight z ^ p := Real.rpow_nonneg (zero_le_one.trans (lengthScale_pos_le_one_and_one_le_slowWeight z).2.2) _

theorem weightedNormIntegrand_nonneg (p : ℝ) (j : ℕ) (f : ℂ → A) (z : ℂ) : 0 ≤ weightedNormIntegrand p j f z :=
  div_nonneg (mul_nonneg (slowWeight_rpow_nonneg z _) (scaledJetNormSq_nonneg j f z)) (sq_nonneg _)

theorem scaledJetNormSq_le_weightedNormIntegrand {p : ℝ} (hp : 0 ≤ p) (j : ℕ) (f : ℂ → A) (z : ℂ) : scaledJetNormSq j f z ≤ weightedNormIntegrand p j f z := by
  obtain ⟨hl0, hl1, hr⟩ := lengthScale_pos_le_one_and_one_le_slowWeight z
  have h1 : 0 ≤ scaledJetNormSq j f z := scaledJetNormSq_nonneg j f z
  have h2 : 1 ≤ slowWeight z ^ (2 * p) := Real.one_le_rpow hr (by linarith)
  unfold weightedNormIntegrand
  rw [le_div_iff₀ (by positivity)]
  have h3 : lengthScale z ^ 2 ≤ 1 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h3 h1, mul_le_mul_of_nonneg_right h2 h1]

theorem weightedNormIntegrand_le_of_mem_weightSublevelSet {p : ℝ} (hp : 0 ≤ p) {R c : ℝ} (hc : 0 < c) (hcl : ∀ z ∈ weightSublevelSet R, c ≤ lengthScale z) (j : ℕ)
    (f : ℂ → A) {z : ℂ} (hz : z ∈ weightSublevelSet R) : weightedNormIntegrand p j f z ≤ R ^ (2 * p) / c ^ 2 * scaledJetNormSq j f z := by
  obtain ⟨hl0, -, hr⟩ := lengthScale_pos_le_one_and_one_le_slowWeight z
  have h1 : 0 ≤ scaledJetNormSq j f z := scaledJetNormSq_nonneg j f z
  have h2 : slowWeight z ^ (2 * p) ≤ R ^ (2 * p) := Real.rpow_le_rpow (by linarith) hz.2 (by linarith)
  have h3 : c ^ 2 ≤ lengthScale z ^ 2 := pow_le_pow_left₀ hc.le (hcl z hz) 2
  have hM : R ^ (2 * p) / c ^ 2 * c ^ 2 = R ^ (2 * p) := div_mul_cancel₀ _ (by positivity)
  have hM0 : 0 ≤ R ^ (2 * p) / c ^ 2 :=
    div_nonneg (Real.rpow_nonneg (by linarith [hz.2]) _) (sq_nonneg _)
  have h4 : R ^ (2 * p) / c ^ 2 * scaledJetNormSq j f z * c ^ 2 = R ^ (2 * p) * scaledJetNormSq j f z := by
    rw [mul_right_comm, hM]
  unfold weightedNormIntegrand
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h3 (mul_nonneg hM0 h1), mul_le_mul_of_nonneg_right h2 h1]

theorem weightedNormIntegrand_add_one (p : ℝ) (j : ℕ) (f : ℂ → A) (z : ℂ) : weightedNormIntegrand (p + 1) j f z = weightedNormIntegrand p j f z * slowWeight z ^ 2 := by
  have hr : 0 < slowWeight z := zero_lt_one.trans_le (lengthScale_pos_le_one_and_one_le_slowWeight z).2.2
  unfold weightedNormIntegrand
  rw [show 2 * (p + 1) = 2 * p + 2 by ring, Real.rpow_add hr, Real.rpow_two]
  ring

theorem weightedNormIntegrand_le_div_of_lt_slowWeight (p : ℝ) {R : ℝ} (hR : 0 < R) (j : ℕ) (f : ℂ → A) {z : ℂ} (hz : R < slowWeight z) :
    weightedNormIntegrand p j f z ≤ weightedNormIntegrand (p + 1) j f z / R ^ 2 := by
  rw [weightedNormIntegrand_add_one, le_div_iff₀ (by positivity)]
  have h := weightedNormIntegrand_nonneg p j f z
  have h2 : R ^ 2 ≤ slowWeight z ^ 2 := pow_le_pow_left₀ hR.le hz.le 2
  exact mul_le_mul_of_nonneg_left h2 h

theorem weightedNormIntegrand_le_succ (p : ℝ) (j : ℕ) (f : ℂ → A) (z : ℂ) : weightedNormIntegrand p j f z ≤ weightedNormIntegrand p (j + 1) f z := by
  unfold weightedNormIntegrand
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (scaledJetNormSq_le_succ j f z) (slowWeight_rpow_nonneg z _))
    (sq_nonneg _)

theorem weightedNormIntegrand_le_two_mul_sub_add {f g : ℂ → A} (hf : ContDiffOn ℝ ∞ f originComplement) (hg : ContDiffOn ℝ ∞ g originComplement) (q : ℝ) (j : ℕ)
    {z : ℂ} (hz : z ∈ originComplement) : weightedNormIntegrand q j f z ≤ 2 * weightedNormIntegrand q j (f - g) z + 2 * weightedNormIntegrand q j g z := by
  have h := scaledJetNormSq_add_le (f := f - g) (g := g) (hf.sub hg) hg j hz
  rw [sub_add_cancel] at h
  have ha : 0 ≤ slowWeight z ^ (2 * q) / lengthScale z ^ 2 := div_nonneg (slowWeight_rpow_nonneg z _) (sq_nonneg _)
  have h2 := mul_le_mul_of_nonneg_left h ha
  unfold weightedNormIntegrand
  calc slowWeight z ^ (2 * q) * scaledJetNormSq j f z / lengthScale z ^ 2 = slowWeight z ^ (2 * q) / lengthScale z ^ 2 * scaledJetNormSq j f z := by ring
    _ ≤ _ := h2
    _ = _ := by ring
end
end CompactEmbedding
end MonopoleEquations
