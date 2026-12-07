import MonopoleEquations.WeightedAnalysis.WeightedScaleEstimates
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace WeightedSectionBilinear
open WeightedPuncturedPlane

section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
theorem scaledJetNormSq_nonneg (k : ℕ) (f : ℂ → A) (z : ℂ) : 0 ≤ scaledJetNormSq k f z :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _
theorem scaledJetNormSq_mono {k k' : ℕ} (h : k ≤ k') (f : ℂ → A) (z : ℂ) : scaledJetNormSq k f z ≤ scaledJetNormSq k' f z :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ h))
    fun _ _ _ => sq_nonneg _
theorem one_le_slowWeight (hG : ScaleFunctionsProperties) (z : ℂ) : 1 ≤ slowWeight z := (hG.2.2.1 z).2.2.1
theorem lengthScale_pos (hG : ScaleFunctionsProperties) (z : ℂ) : 0 < lengthScale z := (hG.2.2.1 z).1
theorem weightedNormIntegrand_nonneg (hG : ScaleFunctionsProperties) (p : ℝ) (k : ℕ) (f : ℂ → A) (z : ℂ) : 0 ≤ weightedNormIntegrand p k f z :=
  div_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith [one_le_slowWeight hG z]) _) (scaledJetNormSq_nonneg _ _ _))
    (sq_nonneg _)
theorem weightedNormSq_nonneg (hG : ScaleFunctionsProperties) (p : ℝ) (k : ℕ) (f : ℂ → A) : 0 ≤ weightedNormSq p k f :=
  integral_nonneg fun z => weightedNormIntegrand_nonneg hG p k f z
theorem weightedNormIntegrand_mono (hG : ScaleFunctionsProperties) (p : ℝ) {k k' : ℕ} (h : k ≤ k') (f : ℂ → A) (z : ℂ) :
    weightedNormIntegrand p k f z ≤ weightedNormIntegrand p k' f z :=
  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (scaledJetNormSq_mono h f z)
    (Real.rpow_nonneg (by linarith [one_le_slowWeight hG z]) _)) (sq_nonneg _)
theorem weightedNormSq_mono (hG : ScaleFunctionsProperties) (p : ℝ) {k k' : ℕ} (h : k ≤ k') (f : ℂ → A)
    (hi : Integrable (weightedNormIntegrand p k' f)) : weightedNormSq p k f ≤ weightedNormSq p k' f :=
  integral_mono_of_nonneg (Eventually.of_forall fun z => weightedNormIntegrand_nonneg hG p k f z) hi
    (Eventually.of_forall fun z => weightedNormIntegrand_mono hG p h f z)
theorem ae_mem_puncturedPlane : ∀ᵐ z : ℂ, z ∈ originComplement := compl_mem_ae_iff.mpr (measure_singleton (0 : ℂ))
end

section
variable {W W' W'' : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W']
  [NormedSpace ℝ W'] [NormedAddCommGroup W''] [NormedSpace ℝ W'']

theorem exists_scaledJetNormSq_bilinear_le (hJ : ScaledJetCalculus) (j : ℕ) : ∃ C, 0 ≤ C ∧ ∀ (β : ℂ → W →L[ℝ] W' →L[ℝ] W'')
    (u : ℂ → W) (v : ℂ → W'), ContDiffOn ℝ ∞ β originComplement → ContDiffOn ℝ ∞ u originComplement → ContDiffOn ℝ ∞ v originComplement →
    ∀ z ∈ originComplement, scaledJetNormSq j (fun w => β w (u w) (v w)) z ≤
      C * scaledJetNormSq j β z * ∑ i ∈ Finset.range (j + 1), scaledJetNormSq i u z * scaledJetNormSq (j - i) v z := by
  choose C1 hC1 using fun i : ℕ =>
    (hJ (W →L[ℝ] W' →L[ℝ] W'') W (W' →L[ℝ] W'') i).2.2.2.1 (ContinuousLinearMap.id ℝ _)
  obtain ⟨C2, hC2⟩ := (hJ (W' →L[ℝ] W'') W' W'' j).2.2.2.1 (ContinuousLinearMap.id ℝ _)
  set D := ∑ i ∈ Finset.range (j + 1), |C1 i| with hD
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨|C2| * (D * (j + 1)), by positivity, fun β u v hβ hu hv z hz => ?_⟩
  have hβu : ContDiffOn ℝ ∞ (fun w => β w (u w)) originComplement := hβ.clm_apply hu
  have h2 := hC2 (fun w => β w (u w)) v hβu hv z hz
  simp only [ContinuousLinearMap.id_apply] at h2
  have h1 : ∀ i ∈ Finset.range (j + 1),
      scaledJetNormSq i (fun w => β w (u w)) z ≤ D * (j + 1) * (scaledJetNormSq j β z * scaledJetNormSq i u z) := by
    intro i hi
    have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h := hC1 i β u hβ hu z hz
    simp only [ContinuousLinearMap.id_apply] at h
    have hP : 0 ≤ scaledJetNormSq j β z * scaledJetNormSq i u z := mul_nonneg (scaledJetNormSq_nonneg _ _ _) (scaledJetNormSq_nonneg _ _ _)
    have hCi : |C1 i| ≤ D := Finset.single_le_sum (f := fun i => |C1 i|) (fun _ _ => abs_nonneg _) hi
    have hi1 : (i : ℝ) + 1 ≤ j + 1 := by exact_mod_cast Nat.succ_le_succ hij
    calc scaledJetNormSq i (fun w => β w (u w)) z
        ≤ C1 i * ∑ a ∈ Finset.range (i + 1), scaledJetNormSq a β z * scaledJetNormSq (i - a) u z := h
      _ ≤ |C1 i| * ∑ a ∈ Finset.range (i + 1), scaledJetNormSq j β z * scaledJetNormSq i u z := by
          refine mul_le_mul (le_abs_self _) (Finset.sum_le_sum fun a ha => ?_)
            (Finset.sum_nonneg fun _ _ => mul_nonneg (scaledJetNormSq_nonneg _ _ _) (scaledJetNormSq_nonneg _ _ _)) (abs_nonneg _)
          have hai : a ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
          exact mul_le_mul (scaledJetNormSq_mono (hai.trans hij) _ _) (scaledJetNormSq_mono (Nat.sub_le i a) _ _)
            (scaledJetNormSq_nonneg _ _ _) (scaledJetNormSq_nonneg _ _ _)
      _ = (|C1 i| * (i + 1)) * (scaledJetNormSq j β z * scaledJetNormSq i u z) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
      _ ≤ D * (j + 1) * (scaledJetNormSq j β z * scaledJetNormSq i u z) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hCi hi1 (by positivity) hD0) hP
  calc scaledJetNormSq j (fun w => β w (u w) (v w)) z
      ≤ C2 * ∑ i ∈ Finset.range (j + 1), scaledJetNormSq i (fun w => β w (u w)) z * scaledJetNormSq (j - i) v z := h2
    _ ≤ |C2| * ∑ i ∈ Finset.range (j + 1), scaledJetNormSq i (fun w => β w (u w)) z * scaledJetNormSq (j - i) v z :=
        mul_le_mul_of_nonneg_right (le_abs_self _)
          (Finset.sum_nonneg fun _ _ => mul_nonneg (scaledJetNormSq_nonneg _ _ _) (scaledJetNormSq_nonneg _ _ _))
    _ ≤ |C2| * ∑ i ∈ Finset.range (j + 1), D * (j + 1) * (scaledJetNormSq j β z * scaledJetNormSq i u z) * scaledJetNormSq (j - i) v z :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_right (h1 i hi) (scaledJetNormSq_nonneg _ _ _)) (abs_nonneg _)
    _ = _ := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
end

section
variable {W W' E : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem exists_weightedNormSq_le_of_scaledJetNormSq_le (hG : ScaleFunctionsProperties) (hL : ScaledJetPointwiseBound) {m j : ℕ} (hm : 7 ≤ m) (hj : j ≤ m) :
    ∃ C, 0 ≤ C ∧ ∀ (f : ℂ → W) (g : ℂ → W') (h : ℂ → E) (K : ℝ),
      ContDiffOn ℝ ∞ f originComplement → ContDiffOn ℝ ∞ g originComplement → (∀ (q : ℝ) (k : ℕ), Integrable (weightedNormIntegrand q k f)) →
      (∀ (q : ℝ) (k : ℕ), Integrable (weightedNormIntegrand q k g)) → 0 ≤ K →
      (∀ z ∈ originComplement, scaledJetNormSq j h z ≤ K * slowWeight z ^ (14 : ℝ) *
        ∑ i ∈ Finset.range (j + 1), scaledJetNormSq i f z * scaledJetNormSq (j - i) g z) →
      weightedNormSq j j h ≤ C * K * weightedNormSq m m f * weightedNormSq j j g := by
  choose Cu hCu using fun i : ℕ => (hL W i).2 (m : ℝ)
  choose Cv hCv using fun i : ℕ => (hL W' i).2 (j : ℝ)
  set D := ∑ i ∈ Finset.range (j + 1), (|Cu i| + |Cv (j - i)|) with hD
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun _ _ => by positivity
  refine ⟨2 * (j + 1) * D, by positivity, fun f g h K hf hg hfi hgi hK hh => ?_⟩
  have hm' : (14 : ℝ) ≤ 2 * (m : ℝ) := by
    have : (7 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  set X := weightedNormSq m m f
  set Y := weightedNormSq j j g
  have hX : 0 ≤ X := weightedNormSq_nonneg hG _ _ _
  have hY : 0 ≤ Y := weightedNormSq_nonneg hG _ _ _
  have hpt : ∀ z ∈ originComplement, weightedNormIntegrand j j h z ≤ (j + 1) * (K * D * (X * weightedNormIntegrand j j g z + Y * weightedNormIntegrand m m f z)) := by
    intro z hz
    have hr := one_le_slowWeight hG z
    have hr0 : (0 : ℝ) ≤ slowWeight z := by linarith
    have he : 0 < lengthScale z ^ 2 := pow_pos (lengthScale_pos hG z) 2
    have h14 : 0 ≤ slowWeight z ^ (14 : ℝ) := Real.rpow_nonneg hr0 _
    have h2j : 0 ≤ slowWeight z ^ (2 * (j : ℝ)) := Real.rpow_nonneg hr0 _
    have hwg := weightedNormIntegrand_nonneg hG (j : ℝ) j g z
    have hwf := weightedNormIntegrand_nonneg hG (m : ℝ) m f z
    have hterm : ∀ i ∈ Finset.range (j + 1),
        K * (slowWeight z ^ (14 : ℝ) * scaledJetNormSq i f z) * (slowWeight z ^ (2 * (j : ℝ)) * scaledJetNormSq (j - i) g z / lengthScale z ^ 2) ≤
          K * D * (X * weightedNormIntegrand j j g z + Y * weightedNormIntegrand m m f z) := by
      intro i hi
      have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hCi : |Cu i| + |Cv (j - i)| ≤ D :=
        Finset.single_le_sum (f := fun i => |Cu i| + |Cv (j - i)|) (fun _ _ => by positivity) hi
      by_cases h4 : i + 4 ≤ m
      · have h1 : slowWeight z ^ (14 : ℝ) * scaledJetNormSq i f z ≤ D * X := by
          calc slowWeight z ^ (14 : ℝ) * scaledJetNormSq i f z ≤ slowWeight z ^ (2 * (m : ℝ)) * scaledJetNormSq i f z :=
                mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hr hm') (scaledJetNormSq_nonneg _ _ _)
            _ ≤ Cu i * weightedNormSq m (i + 4) f := hCu i f hf (hfi _ _) z hz
            _ ≤ |Cu i| * X := mul_le_mul (le_abs_self _) (weightedNormSq_mono hG _ h4 f (hfi _ _))
                (weightedNormSq_nonneg hG _ _ _) (abs_nonneg _)
            _ ≤ D * X := mul_le_mul_of_nonneg_right (by linarith [abs_nonneg (Cv (j - i))]) hX
        have h2 : slowWeight z ^ (2 * (j : ℝ)) * scaledJetNormSq (j - i) g z / lengthScale z ^ 2 ≤ weightedNormIntegrand j j g z :=
          weightedNormIntegrand_mono hG (j : ℝ) (Nat.sub_le j i) g z
        calc K * (slowWeight z ^ (14 : ℝ) * scaledJetNormSq i f z) * (slowWeight z ^ (2 * (j : ℝ)) * scaledJetNormSq (j - i) g z / lengthScale z ^ 2)
            ≤ K * (D * X) * weightedNormIntegrand j j g z :=
              mul_le_mul (mul_le_mul_of_nonneg_left h1 hK) h2
                (div_nonneg (mul_nonneg h2j (scaledJetNormSq_nonneg _ _ _)) he.le) (by positivity)
          _ ≤ K * D * (X * weightedNormIntegrand j j g z + Y * weightedNormIntegrand m m f z) := by
              nlinarith [mul_nonneg (mul_nonneg hK hD0) (mul_nonneg hY hwf)]
      · have h4' : j - i + 4 ≤ j := by omega
        have h1 : slowWeight z ^ (2 * (j : ℝ)) * scaledJetNormSq (j - i) g z ≤ D * Y := by
          calc slowWeight z ^ (2 * (j : ℝ)) * scaledJetNormSq (j - i) g z ≤ Cv (j - i) * weightedNormSq j (j - i + 4) g :=
                hCv (j - i) g hg (hgi _ _) z hz
            _ ≤ |Cv (j - i)| * Y := mul_le_mul (le_abs_self _) (weightedNormSq_mono hG _ h4' g (hgi _ _))
                (weightedNormSq_nonneg hG _ _ _) (abs_nonneg _)
            _ ≤ D * Y := mul_le_mul_of_nonneg_right (by linarith [abs_nonneg (Cu i)]) hY
        have h2 : slowWeight z ^ (14 : ℝ) * scaledJetNormSq i f z / lengthScale z ^ 2 ≤ weightedNormIntegrand m m f z := by
          unfold weightedNormIntegrand
          refine div_le_div_of_nonneg_right (mul_le_mul (Real.rpow_le_rpow_of_exponent_le hr hm')
            (scaledJetNormSq_mono (hij.trans hj) f z) (scaledJetNormSq_nonneg _ _ _) (Real.rpow_nonneg hr0 _)) he.le
        calc K * (slowWeight z ^ (14 : ℝ) * scaledJetNormSq i f z) * (slowWeight z ^ (2 * (j : ℝ)) * scaledJetNormSq (j - i) g z / lengthScale z ^ 2)
            = K * (slowWeight z ^ (2 * (j : ℝ)) * scaledJetNormSq (j - i) g z) * (slowWeight z ^ (14 : ℝ) * scaledJetNormSq i f z / lengthScale z ^ 2) := by
              ring
          _ ≤ K * (D * Y) * weightedNormIntegrand m m f z :=
              mul_le_mul (mul_le_mul_of_nonneg_left h1 hK) h2
                (div_nonneg (mul_nonneg h14 (scaledJetNormSq_nonneg _ _ _)) he.le) (by positivity)
          _ ≤ K * D * (X * weightedNormIntegrand j j g z + Y * weightedNormIntegrand m m f z) := by
              nlinarith [mul_nonneg (mul_nonneg hK hD0) (mul_nonneg hX hwg)]
    calc weightedNormIntegrand j j h z = slowWeight z ^ (2 * (j : ℝ)) * scaledJetNormSq j h z / lengthScale z ^ 2 := rfl
      _ ≤ slowWeight z ^ (2 * (j : ℝ)) * (K * slowWeight z ^ (14 : ℝ) *
            ∑ i ∈ Finset.range (j + 1), scaledJetNormSq i f z * scaledJetNormSq (j - i) g z) / lengthScale z ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hh z hz) h2j) he.le
      _ = ∑ i ∈ Finset.range (j + 1),
            K * (slowWeight z ^ (14 : ℝ) * scaledJetNormSq i f z) * (slowWeight z ^ (2 * (j : ℝ)) * scaledJetNormSq (j - i) g z / lengthScale z ^ 2) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ (Finset.range (j + 1)).card • (K * D * (X * weightedNormIntegrand j j g z + Y * weightedNormIntegrand m m f z)) :=
          Finset.sum_le_card_nsmul _ _ _ hterm
      _ = (j + 1) * (K * D * (X * weightedNormIntegrand j j g z + Y * weightedNormIntegrand m m f z)) := by
          rw [Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have hint : Integrable (fun z => (j + 1 : ℝ) * (K * D * (X * weightedNormIntegrand j j g z + Y * weightedNormIntegrand m m f z))) :=
    ((((hgi _ _).const_mul X).add ((hfi _ _).const_mul Y)).const_mul (K * D)).const_mul _
  calc weightedNormSq j j h = ∫ z, weightedNormIntegrand j j h z := rfl
    _ ≤ ∫ z, (j + 1 : ℝ) * (K * D * (X * weightedNormIntegrand j j g z + Y * weightedNormIntegrand m m f z)) :=
        integral_mono_of_nonneg (Eventually.of_forall fun z => weightedNormIntegrand_nonneg hG _ _ _ z) hint
          (ae_mem_puncturedPlane.mono fun z hz => hpt z hz)
    _ = (j + 1 : ℝ) * (K * D * (X * Y + Y * X)) := by
        rw [integral_const_mul, integral_const_mul, integral_add ((hgi _ _).const_mul X)
          ((hfi _ _).const_mul Y), integral_const_mul, integral_const_mul]
        rfl
    _ = 2 * (j + 1) * D * K * X * Y := by ring
end

theorem scaleInner_self_nonneg {S : Type} [AddCommGroup S] [Module ℝ S] (s : InnerProductScale S) (k : ℕ) (u : S) :
    0 ≤ s.innerForm k u u := (s.inner_zero_self_nonneg u).trans (s.inner_zero_le k u)

theorem isBoundedBilinear_of_inner_le {S S' S'' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
    [AddCommGroup S''] [Module ℝ S''] (s : InnerProductScale S) (s' : InnerProductScale S') (s'' : InnerProductScale S'')
    (Q : S →ₗ[ℝ] S' →ₗ[ℝ] S'') (i j k : ℕ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ u v, s''.innerForm k (Q u v) (Q u v) ≤ c * s.innerForm i u u * s'.innerForm j v v) : s.IsBoundedBilinear s' s'' i j k Q :=
  ⟨√c, fun u v => by
    unfold InnerProductScale.levelNorm
    rw [← Real.sqrt_mul hc, ← Real.sqrt_mul (mul_nonneg hc (scaleInner_self_nonneg s i u))]
    exact Real.sqrt_le_sqrt (h u v)⟩

section
variable {W W' W'' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']
  [NormedAddCommGroup W''] [InnerProductSpace ℝ W''] [FiniteDimensional ℝ W'']
  {σ : W →L[ℝ] W} {σ' : W' →L[ℝ] W'} {σ'' : W'' →L[ℝ] W''}

theorem isRapidlyDecaying_coe {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] {τ : X →L[ℝ] X}
    (u : rapidEquivariantSubmodule τ) : IsRapidlyDecaying u.1 :=
  (show IsRapidlyDecaying u.1 ∧ u.1 0 = 0 ∧ ∀ z, u.1 z = τ (u.1 (-z)) from u.2).1
theorem contDiffOn_coe {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] {τ : X →L[ℝ] X}
    (u : rapidEquivariantSubmodule τ) : ContDiffOn ℝ ∞ u.1 originComplement := (isRapidlyDecaying_coe u 0).contDiffOn
theorem integrable_weightedNormIntegrand_coe (hT : ScaledDerivBoundedCalculus) {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {τ : X →L[ℝ] X} (u : rapidEquivariantSubmodule τ) (q : ℝ) (k : ℕ) : Integrable (weightedNormIntegrand q k u.1) :=
  ((hT X X X).2.2.2.1 (-2 - q) u.1 (isRapidlyDecaying_coe u _)).2.2.2.2 q k (by linarith)

theorem scaledJetNormSq_apply_of_represents (hJ : ScaledJetCalculus) {Q : rapidEquivariantSubmodule σ →ₗ[ℝ] rapidEquivariantSubmodule σ' →ₗ[ℝ] rapidEquivariantSubmodule σ''} {β : ℂ → W →L[ℝ] W' →L[ℝ] W''}
    (hQ : RepresentsBilinearMultiplication Q β) (u : rapidEquivariantSubmodule σ) (v : rapidEquivariantSubmodule σ') (k : ℕ) {z : ℂ} (hz : z ∈ originComplement) :
    scaledJetNormSq k (Q u v).1 z = scaledJetNormSq k (fun w => β w (u.1 w) (v.1 w)) z :=
  (hJ W'' W'' W'' k).2.1 _ _ z (Filter.eventually_of_mem (isOpen_puncturedPlane.mem_nhds hz) fun w hw => hQ u v w hw)

theorem nonneg_of_scaledJetNormSq_le_mul_slowWeight (hG : ScaleFunctionsProperties) {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {j : ℕ}
    {β : ℂ → A} {K : ℝ} (hK : ∀ z ∈ originComplement, scaledJetNormSq j β z ≤ K * slowWeight z ^ (14 : ℝ)) : 0 ≤ K := by
  have h1 : (1 : ℂ) ∈ originComplement := by simp [originComplement]
  have h := (scaledJetNormSq_nonneg j β 1).trans (hK 1 h1)
  have hp : 0 < slowWeight 1 ^ (14 : ℝ) := Real.rpow_pos_of_pos (by linarith [one_le_slowWeight hG 1]) _
  rcases le_or_gt 0 K with hn | hn
  · exact hn
  · nlinarith

theorem exists_inner_bilinear_le_high_left (hJ : ScaledJetCalculus) (hG : ScaleFunctionsProperties) (hT : ScaledDerivBoundedCalculus) (hL : ScaledJetPointwiseBound)
    {s : InnerProductScale (rapidEquivariantSubmodule σ)} {s' : InnerProductScale (rapidEquivariantSubmodule σ')} {s'' : InnerProductScale (rapidEquivariantSubmodule σ'')} (hs : IsStandardScale s) (hs' : IsStandardScale s')
    (hs'' : IsStandardScale s'') {m j : ℕ} (hm : 7 ≤ m) (hj : j ≤ m) :
    ∃ C, 0 ≤ C ∧ ∀ (β : ℂ → W →L[ℝ] W' →L[ℝ] W'') (K : ℝ) (Q : rapidEquivariantSubmodule σ →ₗ[ℝ] rapidEquivariantSubmodule σ' →ₗ[ℝ] rapidEquivariantSubmodule σ''),
      ContDiffOn ℝ ∞ β originComplement → (∀ z ∈ originComplement, scaledJetNormSq j β z ≤ K * slowWeight z ^ (14 : ℝ)) → RepresentsBilinearMultiplication Q β → ∀ u v,
      s''.innerForm j (Q u v) (Q u v) ≤ C * K * s.innerForm m u u * s'.innerForm j v v := by
  obtain ⟨Cp, hCp0, hCp⟩ := exists_scaledJetNormSq_bilinear_le (W := W) (W' := W') (W'' := W'') hJ j
  obtain ⟨Cw, hCw0, hCw⟩ := exists_weightedNormSq_le_of_scaledJetNormSq_le (W := W) (W' := W') (E := W'') hG hL hm hj
  obtain ⟨c1, hc1, h1⟩ := hs''.exists_inner_self_comparable_weightedNormSq j
  obtain ⟨c2, hc2, h2⟩ := hs.exists_inner_self_comparable_weightedNormSq m
  obtain ⟨c3, hc3, h3⟩ := hs'.exists_inner_self_comparable_weightedNormSq j
  refine ⟨c1 * Cw * Cp * c2 * c3, by positivity, fun β K Q hβ hK hQ u v => ?_⟩
  have hK0 := nonneg_of_scaledJetNormSq_le_mul_slowWeight hG hK
  have hw := hCw u.1 v.1 (Q u v).1 (Cp * K) (contDiffOn_coe u) (contDiffOn_coe v) (integrable_weightedNormIntegrand_coe hT u) (integrable_weightedNormIntegrand_coe hT v)
    (mul_nonneg hCp0 hK0) (fun z hz => by
      rw [scaledJetNormSq_apply_of_represents hJ hQ u v j hz]
      calc _ ≤ Cp * scaledJetNormSq j β z * ∑ i ∈ Finset.range (j + 1), scaledJetNormSq i u.1 z * scaledJetNormSq (j - i) v.1 z :=
            hCp β u.1 v.1 hβ (contDiffOn_coe u) (contDiffOn_coe v) z hz
        _ ≤ Cp * (K * slowWeight z ^ (14 : ℝ)) * ∑ i ∈ Finset.range (j + 1), scaledJetNormSq i u.1 z * scaledJetNormSq (j - i) v.1 z :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hK z hz) hCp0)
              (Finset.sum_nonneg fun _ _ => mul_nonneg (scaledJetNormSq_nonneg _ _ _) (scaledJetNormSq_nonneg _ _ _))
        _ = _ := by ring)
  have hA : 0 ≤ Cw * (Cp * K) := by positivity
  calc s''.innerForm j (Q u v) (Q u v) ≤ c1 * weightedNormSq j j (Q u v).1 := (h1 _).1
    _ ≤ c1 * (Cw * (Cp * K) * weightedNormSq m m u.1 * weightedNormSq j j v.1) := mul_le_mul_of_nonneg_left hw hc1.le
    _ ≤ c1 * (Cw * (Cp * K) * (c2 * s.innerForm m u u) * (c3 * s'.innerForm j v v)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left (h2 u).2 hA) (h3 v).2
          (weightedNormSq_nonneg hG _ _ _) (mul_nonneg hA (mul_nonneg hc2.le (scaleInner_self_nonneg _ _ _)))) hc1.le
    _ = _ := by ring

theorem exists_inner_bilinear_le_high_right (hJ : ScaledJetCalculus) (hG : ScaleFunctionsProperties) (hT : ScaledDerivBoundedCalculus) (hL : ScaledJetPointwiseBound)
    {s : InnerProductScale (rapidEquivariantSubmodule σ)} {s' : InnerProductScale (rapidEquivariantSubmodule σ')} {s'' : InnerProductScale (rapidEquivariantSubmodule σ'')} (hs : IsStandardScale s) (hs' : IsStandardScale s')
    (hs'' : IsStandardScale s'') {m j : ℕ} (hm : 7 ≤ m) (hj : j ≤ m) :
    ∃ C, 0 ≤ C ∧ ∀ (β : ℂ → W →L[ℝ] W' →L[ℝ] W'') (K : ℝ) (Q : rapidEquivariantSubmodule σ →ₗ[ℝ] rapidEquivariantSubmodule σ' →ₗ[ℝ] rapidEquivariantSubmodule σ''),
      ContDiffOn ℝ ∞ β originComplement → (∀ z ∈ originComplement, scaledJetNormSq j β z ≤ K * slowWeight z ^ (14 : ℝ)) → RepresentsBilinearMultiplication Q β → ∀ u v,
      s''.innerForm j (Q u v) (Q u v) ≤ C * K * s.innerForm j u u * s'.innerForm m v v := by
  obtain ⟨Cp, hCp0, hCp⟩ := exists_scaledJetNormSq_bilinear_le (W := W) (W' := W') (W'' := W'') hJ j
  obtain ⟨Cw, hCw0, hCw⟩ := exists_weightedNormSq_le_of_scaledJetNormSq_le (W := W') (W' := W) (E := W'') hG hL hm hj
  obtain ⟨c1, hc1, h1⟩ := hs''.exists_inner_self_comparable_weightedNormSq j
  obtain ⟨c2, hc2, h2⟩ := hs'.exists_inner_self_comparable_weightedNormSq m
  obtain ⟨c3, hc3, h3⟩ := hs.exists_inner_self_comparable_weightedNormSq j
  refine ⟨c1 * Cw * Cp * c2 * c3, by positivity, fun β K Q hβ hK hQ u v => ?_⟩
  have hK0 := nonneg_of_scaledJetNormSq_le_mul_slowWeight hG hK
  have hw := hCw v.1 u.1 (Q u v).1 (Cp * K) (contDiffOn_coe v) (contDiffOn_coe u) (integrable_weightedNormIntegrand_coe hT v) (integrable_weightedNormIntegrand_coe hT u)
    (mul_nonneg hCp0 hK0) (fun z hz => by
      rw [scaledJetNormSq_apply_of_represents hJ hQ u v j hz]
      have hrefl : ∑ i ∈ Finset.range (j + 1), scaledJetNormSq i u.1 z * scaledJetNormSq (j - i) v.1 z =
          ∑ i ∈ Finset.range (j + 1), scaledJetNormSq i v.1 z * scaledJetNormSq (j - i) u.1 z := by
        rw [← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [show j + 1 - 1 - i = j - i by omega, show j - (j - i) = i by omega, mul_comm]
      calc _ ≤ Cp * scaledJetNormSq j β z * ∑ i ∈ Finset.range (j + 1), scaledJetNormSq i u.1 z * scaledJetNormSq (j - i) v.1 z :=
            hCp β u.1 v.1 hβ (contDiffOn_coe u) (contDiffOn_coe v) z hz
        _ ≤ Cp * (K * slowWeight z ^ (14 : ℝ)) * ∑ i ∈ Finset.range (j + 1), scaledJetNormSq i u.1 z * scaledJetNormSq (j - i) v.1 z :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hK z hz) hCp0)
              (Finset.sum_nonneg fun _ _ => mul_nonneg (scaledJetNormSq_nonneg _ _ _) (scaledJetNormSq_nonneg _ _ _))
        _ = _ := by rw [hrefl]; ring)
  have hA : 0 ≤ Cw * (Cp * K) := by positivity
  calc s''.innerForm j (Q u v) (Q u v) ≤ c1 * weightedNormSq j j (Q u v).1 := (h1 _).1
    _ ≤ c1 * (Cw * (Cp * K) * weightedNormSq m m v.1 * weightedNormSq j j u.1) := mul_le_mul_of_nonneg_left hw hc1.le
    _ ≤ c1 * (Cw * (Cp * K) * (c2 * s'.innerForm m v v) * (c3 * s.innerForm j u u)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left (h2 v).2 hA) (h3 u).2
          (weightedNormSq_nonneg hG _ _ _) (mul_nonneg hA (mul_nonneg hc2.le (scaleInner_self_nonneg _ _ _)))) hc1.le
    _ = _ := by ring
end

end WeightedSectionBilinear
end MonopoleEquations
