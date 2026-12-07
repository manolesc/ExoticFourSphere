import MonopoleEquations.NeckSplicingLimits.BlowUpSequencesEnergyAtoms
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BubbleEnergyQuantization
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem iteratedCovariantDerivNormSq_nonneg {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (e : Frame)
    (Γ : Connection W) (k : ℕ) (u : RealFourSpace → W) (x : RealFourSpace) : 0 ≤ iteratedCovariantDerivNormSq e Γ k u x :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem norm_sq_iteratedCovariantDerivAlong_le {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (e : Frame)
    (Γ : Connection W) (I : List (Fin 4)) (u : RealFourSpace → W) (x : RealFourSpace) :
    ‖iteratedCovariantDerivAlong e Γ I u x‖ ^ 2 ≤ iteratedCovariantDerivNormSq e Γ I.length u x := by
  have h := Finset.single_le_sum (f := fun J : Fin I.length → Fin 4 =>
    ‖iteratedCovariantDerivAlong e Γ (List.ofFn J) u x‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ I.get)
  simpa [iteratedCovariantDerivNormSq, List.ofFn_get] using h

theorem iteratedCovariantDerivNormSq_zero {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (e : Frame)
    (Γ : Connection W) (u : RealFourSpace → W) (x : RealFourSpace) : iteratedCovariantDerivNormSq e Γ 0 u x = ‖u x‖ ^ 2 := by
  simp [iteratedCovariantDerivNormSq, iteratedCovariantDerivAlong]

theorem norm_sq_iteratedCovariantDerivAlong_fieldStrength_le_jetNormSq (P : QuaternionicRepresentation r s V) (D : LocalConfiguration r s V) (i j : Fin 4) (I : List (Fin 4)) (x : RealFourSpace) :
    ‖iteratedCovariantDerivAlong D.frame (adjointConnection D.potential) I (D.fieldStrengthComponent i j) x‖ ^ 2 ≤ D.jetNormSq P I.length x := by
  refine (norm_sq_iteratedCovariantDerivAlong_le _ _ _ _ _).trans ?_
  have h1 : iteratedCovariantDerivNormSq D.frame (adjointConnection D.potential) I.length (D.fieldStrengthComponent i j) x ≤
      ∑ j', iteratedCovariantDerivNormSq D.frame (adjointConnection D.potential) I.length (D.fieldStrengthComponent i j') x :=
    Finset.single_le_sum (f := fun j' => iteratedCovariantDerivNormSq D.frame (adjointConnection D.potential) I.length (D.fieldStrengthComponent i j') x)
      (fun _ _ => iteratedCovariantDerivNormSq_nonneg _ _ _ _ _) (Finset.mem_univ j)
  have h2 : ∑ j', iteratedCovariantDerivNormSq D.frame (adjointConnection D.potential) I.length (D.fieldStrengthComponent i j') x ≤
      ∑ i', ∑ j', iteratedCovariantDerivNormSq D.frame (adjointConnection D.potential) I.length (D.fieldStrengthComponent i' j') x :=
    Finset.single_le_sum (f := fun i' => ∑ j', iteratedCovariantDerivNormSq D.frame (adjointConnection D.potential) I.length (D.fieldStrengthComponent i' j') x)
      (fun _ _ => Finset.sum_nonneg fun _ _ => iteratedCovariantDerivNormSq_nonneg _ _ _ _ _) (Finset.mem_univ i)
  have h3 := iteratedCovariantDerivNormSq_nonneg D.frame (P.gaugeConnection D.potential) (I.length + 1) D.spinor x
  unfold LocalConfiguration.jetNormSq
  linarith

theorem norm_iteratedCovariantDerivAlong_sq_le_jetNormSq (P : QuaternionicRepresentation r s V) (D : LocalConfiguration r s V) (k : ℕ) (I : List (Fin 4))
    (hI : I.length = k + 1) (x : RealFourSpace) :
    ‖iteratedCovariantDerivAlong D.frame (P.gaugeConnection D.potential) I D.spinor x‖ ^ 2 ≤ D.jetNormSq P k x := by
  have h := norm_sq_iteratedCovariantDerivAlong_le D.frame (P.gaugeConnection D.potential) I D.spinor x
  rw [hI] at h
  have h3 : 0 ≤ ∑ i, ∑ j, iteratedCovariantDerivNormSq D.frame (adjointConnection D.potential) k (D.fieldStrengthComponent i j) x :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => iteratedCovariantDerivNormSq_nonneg _ _ _ _ _
  unfold LocalConfiguration.jetNormSq
  linarith

theorem fieldJetBound_of_jetNormSq_le (P : QuaternionicRepresentation r s V) {D : LocalConfiguration r s V} {d : ℕ} {y : RealFourSpace} {t : ℝ} (ht : 1 ≤ t)
    (hΦ : ‖D.spinor y‖ ≤ t) (hk : ∀ k ≤ d, D.jetNormSq P k y ≤ t ^ 2) : D.FieldJetBound P d y t := by
  have ht0 : 0 ≤ t := by linarith
  refine ⟨fun i j I hI => ?_, fun I hI => ?_⟩
  · have h := (norm_sq_iteratedCovariantDerivAlong_fieldStrength_le_jetNormSq P D i j I y).trans (hk _ (by omega))
    have h' := (sq_le_sq₀ (norm_nonneg _) ht0).1 h
    exact h'.trans (le_self_pow₀ ht (by omega))
  · rcases hlen : I.length with _ | m
    · have : I = [] := List.length_eq_zero_iff.1 hlen
      subst this
      simpa [iteratedCovariantDerivAlong] using hΦ
    · have h := (norm_iteratedCovariantDerivAlong_sq_le_jetNormSq P D m I hlen y).trans (hk _ (by omega))
      have h' := (sq_le_sq₀ (norm_nonneg _) ht0).1 h
      exact h'.trans (le_self_pow₀ ht (by omega))

theorem jetLocallyBounded_of_le_locallyBounded (P : QuaternionicRepresentation r s V) {ι : Type} {l : Filter ι} {D : ι → LocalConfiguration r s V} {U : Set RealFourSpace}
    {jj : ι → ℕ → RealFourSpace → ℝ} (hΦ : ∀ n, (D n).spinor = 0)
    (hdom : ∀ x ∈ U, ∃ ρ > 0, (∀ k, ∃ M, ∀ᶠ n in l, ∀ y ∈ ball x ρ, jj n k y ≤ M) ∧
      ∀ᶠ n in l, ∀ y ∈ ball x ρ, ∀ k, (D n).jetNormSq P k y ≤ jj n k y) : EventuallyJetBoundedLocally P l D U := by
  intro x hx
  obtain ⟨ρ, hρ, hM, hjs⟩ := hdom x hx
  refine ⟨ρ, hρ, fun d => ?_⟩
  choose M hM' using hM
  set S := ∑ k ∈ Finset.range (d + 1), |M k| with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨1 + √S, ?_⟩
  have hall : ∀ᶠ n in l, ∀ k ∈ Finset.range (d + 1), ∀ y ∈ ball x ρ, jj n k y ≤ M k :=
    (Filter.eventually_all_finset _).2 fun k _ => hM' k
  filter_upwards [hall, hjs] with n hn hg y hy
  have hsq : S ≤ (1 + √S) ^ 2 := by
    have h1 := Real.sq_sqrt hS0
    have h2 := Real.sqrt_nonneg S
    nlinarith
  refine fieldJetBound_of_jetNormSq_le P (by have := Real.sqrt_nonneg S; linarith) ?_ fun k hk => ?_
  · rw [hΦ n]; simp only [Pi.zero_apply, norm_zero]; have := Real.sqrt_nonneg S; linarith
  · have hkr : k ∈ Finset.range (d + 1) := Finset.mem_range.2 (by omega)
    refine ((hg y hy k).trans (hn k hkr y hy)).trans ?_
    refine ((le_abs_self _).trans ?_).trans hsq
    exact Finset.single_le_sum (f := fun k => |M k|) (fun _ _ => abs_nonneg _) hkr

theorem fieldStrengthNormSq_nonneg (D : LocalConfiguration r s V) (x : RealFourSpace) : 0 ≤ D.fieldStrengthNormSq x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem antiSelfDualEnergyDensity_nonneg (e : Frame) (A : GaugePotential r s) (x : RealFourSpace) : 0 ≤ antiSelfDualEnergyDensity e A x := by
  unfold antiSelfDualEnergyDensity; positivity

theorem norm_sub_sq_le_two_mul_sq_add {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (u v : W) :
    ‖u - v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have h := norm_sub_le u v
  have h2 : ‖u - v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [sq_nonneg (‖u‖ - ‖v‖)]

theorem antiSelfDualEnergyDensity_le_two_mul_sum_norm_sq (e : Frame) (A : GaugePotential r s) (x : RealFourSpace) :
    antiSelfDualEnergyDensity e A x ≤ 2 * ∑ a, ∑ b, ‖fieldStrength e A x a b‖ ^ 2 := by
  unfold antiSelfDualEnergyDensity antiSelfDualFieldStrength
  generalize fieldStrength e A x = F
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [Fin.sum_univ_four, Fin.sum_univ_three, antiSelfDualComponents, piLpCLM_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    ContinuousLinearMap.sub_apply, cotangentTensorEntry,
    ContinuousLinearMap.coe_comp', Function.comp_apply, piLpProj_apply]
  have h1 := norm_sub_sq_le_two_mul_sq_add (F 0 1) (F 2 3)
  have h2 := norm_sub_sq_le_two_mul_sq_add (F 0 2) (F 3 1)
  have h3 := norm_sub_sq_le_two_mul_sq_add (F 0 3) (F 1 2)
  nlinarith [sq_nonneg ‖F 0 0‖, sq_nonneg ‖F 1 1‖, sq_nonneg ‖F 2 2‖, sq_nonneg ‖F 3 3‖,
    sq_nonneg ‖F 1 0‖, sq_nonneg ‖F 2 0‖, sq_nonneg ‖F 3 0‖, sq_nonneg ‖F 2 1‖,
    sq_nonneg ‖F 3 2‖, sq_nonneg ‖F 1 3‖]

theorem antiSelfDualEnergyDensity_le_of_jetDensityControl {C : ℕ → ℝ → ℝ} {K : ℕ → ℝ} {e : Frame} {A : GaugePotential r s} {U : Set RealFourSpace}
    {j : ℕ → RealFourSpace → ℝ} (h : JetDensityControl C K e A U j) {x : RealFourSpace} (hx : x ∈ U) : antiSelfDualEnergyDensity e A x ≤ 2 * j 0 x := by
  have h1 := h.iteratedDerivNormSq_fieldStrength_le 0 x hx
  simp only [iteratedCovariantDerivNormSq_zero] at h1
  have h2 := antiSelfDualEnergyDensity_le_two_mul_sum_norm_sq e A x
  linarith

theorem exists_norm_apply_bounds_of_tendsto_isInvertible {ι : Type} {l : Filter ι} {L : ι → RealFourSpace →L[ℝ] RealFourSpace} {L₀ : RealFourSpace →L[ℝ] RealFourSpace}
    (hL : Tendsto L l (𝓝 L₀)) (hinv : L₀.IsInvertible) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n in l, ∀ v, c * ‖v‖ ≤ ‖L n v‖ ∧ ‖L n v‖ ≤ C * ‖v‖ := by
  obtain ⟨M, hM⟩ := hinv
  set c₀ := (‖(M.symm : RealFourSpace →L[ℝ] RealFourSpace)‖ + 1)⁻¹ with hc₀
  have hc₀p : 0 < c₀ := by positivity
  have hlow : ∀ v, c₀ * ‖v‖ ≤ ‖L₀ v‖ := by
    intro v
    have h1 : ‖v‖ ≤ ‖(M.symm : RealFourSpace →L[ℝ] RealFourSpace)‖ * ‖L₀ v‖ := by
      have := (M.symm : RealFourSpace →L[ℝ] RealFourSpace).le_opNorm (L₀ v)
      rw [← hM] at this ⊢
      simpa using this
    have h2 : ‖v‖ ≤ (‖(M.symm : RealFourSpace →L[ℝ] RealFourSpace)‖ + 1) * ‖L₀ v‖ := by nlinarith [norm_nonneg (L₀ v)]
    rw [hc₀, inv_mul_le_iff₀ (by positivity)]
    exact h2
  have hev : ∀ᶠ n in l, ‖L n - L₀‖ < c₀ / 2 := by
    have := (Metric.tendsto_nhds.1 hL) (c₀ / 2) (by positivity)
    exact this.mono fun n hn => by rwa [dist_eq_norm] at hn
  refine ⟨c₀ / 2, ‖L₀‖ + c₀, by positivity, by positivity, hev.mono fun n hn v => ⟨?_, ?_⟩⟩
  · have h1 : ‖(L n - L₀) v‖ ≤ c₀ / 2 * ‖v‖ :=
      ((L n - L₀).le_opNorm v).trans (mul_le_mul_of_nonneg_right hn.le (norm_nonneg _))
    have h2 : L n v = L₀ v + (L n - L₀) v := by simp
    have h3 : ‖L₀ v‖ - ‖(L n - L₀) v‖ ≤ ‖L n v‖ := by
      rw [h2]; have h4 := norm_sub_le (L₀ v + (L n - L₀) v) ((L n - L₀) v)
      rw [add_sub_cancel_right] at h4
      linarith
    linarith [hlow v]
  · have h1 : ‖L n‖ ≤ ‖L₀‖ + c₀ := by
      have h := norm_sub_le_norm_sub_add_norm_sub (L n) L₀ 0
      simp only [sub_zero] at h
      linarith
    exact ((L n).le_opNorm v).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))

end BubbleEnergyQuantization
end MonopoleEquations
