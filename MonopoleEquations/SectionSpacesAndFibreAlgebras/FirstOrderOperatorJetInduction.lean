import MonopoleEquations.SectionSpacesAndFibreAlgebras.FirstOrderOperatorFirstJetEstimate
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace FirstOrderOperatorEstimate

theorem jetNormSq_le_of_le {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {i j : ℕ} (hij : i ≤ j)
    (f : RealFourSpace → A) (x : RealFourSpace) : jetNormSq i f x ≤ jetNormSq j f x :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega)) fun _ _ _ => by positivity

theorem setIntegral_le_add_mul_sum {K : Set RealFourSpace} (hK : IsCompact K) {h F0 : RealFourSpace → ℝ} {F : Fin 4 → RealFourSpace → ℝ} (c : ℝ)
    (h0 : ∀ x ∈ K, 0 ≤ h x) (hF0 : IntegrableOn F0 K) (hF : ∀ m, IntegrableOn (F m) K)
    (hle : ∀ x ∈ K, h x ≤ F0 x + c * ∑ m, F m x) :
    ∫ x in K, h x ≤ (∫ x in K, F0 x) + c * ∑ m, ∫ x in K, F m x := by
  have hi : IntegrableOn (fun x => ∑ m, F m x) K := integrable_finset_sum _ fun m _ => hF m
  refine (setIntegral_mono_of_nonneg hK h0 (hF0.add (hi.const_mul c)) hle).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add hF0 (hi.const_mul c), integral_const_mul, integral_finset_sum _ fun m _ => hF m]

variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']

theorem integralJetNormSq_add_two_le_of_add_one_le [Fact LocalJetEstimates] {U : Set RealFourSpace} {e : Frame} {γ : Fin 4 → W →L[ℝ] W'}
    {b : RealFourSpace → W →L[ℝ] W'} (he : e.IsSmoothOn U) (hb : ContDiffOn ℝ ∞ b U) (k : ℕ)
    (ih : ∀ K K', CompactNesting K K' U → ∃ C, ∀ f : RealFourSpace → W, ContDiff ℝ ∞ f →
      integralJetNormSq K (k + 1) f ≤ C * (integralJetNormSq K' k (firstOrderOperator e γ b f) + integralJetNormSq K' k f))
    {K K' : Set RealFourSpace} (N : CompactNesting K K' U) :
    ∃ C, ∀ f : RealFourSpace → W, ContDiff ℝ ∞ f →
      integralJetNormSq K (k + 2) f ≤ C * (integralJetNormSq K' (k + 1) (firstOrderOperator e γ b f) + integralJetNormSq K' (k + 1) f) := by
  obtain ⟨K'', hK'', hKK'', hK''K'⟩ := exists_compact_between N.isCompact_inner isOpen_interior N.subset_interior
  have hK''K : K'' ⊆ K' := hK''K'.trans interior_subset
  have hK''U : K'' ⊆ U := hK''K.trans N.subset_open
  have hU := he.isOpen
  obtain ⟨C1, hC1⟩ := ih K K'' ⟨N.isCompact_inner, hK'', N.isOpen, hKK'', hK''U⟩
  obtain ⟨C2, hC2⟩ := ih K'' K' ⟨hK'', N.isCompact_outer, N.isOpen, hK''K', N.subset_open⟩
  obtain ⟨C3, hC3n, hC3⟩ := exists_jetNormSq_succ_le_sum_coordDeriv (A := W) (k + 1)
  have JA := (Fact.out : LocalJetEstimates) W' W' W' K'' U k hK'' hU hK''U
  have JB := (Fact.out : LocalJetEstimates) W W' W' K'' U k hK'' hU hK''U
  have c4 : ∀ m, ∃ C, ∀ g : RealFourSpace → W', ContDiffOn ℝ ∞ g U → ∀ x ∈ K'',
      jetNormSq k (coordDeriv m g) x ≤ C * jetNormSq (k + 1) g x := by
    intro m
    obtain ⟨C, hC⟩ := JA.2.1 (fun _ => ContinuousLinearMap.apply ℝ W' (coordVector m)) (fun _ => 0)
      contDiffOn_const contDiffOn_const
    refine ⟨C, fun g hg x hx => ?_⟩
    have h := hC g hg x hx
    have e1 : firstOrderOp (fun _ => ContinuousLinearMap.apply ℝ W' (coordVector m)) (fun _ => (0 : W' →L[ℝ] W')) g = coordDeriv m g := by
      funext y; simp [firstOrderOp, coordDeriv]
    rwa [e1] at h
  choose C4 hC4 using c4
  have c5 : ∀ m, ∃ C, ∀ f : RealFourSpace → W, ContDiffOn ℝ ∞ f U → ∀ x ∈ K'',
      jetNormSq k (firstOrderOp (fun x => -commutatorFirstOrderCoeff e γ m x) (fun x => -commutatorZerothOrderCoeff b m x) f) x ≤ C * jetNormSq (k + 1) f x :=
    fun m => JB.2.1 _ _ (contDiffOn_commutatorFirstOrderCoeff hU he.contDiffOn γ m).neg (contDiffOn_commutatorZerothOrderCoeff hU hb m).neg
  choose C5 hC5 using c5
  set D : Fin 4 → ℝ := fun m => max C1 0 * (2 * max (C4 m) 0 + (2 * max (C5 m) 0 + 1) * max C2 0) with hD
  have hD0 : ∀ m, 0 ≤ D m := fun m => by positivity
  refine ⟨1 + C3 * ∑ m, D m, fun f hf => ?_⟩
  have hPf : ContDiffOn ℝ ∞ (firstOrderOperator e γ b f) U := contDiffOn_firstOrderOperator hU he.contDiffOn γ hb hf
  set X := integralJetNormSq K' (k + 1) (firstOrderOperator e γ b f) with hXd
  set Y := integralJetNormSq K' (k + 1) f with hYd
  have hX0 : 0 ≤ X := integralJetNormSq_nonneg N.isCompact_outer _ _
  have hY0 : 0 ≤ Y := integralJetNormSq_nonneg N.isCompact_outer _ _
  have key : ∀ m, integralJetNormSq K (k + 1) (coordDeriv m f) ≤ D m * (X + Y) := by
    intro m
    have hdm : ContDiff ℝ ∞ (coordDeriv m f) := contDiff_coordDeriv hf m
    have t1 := le_max_zero_mul_of_le_mul (hC1 (coordDeriv m f) hdm) (add_nonneg (integralJetNormSq_nonneg hK'' _ _) (integralJetNormSq_nonneg hK'' _ _))
    have t2 : integralJetNormSq K'' k (coordDeriv m f) ≤ integralJetNormSq K'' (k + 1) f :=
      setIntegral_mono_of_nonneg hK'' (fun x _ => jetNormSq_nonneg _ _ x) (integrableOn_jetNormSq hK'' hf (k + 1)) fun x _ => jetNormSq_coordDeriv_le_succ hf k m x
    have hdmP : ContDiffOn ℝ ∞ (coordDeriv m (firstOrderOperator e γ b f)) U := by
      rw [coordDeriv_eq_apply_comp_fderiv]
      exact (ContinuousLinearMap.apply ℝ W' (coordVector m)).contDiff.comp_contDiffOn (hPf.fderiv_of_isOpen hU infty_add_one_le)
    have hop : ContDiffOn ℝ ∞ (firstOrderOp (fun x => -commutatorFirstOrderCoeff e γ m x) (fun x => -commutatorZerothOrderCoeff b m x) f) U := by
      unfold firstOrderOp
      exact ((contDiffOn_commutatorFirstOrderCoeff hU he.contDiffOn γ m).neg.clm_apply (hf.fderiv_right infty_add_one_le).contDiffOn).add
        ((contDiffOn_commutatorZerothOrderCoeff hU hb m).neg.clm_apply hf.contDiffOn)
    have J5 := (JA.2.2.2.2 _ _ hdmP hop).2.1
    have t3 : integralJetNormSq K'' k (firstOrderOperator e γ b (coordDeriv m f)) ≤ (2 * max (C4 m) 0) * integralJetNormSq K'' (k + 1) (firstOrderOperator e γ b f) +
        (2 * max (C5 m) 0) * integralJetNormSq K'' (k + 1) f := by
      refine setIntegral_le_linear_combination hK'' _ _ (fun x _ => jetNormSq_nonneg _ _ x) (integrableOn_jetNormSq_of_contDiffOn hK'' hU hK''U hPf (k + 1))
        (integrableOn_jetNormSq hK'' hf (k + 1)) fun x hx => ?_
      have heqf : firstOrderOperator e γ b (coordDeriv m f) =ᶠ[𝓝 x]
          (coordDeriv m (firstOrderOperator e γ b f) + firstOrderOp (fun x => -commutatorFirstOrderCoeff e γ m x) (fun x => -commutatorZerothOrderCoeff b m x) f) := by
        filter_upwards [hU.mem_nhds (hK''U hx)] with y hy
        rw [Pi.add_apply, firstOrderOperator_coordDeriv_eq_sub hU he.contDiffOn γ hb hf m hy]
        simp [firstOrderOp, sub_eq_add_neg]
        abel
      rw [jetNormSq_congr_of_eventuallyEq heqf]
      have a1 := le_max_zero_mul_of_le_mul (hC4 m _ hPf x hx) (jetNormSq_nonneg _ _ _)
      have a2 := le_max_zero_mul_of_le_mul (hC5 m f hf.contDiffOn x hx) (jetNormSq_nonneg _ _ _)
      have := J5 x (hK''U hx)
      linarith
    have hmono := integralJetNormSq_mono_set N.isCompact_outer hK''K (integrableOn_jetNormSq_of_contDiffOn N.isCompact_outer hU N.subset_open hPf (k + 1))
    have t5 : integralJetNormSq K'' (k + 1) f ≤ max C2 0 * (X + Y) := by
      refine (le_max_zero_mul_of_le_mul (hC2 f hf) (add_nonneg (integralJetNormSq_nonneg N.isCompact_outer _ _) (integralJetNormSq_nonneg N.isCompact_outer _ _))).trans ?_
      exact mul_le_mul_of_nonneg_left (add_le_add (integralJetNormSq_le_succ N.isCompact_outer (integrableOn_jetNormSq_of_contDiffOn N.isCompact_outer hU N.subset_open hPf (k + 1)))
        (integralJetNormSq_le_succ N.isCompact_outer (integrableOn_jetNormSq N.isCompact_outer hf (k + 1)))) (le_max_right _ _)
    have c1 : 0 ≤ max C1 0 := le_max_right _ _
    have c2 : 0 ≤ max C2 0 := le_max_right _ _
    have c4 : 0 ≤ max (C4 m) 0 := le_max_right _ _
    have c5 : 0 ≤ max (C5 m) 0 := le_max_right _ _
    have u1 := mul_le_mul_of_nonneg_left hmono (by positivity : (0:ℝ) ≤ 2 * max (C4 m) 0)
    have u2 := mul_le_mul_of_nonneg_left t5 (by positivity : (0:ℝ) ≤ 2 * max (C5 m) 0 + 1)
    calc integralJetNormSq K (k + 1) (coordDeriv m f) ≤ max C1 0 * (integralJetNormSq K'' k (firstOrderOperator e γ b (coordDeriv m f)) + integralJetNormSq K'' k (coordDeriv m f)) := t1
      _ ≤ max C1 0 * ((2 * max (C4 m) 0) * X + (2 * max (C5 m) 0 + 1) * (max C2 0 * (X + Y))) := by
          apply mul_le_mul_of_nonneg_left _ c1
          linarith
      _ ≤ max C1 0 * ((2 * max (C4 m) 0 + (2 * max (C5 m) 0 + 1) * max C2 0) * (X + Y)) := by
          apply mul_le_mul_of_nonneg_left _ c1
          nlinarith [mul_nonneg c4 hY0]
      _ = D m * (X + Y) := by simp only [hD]; ring
  have m1 : integralJetNormSq K (k + 2) f ≤ integralJetNormSq K 0 f + C3 * ∑ m, integralJetNormSq K (k + 1) (coordDeriv m f) :=
    setIntegral_le_add_mul_sum N.isCompact_inner C3 (fun x _ => jetNormSq_nonneg _ _ x) (integrableOn_jetNormSq N.isCompact_inner hf 0)
      (fun m => integrableOn_jetNormSq N.isCompact_inner (contDiff_coordDeriv hf m) (k + 1)) fun x _ => hC3 f hf x
  have m2 : integralJetNormSq K 0 f ≤ Y :=
    (setIntegral_mono_of_nonneg N.isCompact_inner (fun x _ => jetNormSq_nonneg _ _ x) (integrableOn_jetNormSq N.isCompact_inner hf (k + 1))
      fun x _ => jetNormSq_le_of_le (by omega) f x).trans
      (integralJetNormSq_mono_set N.isCompact_outer (N.subset_interior.trans interior_subset) (integrableOn_jetNormSq N.isCompact_outer hf (k + 1)))
  have m3 : ∑ m, integralJetNormSq K (k + 1) (coordDeriv m f) ≤ (∑ m, D m) * (X + Y) := by
    rw [Finset.sum_mul]; exact Finset.sum_le_sum fun m _ => key m
  have hs0 : 0 ≤ ∑ m, D m := Finset.sum_nonneg fun m _ => hD0 m
  calc integralJetNormSq K (k + 2) f ≤ integralJetNormSq K 0 f + C3 * ∑ m, integralJetNormSq K (k + 1) (coordDeriv m f) := m1
    _ ≤ Y + C3 * ((∑ m, D m) * (X + Y)) := add_le_add m2 (mul_le_mul_of_nonneg_left m3 hC3n)
    _ ≤ (1 + C3 * ∑ m, D m) * (X + Y) := by nlinarith [mul_nonneg hC3n hs0]

end FirstOrderOperatorEstimate
end MonopoleEquations
