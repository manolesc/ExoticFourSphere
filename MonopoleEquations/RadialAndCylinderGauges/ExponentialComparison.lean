import MonopoleEquations.RadialAndCylinderGauges.DbarEstimatesAndGauges
open Filter Topology
noncomputable section
namespace MonopoleEquations
namespace ExponentialComparison

lemma differentiableAt_deriv_of_contDiffOn_two_Iic {N : ℝ → ℝ} {X : ℝ} (h : ContDiffOn ℝ 2 N (Set.Iic X)) {s : ℝ} (hs : s < X) :
    DifferentiableAt ℝ (deriv N) s ∧ ∀ᶠ t in 𝓝 s, DifferentiableAt ℝ N t := by
  have h' : ContDiffOn ℝ 2 N (Set.Iio X) := h.mono Set.Iio_subset_Iic_self
  have h1 : ContDiffOn ℝ 1 (deriv N) (Set.Iio X) := h'.deriv_of_isOpen isOpen_Iio (by norm_num)
  constructor
  · exact (h1.differentiableOn (by norm_num)).differentiableAt (Iio_mem_nhds hs)
  · filter_upwards [Iio_mem_nhds hs] with t ht
    exact (h'.differentiableOn (by norm_num)).differentiableAt (Iio_mem_nhds ht)

def comparisonDifference (N v : ℝ → ℝ) (d g : ℝ) (s : ℝ) : ℝ := N s - v s - d * Real.exp (-g * s)

lemma hasDerivAt_mul_exp_neg_mul (d g t : ℝ) :
    HasDerivAt (fun s => d * Real.exp (-g * s)) (d * (Real.exp (-g * t) * (-g))) t := by
  have h1 : HasDerivAt (fun s : ℝ => -g * s) (-g) t := by
    simpa using (hasDerivAt_id t).const_mul (-g)
  exact h1.exp.const_mul d

lemma deriv_comparisonDifference {N v : ℝ → ℝ} {X : ℝ} (hN : ContDiffOn ℝ 2 N (Set.Iic X))
    (hv : ContDiffOn ℝ 2 v (Set.Iic X)) (d g : ℝ) {m : ℝ} (hm : m < X) :
    deriv (comparisonDifference N v d g) m = deriv N m - deriv v m - d * (Real.exp (-g * m) * (-g)) ∧
    deriv (deriv (comparisonDifference N v d g)) m =
      deriv (deriv N) m - deriv (deriv v) m - d * g ^ 2 * Real.exp (-g * m) := by
  obtain ⟨hN1, hN2⟩ := differentiableAt_deriv_of_contDiffOn_two_Iic hN hm
  obtain ⟨hv1, hv2⟩ := differentiableAt_deriv_of_contDiffOn_two_Iic hv hm
  have hev : ∀ᶠ t in 𝓝 m, deriv (comparisonDifference N v d g) t =
      deriv N t - deriv v t - d * (Real.exp (-g * t) * (-g)) := by
    filter_upwards [hN2, hv2] with t h1 h2
    exact ((h1.hasDerivAt.sub h2.hasDerivAt).sub (hasDerivAt_mul_exp_neg_mul d g t)).deriv
  refine ⟨hev.self_of_nhds, ?_⟩
  have hE : HasDerivAt (fun t => d * (Real.exp (-g * t) * (-g)))
      (d * ((Real.exp (-g * m) * (-g)) * (-g))) m := by
    have h1 : HasDerivAt (fun s : ℝ => -g * s) (-g) m := by
      simpa using (hasDerivAt_id m).const_mul (-g)
    exact (h1.exp.mul_const (-g)).const_mul d
  have hD : HasDerivAt (fun t => deriv N t - deriv v t - d * (Real.exp (-g * t) * (-g)))
      (deriv (deriv N) m - deriv (deriv v) m - d * ((Real.exp (-g * m) * (-g)) * (-g))) m :=
    (hN1.hasDerivAt.sub hv1.hasDerivAt).sub hE
  rw [Filter.EventuallyEq.deriv_eq (show deriv (comparisonDifference N v d g) =ᶠ[𝓝 m] _ from hev), hD.deriv]
  ring

lemma not_isLocalMax_comparisonDifference_of_pos {N v : ℝ → ℝ} {X m d g P : ℝ} (hN : ContDiffOn ℝ 2 N (Set.Iic X))
    (hv : ContDiffOn ℝ 2 v (Set.Iic X)) (hm : m < X) (hd : 0 < d) (hg : g ^ 2 < P)
    (hw : 0 < comparisonDifference N v d g m) (h2 : P * (N m - v m) ≤ deriv (deriv N) m - deriv (deriv v) m)
    (hmax : IsLocalMax (comparisonDifference N v d g) m) : False := by
  obtain ⟨-, hD2⟩ := deriv_comparisonDifference hN hv d g hm
  have hP : 0 < P := lt_of_le_of_lt (sq_nonneg g) hg
  have he : 0 < Real.exp (-g * m) := Real.exp_pos _
  have hpos : 0 < deriv (deriv (comparisonDifference N v d g)) m := by
    rw [hD2]
    have e1 : N m - v m = comparisonDifference N v d g m + d * Real.exp (-g * m) := by unfold comparisonDifference; ring
    rw [e1] at h2
    have h3 : 0 < P * comparisonDifference N v d g m := mul_pos hP hw
    have h4 : 0 < d * (P - g ^ 2) * Real.exp (-g * m) :=
      mul_pos (mul_pos hd (sub_pos.2 hg)) he
    nlinarith
  have hz : deriv (comparisonDifference N v d g) m = 0 := hmax.deriv_eq_zero
  have hc : ContinuousAt (comparisonDifference N v d g) m := by
    have h1 := (differentiableAt_deriv_of_contDiffOn_two_Iic hN hm).2.self_of_nhds
    have h2' := (differentiableAt_deriv_of_contDiffOn_two_Iic hv hm).2.self_of_nhds
    have h3 := (hasDerivAt_mul_exp_neg_mul d g m).differentiableAt
    exact ((h1.sub h2').sub h3).continuousAt
  have hmin : IsLocalMin (comparisonDifference N v d g) m := isLocalMin_of_deriv_deriv_pos hpos hz hc
  have hconst : comparisonDifference N v d g =ᶠ[𝓝 m] fun _ => comparisonDifference N v d g m := by
    filter_upwards [hmax, hmin] with t h1 h2
    exact le_antisymm h1 h2
  have hz2 : deriv (comparisonDifference N v d g) =ᶠ[𝓝 m] fun _ => 0 := by
    filter_upwards [hconst.eventuallyEq_nhds] with t ht
    rw [ht.deriv_eq]; simp
  have : deriv (deriv (comparisonDifference N v d g)) m = 0 := by
    rw [hz2.deriv_eq]; simp
  linarith

lemma exists_lt_mul_exp_le_mul_exp (C γ g d s₀ : ℝ) (hγ : γ < g) (hd : 0 < d) :
    ∃ a < s₀, C * Real.exp (-γ * a) ≤ d * Real.exp (-g * a) := by
  have hδ : 0 < g - γ := sub_pos.2 hγ
  refine ⟨min (s₀ - 1) (-(|C| / d) / (g - γ)), lt_of_le_of_lt (min_le_left _ _) (by linarith), ?_⟩
  set a := min (s₀ - 1) (-(|C| / d) / (g - γ)) with ha
  have h1 : a ≤ -(|C| / d) / (g - γ) := min_le_right _ _
  have h2 : |C| / d ≤ -(g - γ) * a := by
    rw [le_div_iff₀ hδ] at h1
    linarith
  have h3 : -(g - γ) * a ≤ Real.exp (-(g - γ) * a) := by
    have := Real.add_one_le_exp (-(g - γ) * a)
    linarith
  have h4 : |C| ≤ d * Real.exp (-(g - γ) * a) := by
    have h5 : |C| / d ≤ Real.exp (-(g - γ) * a) := h2.trans h3
    rw [div_le_iff₀ hd] at h5
    linarith
  have h6 : Real.exp (-g * a) = Real.exp (-(g - γ) * a) * Real.exp (-γ * a) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h6, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((le_abs_self C).trans h4) (Real.exp_pos _).le

lemma comparisonDifference_nonpos {N v p f : ℝ → ℝ} {X p₀ γ C g d : ℝ} (hN : ContDiffOn ℝ 2 N (Set.Iic X))
    (hv : ContDiffOn ℝ 2 v (Set.Iic X)) (hγg : γ < g) (hg0 : 0 ≤ g) (hgp : g < p₀)
    (H : ∀ s < X, p₀ ^ 2 ≤ p s ∧ p s * N s - f s ≤ deriv (deriv N) s ∧
      deriv (deriv v) s ≤ p s * v s - f s ∧ 0 ≤ v s ∧ N s ≤ C * Real.exp (-γ * s))
    (hX : N X ≤ v X) (hd : 0 < d) : ∀ s ≤ X, comparisonDifference N v d g s ≤ 0 := by
  intro s₀ hs₀
  by_contra hcon
  have hpos : 0 < comparisonDifference N v d g s₀ := not_le.1 hcon
  have hXneg : comparisonDifference N v d g X < 0 := by
    have := mul_pos hd (Real.exp_pos (-g * X))
    unfold comparisonDifference; linarith
  have hs₀X : s₀ < X := lt_of_le_of_ne hs₀ (fun h => by rw [h] at hpos; linarith)
  obtain ⟨a, has, ha⟩ := exists_lt_mul_exp_le_mul_exp C γ g d s₀ hγg hd
  have haX : a < X := has.trans hs₀X
  have hwa : comparisonDifference N v d g a ≤ 0 := by
    obtain ⟨-, -, -, h1, h2⟩ := H a haX
    unfold comparisonDifference; linarith
  have hcont : ContinuousOn (comparisonDifference N v d g) (Set.Icc a X) := by
    have h1 := hN.continuousOn.mono (Set.Icc_subset_Iic_self (a := a))
    have h2 := hv.continuousOn.mono (Set.Icc_subset_Iic_self (a := a))
    have h3 : Continuous fun s : ℝ => d * Real.exp (-g * s) := by fun_prop
    exact (h1.sub h2).sub h3.continuousOn
  obtain ⟨m, hmI, hmax⟩ := isCompact_Icc.exists_isMaxOn
    ⟨s₀, has.le, hs₀⟩ hcont
  have hwm : 0 < comparisonDifference N v d g m := lt_of_lt_of_le hpos (hmax ⟨has.le, hs₀⟩)
  have hma : a < m := lt_of_le_of_ne hmI.1 (fun h => by rw [← h] at hwm; linarith)
  have hmX : m < X := lt_of_le_of_ne hmI.2 (fun h => by rw [h] at hwm; linarith)
  obtain ⟨hp, h1, h2, -, -⟩ := H m hmX
  have hg2 : g ^ 2 < p m := lt_of_lt_of_le (by nlinarith) hp
  refine not_isLocalMax_comparisonDifference_of_pos (P := p m) hN hv hmX hd hg2 hwm ?_
    (hmax.isLocalMax (Icc_mem_nhds hma hmX))
  linarith

end ExponentialComparison
open ExponentialComparison
namespace PlanarFieldEquations

theorem secondOrderComparison_holds : SecondOrderComparison := by
  intro N v p f X p₀ γ C hN hv hγ hγp H hX s hs
  have hγg : γ < (γ + p₀) / 2 := by linarith
  have hg0 : 0 ≤ (γ + p₀) / 2 := by linarith
  have hgp : (γ + p₀) / 2 < p₀ := by linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hE := Real.exp_pos (-((γ + p₀) / 2) * s)
  have h := comparisonDifference_nonpos hN hv hγg hg0 hgp H hX (div_pos hε hE) s hs
  unfold comparisonDifference at h
  rw [div_mul_cancel₀ _ hE.ne'] at h
  linarith

instance instFactSecondOrderComparison : Fact SecondOrderComparison := ⟨secondOrderComparison_holds⟩

end PlanarFieldEquations
end MonopoleEquations
