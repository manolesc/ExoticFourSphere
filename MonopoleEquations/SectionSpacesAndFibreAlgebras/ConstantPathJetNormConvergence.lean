import MonopoleEquations.SectionSpacesAndFibreAlgebras.ModuliDegreeProperties
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace ConstantPathDegree

variable {W W₁ W₂ : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁] [NormedAddCommGroup W₂] [InnerProductSpace ℝ W₂]

theorem natCast_le_top (j : ℕ) : (j : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top

theorem jetNormSq_congr {f g : RealFourSpace → W} {x : RealFourSpace} (h : f =ᶠ[𝓝 x] g) (k : ℕ) : jetNormSq k f x = jetNormSq k g x := by
  unfold jetNormSq
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [(h.iteratedFDeriv ℝ j).eq_of_nhds]

theorem jetNormSq_comp_le_of_norm_le_one (L : W₁ →L[ℝ] W₂) (hL : ‖L‖ ≤ 1) {f : RealFourSpace → W₁} {x : RealFourSpace} (hf : ContDiffAt ℝ ∞ f x)
    (k : ℕ) : jetNormSq k (fun y => L (f y)) x ≤ jetNormSq k f x := by
  unfold jetNormSq
  refine Finset.sum_le_sum (fun j _ => ?_)
  have h1 := L.norm_iteratedFDeriv_comp_left hf (natCast_le_top j)
  have h2 : ‖iteratedFDeriv ℝ j (fun y => L (f y)) x‖ ≤ ‖iteratedFDeriv ℝ j f x‖ :=
    h1.trans (mul_le_of_le_one_left (norm_nonneg _) hL)
  exact pow_le_pow_left₀ (norm_nonneg _) h2 2

theorem toLp_eq_orthogonalSumProd_add (a : W₁) (b : W₂) : (WithLp.toLp 2 (a, b) : OrthogonalSum W₁ W₂) =
    orthogonalSumProd (ContinuousLinearMap.id ℝ W₁) 0 a + orthogonalSumProd 0 (ContinuousLinearMap.id ℝ W₂) b := by
  simp [orthogonalSumProd, ← WithLp.toLp_add]

theorem eventually_jetNormSq_lt_of_tendstoSmoothLocally {U K : Set RealFourSpace} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {f₁ : ℕ → RealFourSpace → W₁} {g₁ : RealFourSpace → W₁} {f₂ : ℕ → RealFourSpace → W₂} {g₂ : RealFourSpace → W₂}
    (h₁ : TendstoSmoothLocally atTop U f₁ g₁) (h₂ : TendstoSmoothLocally atTop U f₂ g₂) (F : ℕ → RealFourSpace → OrthogonalSum W₁ W₂)
    (hF : ∀ n, ∀ y ∈ U, F n y = WithLp.toLp 2 (f₁ n y - g₁ y, f₂ n y - g₂ y)) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ K, jetNormSq k (F n) x < ε := by
  set L₁ : W₁ →L[ℝ] OrthogonalSum W₁ W₂ := orthogonalSumProd (ContinuousLinearMap.id ℝ W₁) 0
  set L₂ : W₂ →L[ℝ] OrthogonalSum W₁ W₂ := orthogonalSumProd 0 (ContinuousLinearMap.id ℝ W₂)
  set C := ‖L₁‖ + ‖L₂‖
  obtain ⟨δ, hδ, hδpos⟩ : ∃ δ : ℝ, ((k : ℝ) + 1) * (C * δ) ^ 2 < ε ∧ 0 < δ := by
    have hc : ContinuousAt (fun δ : ℝ => ((k : ℝ) + 1) * (C * δ) ^ 2) 0 := by fun_prop
    have h0 : ∀ᶠ δ in 𝓝 (0:ℝ), ((k : ℝ) + 1) * (C * δ) ^ 2 < ε :=
      hc.eventually (gt_mem_nhds (by simpa using hε))
    have h1 : ∀ᶠ δ in 𝓝[>] (0:ℝ), ((k : ℝ) + 1) * (C * δ) ^ 2 < ε := nhdsWithin_le_nhds h0
    exact (h1.and self_mem_nhdsWithin).exists
  have hloc : ∀ x ∈ K, ∃ ρ > 0, ∀ᶠ n in atTop, ∀ y ∈ ball x ρ,
      jetNormSq k (F n) y ≤ ((k : ℝ) + 1) * (C * δ) ^ 2 := by
    intro x hx
    obtain ⟨ρ₀, hρ₀, hb₀⟩ := Metric.isOpen_iff.1 hU x (hKU hx)
    obtain ⟨ρ₁, hρ₁, H₁⟩ := h₁.tendsto_iteratedFDeriv x (hKU hx) k
    obtain ⟨ρ₂, hρ₂, H₂⟩ := h₂.tendsto_iteratedFDeriv x (hKU hx) k
    refine ⟨min ρ₀ (min ρ₁ ρ₂), by positivity, ?_⟩
    filter_upwards [H₁ δ hδpos, H₂ δ hδpos] with n hn1 hn2 y hy
    obtain ⟨c1, b1⟩ := hn1
    obtain ⟨c2, b2⟩ := hn2
    have hy0 : y ∈ ball x ρ₀ := ball_subset_ball (min_le_left _ _) hy
    have hy1 : y ∈ ball x ρ₁ := ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hy
    have hy2 : y ∈ ball x ρ₂ := ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hy
    have hyU : y ∈ U := hb₀ hy0
    have e1 : ContDiffAt ℝ ∞ (f₁ n) y := c1.contDiffAt (isOpen_ball.mem_nhds hy1)
    have e2 : ContDiffAt ℝ ∞ (f₂ n) y := c2.contDiffAt (isOpen_ball.mem_nhds hy2)
    have e1' : ContDiffAt ℝ ∞ g₁ y := h₁.contDiffOn.contDiffAt (hU.mem_nhds hyU)
    have e2' : ContDiffAt ℝ ∞ g₂ y := h₂.contDiffOn.contDiffAt (hU.mem_nhds hyU)
    have hev : F n =ᶠ[𝓝 y] (fun z => L₁ (f₁ n z - g₁ z) + L₂ (f₂ n z - g₂ z)) := by
      filter_upwards [hU.mem_nhds hyU] with z hz
      rw [hF n z hz, toLp_eq_orthogonalSumProd_add]
    rw [jetNormSq_congr hev k]
    unfold jetNormSq
    calc ∑ j ∈ Finset.range (k + 1),
          ‖iteratedFDeriv ℝ j (fun z => L₁ (f₁ n z - g₁ z) + L₂ (f₂ n z - g₂ z)) y‖ ^ 2
        ≤ ∑ j ∈ Finset.range (k + 1), (C * δ) ^ 2 := by
          refine Finset.sum_le_sum (fun j hj => ?_)
          have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
          have d1 : ContDiffAt ℝ ∞ (fun z => f₁ n z - g₁ z) y := e1.sub e1'
          have d2 : ContDiffAt ℝ ∞ (fun z => f₂ n z - g₂ z) y := e2.sub e2'
          have s1 : iteratedFDeriv ℝ j (fun z => f₁ n z - g₁ z) y =
              iteratedFDeriv ℝ j (f₁ n) y - iteratedFDeriv ℝ j g₁ y :=
            iteratedFDeriv_sub_apply (e1.of_le (natCast_le_top j)) (e1'.of_le (natCast_le_top j))
          have s2 : iteratedFDeriv ℝ j (fun z => f₂ n z - g₂ z) y =
              iteratedFDeriv ℝ j (f₂ n) y - iteratedFDeriv ℝ j g₂ y :=
            iteratedFDeriv_sub_apply (e2.of_le (natCast_le_top j)) (e2'.of_le (natCast_le_top j))
          have a1 : ContDiffAt ℝ j (fun z => L₁ (f₁ n z - g₁ z)) y :=
            (L₁.contDiff.contDiffAt.comp y d1).of_le (natCast_le_top j)
          have a2 : ContDiffAt ℝ j (fun z => L₂ (f₂ n z - g₂ z)) y :=
            (L₂.contDiff.contDiffAt.comp y d2).of_le (natCast_le_top j)
          have hadd : iteratedFDeriv ℝ j (fun z => L₁ (f₁ n z - g₁ z) + L₂ (f₂ n z - g₂ z)) y =
              iteratedFDeriv ℝ j (fun z => L₁ (f₁ n z - g₁ z)) y +
                iteratedFDeriv ℝ j (fun z => L₂ (f₂ n z - g₂ z)) y :=
            iteratedFDeriv_add_apply a1 a2
          have n1 := L₁.norm_iteratedFDeriv_comp_left d1 (natCast_le_top j)
          have n2 := L₂.norm_iteratedFDeriv_comp_left d2 (natCast_le_top j)
          have b1' : ‖iteratedFDeriv ℝ j (fun z => f₁ n z - g₁ z) y‖ ≤ δ := by
            rw [s1]; exact b1 j hjk y hy1
          have b2' : ‖iteratedFDeriv ℝ j (fun z => f₂ n z - g₂ z) y‖ ≤ δ := by
            rw [s2]; exact b2 j hjk y hy2
          have m1 : ‖iteratedFDeriv ℝ j (fun z => L₁ (f₁ n z - g₁ z)) y‖ ≤ ‖L₁‖ * δ :=
            n1.trans (mul_le_mul_of_nonneg_left b1' (norm_nonneg _))
          have m2 : ‖iteratedFDeriv ℝ j (fun z => L₂ (f₂ n z - g₂ z)) y‖ ≤ ‖L₂‖ * δ :=
            n2.trans (mul_le_mul_of_nonneg_left b2' (norm_nonneg _))
          have hn : ‖iteratedFDeriv ℝ j (fun z => L₁ (f₁ n z - g₁ z) + L₂ (f₂ n z - g₂ z)) y‖ ≤ C * δ := by
            rw [hadd]
            calc _ ≤ _ := norm_add_le _ _
              _ ≤ ‖L₁‖ * δ + ‖L₂‖ * δ := add_le_add m1 m2
              _ = C * δ := by ring
          exact pow_le_pow_left₀ (norm_nonneg _) hn 2
      _ = ((k : ℝ) + 1) * (C * δ) ^ 2 := by simp
  choose ρ hρ hP using hloc
  obtain ⟨t, ht⟩ := hK.elim_nhds_subcover' (fun x hx => ball x (ρ x hx)) (fun x hx => ball_mem_nhds x (hρ x hx))
  filter_upwards [(Filter.eventually_all_finset t).2 (fun i _ => hP i.1 i.2)] with n hn x hx
  obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.1 (ht hx)
  exact ((hn i hi) x hxi).trans_lt hδ

end ConstantPathDegree
end MonopoleEquations
