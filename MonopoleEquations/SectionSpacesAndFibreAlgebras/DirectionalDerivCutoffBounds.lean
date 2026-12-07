import MonopoleEquations.SectionSpacesAndFibreAlgebras.FlatJetNormEstimates
open scoped Topology RealInnerProductSpace ContDiff Manifold
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace DirectionalDerivIntegration

abbrev standardBasisVector (a : Fin 4) : RealFourSpace := EuclideanSpace.single a (1 : ℝ)

theorem exists_smooth_cutoff {K K' : Set RealFourSpace} (hK : IsCompact K) (hK' : IsCompact K') (hs : K ⊆ interior K') :
    ∃ χ : RealFourSpace → ℝ, ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ K' ∧ (∀ x ∈ K, χ x = 1) ∧
      ∀ x, 0 ≤ χ x ∧ χ x ≤ 1 := by
  obtain ⟨f, h0, h1, h01⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓘(ℝ, RealFourSpace)) (n := (⊤ : ℕ∞))
    (isOpen_interior : IsOpen (interior K')).isClosed_compl hK.isClosed
    (Set.disjoint_compl_left_iff_subset.2 hs)
  refine ⟨f, ?_, ?_, fun x hx => h1 hx, fun x => h01 x⟩
  · exact contMDiff_iff_contDiff.1 f.contMDiff
  · refine closure_minimal (fun x hx => ?_) hK'.isClosed
    by_contra hx'
    exact hx (h0 (fun hi => hx' (interior_subset hi)))

theorem continuous_of_continuousOn_of_eq_zero_off {F : Type} [NormedAddCommGroup F] {Φ : RealFourSpace → F} {U T : Set RealFourSpace}
    (hU : IsOpen U) (hT : IsClosed T) (hTU : T ⊆ U) (hΦ : ContinuousOn Φ U)
    (h0 : ∀ x, x ∉ T → Φ x = 0) : Continuous Φ := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ U
  · exact hΦ.continuousAt (hU.mem_nhds hx)
  · have hxT : x ∉ T := fun h => hx (hTU h)
    have : (fun _ => (0 : F)) =ᶠ[𝓝 x] Φ :=
      Filter.mem_of_superset (hT.isOpen_compl.mem_nhds hxT) fun y hy => (h0 y hy).symm
    exact continuousAt_const.congr this

theorem integrable_of_continuousOn_of_eq_zero_off {F : Type} [NormedAddCommGroup F] {Φ : RealFourSpace → F} {U T : Set RealFourSpace}
    (hU : IsOpen U) (hT : IsCompact T) (hTU : T ⊆ U) (hΦ : ContinuousOn Φ U)
    (h0 : ∀ x, x ∉ T → Φ x = 0) : Integrable Φ :=
  (continuous_of_continuousOn_of_eq_zero_off hU hT.isClosed hTU hΦ h0).integrable_of_hasCompactSupport
    (HasCompactSupport.intro hT h0)

theorem contDiff_smul_of_tsupport_subset {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : WithTop ℕ∞}
    {χ : RealFourSpace → ℝ} {φ : RealFourSpace → F} {U : Set RealFourSpace} (hU : IsOpen U) (hχ : ContDiff ℝ n χ)
    (hs : tsupport χ ⊆ U) (hφ : ContDiffOn ℝ n φ U) : ContDiff ℝ n (fun x => χ x • φ x) := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases hx : x ∈ U
  · exact hχ.contDiffAt.smul (hφ.contDiffAt (hU.mem_nhds hx))
  · have h1 : χ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 (fun h => hx (hs h))
    have : (fun x => χ x • φ x) =ᶠ[𝓝 x] fun _ => (0 : F) :=
      h1.mono fun y hy => by simp [hy]
    exact contDiffAt_const.congr_of_eventuallyEq this

theorem continuousOn_iteratedFDeriv {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : RealFourSpace → F}
    {U : Set RealFourSpace} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (j : ℕ) :
    ContinuousOn (iteratedFDeriv ℝ j f) U := fun x hx =>
  ((hf.contDiffAt (hU.mem_nhds hx)).iteratedFDeriv_right (m := 0) (i := j)
    (by simpa using (show ((j : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) from
      WithTop.coe_le_coe.2 le_top))).continuousAt.continuousWithinAt

theorem continuousOn_jetNormSq {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : RealFourSpace → F}
    {U : Set RealFourSpace} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (k : ℕ) :
    ContinuousOn (jetNormSq k f) U := by
  unfold jetNormSq
  exact continuousOn_finsetSum _ fun j _ => ((continuousOn_iteratedFDeriv hU hf j).norm).pow 2

theorem jetNormSq_nonneg {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) (f : RealFourSpace → F)
    (x : RealFourSpace) : 0 ≤ jetNormSq k f x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem jetNormSq_succ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) (f : RealFourSpace → F)
    (x : RealFourSpace) : jetNormSq (k + 1) f x = jetNormSq k f x + ‖iteratedFDeriv ℝ (k + 1) f x‖ ^ 2 := by
  unfold jetNormSq; rw [Finset.sum_range_succ]

theorem sq_norm_iteratedFDeriv_le_jetNormSq {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) (f : RealFourSpace → F)
    (x : RealFourSpace) : ‖iteratedFDeriv ℝ k f x‖ ^ 2 ≤ jetNormSq k f x := by
  unfold jetNormSq
  exact Finset.single_le_sum (f := fun j => ‖iteratedFDeriv ℝ j f x‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.self_mem_range_succ k)

theorem norm_le_sum_norm_apply_basis {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {j : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin j => RealFourSpace) W) :
    ‖M‖ ≤ ∑ I : Fin j → Fin 4, ‖M (fun i => standardBasisVector (I i))‖ := by
  refine M.opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun m => ?_
  have hm : ∀ i, m i = ∑ a, m i a • standardBasisVector a := fun i => by
    simpa using ((EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr (m i)).symm
  calc ‖M m‖ = ‖∑ I : Fin j → Fin 4, (∏ i, m i (I i)) • M (fun i => standardBasisVector (I i))‖ := by
        conv_lhs => rw [show m = fun i => ∑ a, m i a • standardBasisVector a from funext hm]
        rw [M.map_sum]; simp_rw [M.map_smul_univ]
    _ ≤ ∑ I : Fin j → Fin 4, (∏ i, ‖m i‖) * ‖M (fun i => standardBasisVector (I i))‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun I _ => ?_)
        rw [norm_smul, norm_prod]
        gcongr with i
        exact PiLp.norm_apply_le (m i) (I i)
    _ = (∑ I : Fin j → Fin 4, ‖M (fun i => standardBasisVector (I i))‖) * ∏ i, ‖m i‖ := by
        rw [Finset.sum_mul]; simp [mul_comm]

theorem sq_norm_le_sum_sq_norm_apply_basis {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {j : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin j => RealFourSpace) W) :
    ‖M‖ ^ 2 ≤ 4 ^ j * ∑ I : Fin j → Fin 4, ‖M (fun i => standardBasisVector (I i))‖ ^ 2 := by
  have h1 := norm_le_sum_norm_apply_basis M
  have h2 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin j → Fin 4)))
    (f := fun I : Fin j → Fin 4 => ‖M (fun i => standardBasisVector (I i))‖)
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at h2
  calc ‖M‖ ^ 2 ≤ (∑ I : Fin j → Fin 4, ‖M (fun i => standardBasisVector (I i))‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := by exact_mod_cast h2

theorem norm_apply_standardBasisVector_le {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {j : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin j => RealFourSpace) W) (I : Fin j → Fin 4) :
    ‖M (fun i => standardBasisVector (I i))‖ ≤ ‖M‖ := by
  refine (M.le_opNorm _).trans (le_of_eq ?_)
  simp [standardBasisVector]

theorem tendsto_setIntegral_zero_of_sq {K' : Set RealFourSpace} (hK' : IsCompact K') (u : ℕ → RealFourSpace → ℝ) (hu : ∀ n x, 0 ≤ u n x)
    (hc : ∀ n, ContinuousOn (u n) K')
    (h : Tendsto (fun n => ∫ x in K', u n x ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x in K', u n x) atTop (𝓝 0) := by
  set V := volume.real K' with hV
  have hVnonneg : 0 ≤ V := measureReal_nonneg
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n =>
    lt_of_lt_of_le ha (integral_nonneg fun x => hu n x), fun a ha => ?_⟩
  set δ := a / (2 * (V + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδV : δ * V < a / 2 := by
    rw [hδ, div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  filter_upwards [(tendsto_order.1 h).2 (2 * δ * a) (by positivity)] with n hn
  have hi1 : IntegrableOn (u n) K' := (hc n).integrableOn_compact hK'
  have hi2 : IntegrableOn (fun x => u n x ^ 2) K' := ((hc n).pow 2).integrableOn_compact hK'
  have hfin : volume K' < ⊤ := hK'.measure_lt_top
  have hb : ∀ x, u n x ≤ δ + u n x ^ 2 / (4 * δ) := fun x => by
    rw [← sub_nonneg]
    have : δ + u n x ^ 2 / (4 * δ) - u n x = (u n x - 2 * δ) ^ 2 / (4 * δ) := by
      field_simp; ring
    rw [this]; positivity
  have hc0 : Integrable (fun _ : RealFourSpace => δ) (volume.restrict K') := integrableOn_const hfin.ne
  have hc1 : Integrable (fun x => u n x ^ 2 / (4 * δ)) (volume.restrict K') := hi2.div_const _
  have hc2 : Integrable (fun x => δ + u n x ^ 2 / (4 * δ)) (volume.restrict K') := hc0.add hc1
  calc ∫ x in K', u n x ≤ ∫ x in K', (δ + u n x ^ 2 / (4 * δ)) := integral_mono hi1 hc2 hb
    _ = δ * V + (∫ x in K', u n x ^ 2) / (4 * δ) := by
        rw [integral_add hc0 hc1, setIntegral_const, integral_div, smul_eq_mul, mul_comm]
    _ < a / 2 + (2 * δ * a) / (4 * δ) := by gcongr
    _ = a := by field_simp; ring

end DirectionalDerivIntegration
end MonopoleEquations
