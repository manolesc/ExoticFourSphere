import MonopoleEquations.SectionSpacesAndFibreAlgebras.FlatJetNormEstimates
import MonopoleEquations.BubblingCompactness.EllipticRegularityStatements
import MonopoleEquations.SectionSpacesAndFibreAlgebras.ConnectionCoefficientsAlongPath
open scoped Topology ContDiff
open Filter Set Metric
noncomputable section
namespace MonopoleEquations.DegreeHomotopyInvariance
open MonopoleEquations

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem jetNormSq_le_of_norm_iteratedFDeriv_le {k : ℕ} {f : RealFourSpace → W} {x : RealFourSpace} {δ : ℝ}
    (h : ∀ j ≤ k, ‖iteratedFDeriv ℝ j f x‖ ≤ δ) : jetNormSq k f x ≤ (k + 1) * δ ^ 2 := by
  unfold jetNormSq
  calc ∑ j ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ j f x‖ ^ 2
      ≤ ∑ _j ∈ Finset.range (k + 1), δ ^ 2 := Finset.sum_le_sum fun j hj =>
        pow_le_pow_left₀ (norm_nonneg _) (h j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) 2
    _ = (k + 1) * δ ^ 2 := by simp

theorem sq_norm_iteratedFDeriv_le_jetNormSq {k j : ℕ} (hj : j ≤ k) (f : RealFourSpace → W) (x : RealFourSpace) :
    ‖iteratedFDeriv ℝ j f x‖ ^ 2 ≤ jetNormSq k f x :=
  Finset.single_le_sum (f := fun i => ‖iteratedFDeriv ℝ i f x‖ ^ 2) (fun i _ => sq_nonneg _)
    (Finset.mem_range.2 (by omega))

theorem exists_pos_succ_mul_sq_lt (k : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ δ, 0 < δ ∧ ∀ d, 0 ≤ d → d ≤ δ → (k + 1) * d ^ 2 < ε := by
  refine ⟨min 1 (ε / (2 * (k + 1))), lt_min one_pos (by positivity), fun d hd0 hd => ?_⟩
  have h1 : d ≤ 1 := hd.trans (min_le_left _ _)
  have h2 : d ≤ ε / (2 * (k + 1)) := hd.trans (min_le_right _ _)
  have hk : (0 : ℝ) < k + 1 := by positivity
  have : d ^ 2 ≤ d := by nlinarith
  calc (k + 1) * d ^ 2 ≤ (k + 1) * d := by gcongr
    _ ≤ (k + 1) * (ε / (2 * (k + 1))) := by gcongr
    _ = ε / 2 := by field_simp
    _ < ε := by linarith

theorem contDiffOn_iteratedFDeriv_snd {U : Set RealFourSpace} (hU : IsOpen U) {F : ℝ × RealFourSpace → W} (h : ContDiffOn ℝ ∞ F (univ ×ˢ U)) (j : ℕ) :
    ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => iteratedFDeriv ℝ j (fun y => F (z.1, y)) z.2) (univ ×ˢ U) := by
  induction j with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp]
    exact (LinearIsometryEquiv.contDiff _).comp_contDiffOn h
  | succ j ih =>
    simp only [iteratedFDeriv_succ_eq_comp_left]
    exact (LinearIsometryEquiv.contDiff _).comp_contDiffOn (OperatorCoefficientsAlongPath.contDiffOn_fderiv_slice hU ih)

theorem eventually_norm_iteratedFDeriv_snd_sub_lt {U : Set RealFourSpace} (hU : IsOpen U) {F : ℝ × RealFourSpace → W} (h : ContDiffOn ℝ ∞ F (univ ×ˢ U))
    {K : Set RealFourSpace} (hK : IsCompact K) (hKU : K ⊆ U) (k : ℕ) (t₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t in 𝓝 t₀, ∀ y ∈ K, ∀ j ≤ k, ‖iteratedFDeriv ℝ j (fun x => F (t, x)) y -
      iteratedFDeriv ℝ j (fun x => F (t₀, x)) y‖ < δ := by
  have hj : ∀ j, ∀ᶠ t in 𝓝 t₀, ∀ y ∈ K, ‖iteratedFDeriv ℝ j (fun x => F (t, x)) y -
      iteratedFDeriv ℝ j (fun x => F (t₀, x)) y‖ < δ := by
    intro j
    have hG : ContinuousOn (fun z : ℝ × RealFourSpace => iteratedFDeriv ℝ j (fun y => F (z.1, y)) z.2) (univ ×ˢ U) :=
      (contDiffOn_iteratedFDeriv_snd hU h j).continuousOn
    have hc : ContinuousOn (fun z : ℝ × RealFourSpace => ‖iteratedFDeriv ℝ j (fun y => F (z.1, y)) z.2 -
        iteratedFDeriv ℝ j (fun y => F (t₀, y)) z.2‖) (univ ×ˢ U) := by
      refine (hG.sub (hG.comp (continuous_const.prodMk continuous_snd).continuousOn ?_)).norm
      intro z hz; exact ⟨mem_univ _, hz.2⟩
    have hn := hc.isOpen_inter_preimage (isOpen_univ.prod hU) (isOpen_Iio (a := δ))
    have hsub : ({t₀} : Set ℝ) ×ˢ K ⊆ (univ ×ˢ U) ∩ (fun z : ℝ × RealFourSpace => ‖iteratedFDeriv ℝ j
        (fun y => F (z.1, y)) z.2 - iteratedFDeriv ℝ j (fun y => F (t₀, y)) z.2‖) ⁻¹' Iio δ := by
      rintro ⟨t, y⟩ ⟨ht, hy⟩
      rw [mem_singleton_iff] at ht
      subst ht
      refine ⟨⟨mem_univ _, hKU hy⟩, ?_⟩
      show ‖_ - _‖ < δ
      rw [sub_self, norm_zero]; exact hδ
    obtain ⟨u, v, hu, hv, htu, hKv, huv⟩ := generalized_tube_lemma isCompact_singleton hK hn hsub
    filter_upwards [hu.mem_nhds (htu rfl)] with t ht y hy
    have hm := (huv (Set.mk_mem_prod ht (hKv hy))).2
    simp only [mem_preimage, mem_Iio] at hm
    exact hm
  have hall := (Filter.eventually_all_finset (Finset.range (k + 1))).2 (fun j _ => hj j)
  filter_upwards [hall] with t ht y hy j hjk
  exact ht j (Finset.mem_range.2 (by omega)) y hy

theorem eventually_norm_iteratedFDeriv_sub_le_of_tendstoSmoothLocally {U : Set RealFourSpace} {f : ℕ → RealFourSpace → W} {g : RealFourSpace → W} (h : TendstoSmoothLocally atTop U f g)
    {K : Set RealFourSpace} (hK : IsCompact K) (hKU : K ⊆ U) (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ y ∈ K, ContDiffAt ℝ ∞ (f n) y ∧
      ∀ j ≤ k, ‖iteratedFDeriv ℝ j (f n) y - iteratedFDeriv ℝ j g y‖ ≤ δ := by
  have hc := fun x (hx : x ∈ K) => h.tendsto_iteratedFDeriv x (hKU hx) k
  choose! ρ hρ hcv using hc
  obtain ⟨T, hTK, hKT⟩ := hK.elim_nhds_subcover (fun x => ball x (ρ x))
    (fun x hx => ball_mem_nhds x (hρ x hx))
  have hall := (Filter.eventually_all_finset T).2 (fun x hx => hcv x (hTK x hx) δ hδ)
  filter_upwards [hall] with n hn y hy
  obtain ⟨x, hxT, hyx⟩ := mem_iUnion₂.1 (hKT hy)
  obtain ⟨h1, h2⟩ := hn x hxT
  exact ⟨h1.contDiffAt (isOpen_ball.mem_nhds hyx), fun j hj => h2 j hj y hyx⟩

end MonopoleEquations.DegreeHomotopyInvariance

namespace MonopoleEquations.DegreeHomotopyInvariance
open MonopoleEquations
variable {W W₁ W₂ : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W₁] [NormedSpace ℝ W₁]
  [NormedAddCommGroup W₂] [NormedSpace ℝ W₂]

theorem contDiffAt_nat_of_contDiffAt_infty {f : RealFourSpace → W} {x : RealFourSpace} (h : ContDiffAt ℝ ∞ f x) (j : ℕ) : ContDiffAt ℝ j f x :=
  h.of_le (by exact_mod_cast le_top)

theorem iteratedFDeriv_sub_apply_of_contDiffAt {f g : RealFourSpace → W} {x : RealFourSpace} (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) (j : ℕ) :
    iteratedFDeriv ℝ j (fun y => f y - g y) x = iteratedFDeriv ℝ j f x - iteratedFDeriv ℝ j g x :=
  iteratedFDeriv_sub_apply (contDiffAt_nat_of_contDiffAt_infty hf j) (contDiffAt_nat_of_contDiffAt_infty hg j)

theorem norm_iteratedFDeriv_add_le {f g : RealFourSpace → W} {x : RealFourSpace} (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun y => f y + g y) x‖ ≤ ‖iteratedFDeriv ℝ j f x‖ + ‖iteratedFDeriv ℝ j g x‖ := by
  rw [show (fun y => f y + g y) = f + g from rfl, iteratedFDeriv_add_apply (contDiffAt_nat_of_contDiffAt_infty hf j) (contDiffAt_nat_of_contDiffAt_infty hg j)]
  exact norm_add_le _ _

theorem norm_iteratedFDeriv_clm_comp_le (L : W₁ →L[ℝ] W) {f : RealFourSpace → W₁} {x : RealFourSpace} (hf : ContDiffAt ℝ ∞ f x) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun y => L (f y)) x‖ ≤ ‖L‖ * ‖iteratedFDeriv ℝ j f x‖ :=
  L.norm_iteratedFDeriv_comp_left hf (by exact_mod_cast le_top)

theorem norm_iteratedFDeriv_clm_comp_add_le (L₁ : W₁ →L[ℝ] W) (L₂ : W₂ →L[ℝ] W) {p : RealFourSpace → W₁} {q : RealFourSpace → W₂} {x : RealFourSpace}
    (hp : ContDiffAt ℝ ∞ p x) (hq : ContDiffAt ℝ ∞ q x) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun y => L₁ (p y) + L₂ (q y)) x‖ ≤
      ‖L₁‖ * ‖iteratedFDeriv ℝ j p x‖ + ‖L₂‖ * ‖iteratedFDeriv ℝ j q x‖ :=
  (norm_iteratedFDeriv_add_le (L₁.contDiff.contDiffAt.comp x hp) (L₂.contDiff.contDiffAt.comp x hq) j).trans
    (add_le_add (norm_iteratedFDeriv_clm_comp_le L₁ hp j) (norm_iteratedFDeriv_clm_comp_le L₂ hq j))

theorem norm_iteratedFDeriv_sub_sub_le {f₁ f₂ f₃ f₄ : RealFourSpace → W} {x : RealFourSpace} (h₁ : ContDiffAt ℝ ∞ f₁ x) (h₂ : ContDiffAt ℝ ∞ f₂ x)
    (h₃ : ContDiffAt ℝ ∞ f₃ x) (h₄ : ContDiffAt ℝ ∞ f₄ x) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun y => (f₁ y - f₂ y) - (f₃ y - f₄ y)) x‖ ≤
      ‖iteratedFDeriv ℝ j f₁ x - iteratedFDeriv ℝ j f₂ x‖ +
        ‖iteratedFDeriv ℝ j f₃ x - iteratedFDeriv ℝ j f₄ x‖ := by
  rw [iteratedFDeriv_sub_apply_of_contDiffAt (h₁.sub h₂) (h₃.sub h₄) j, iteratedFDeriv_sub_apply_of_contDiffAt h₁ h₂ j, iteratedFDeriv_sub_apply_of_contDiffAt h₃ h₄ j]
  exact norm_sub_le _ _

end MonopoleEquations.DegreeHomotopyInvariance

namespace MonopoleEquations.DegreeHomotopyInvariance
open MonopoleEquations
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
  [InnerProductSpace ℝ W']
def orthogonalSumInl (W W' : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
  [InnerProductSpace ℝ W'] : W →L[ℝ] OrthogonalSum W W' := orthogonalSumProd (ContinuousLinearMap.id ℝ W) 0
def orthogonalSumInr (W W' : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
  [InnerProductSpace ℝ W'] : W' →L[ℝ] OrthogonalSum W W' := orthogonalSumProd 0 (ContinuousLinearMap.id ℝ W')
theorem eq_orthogonalSumInl_add_orthogonalSumInr (w : OrthogonalSum W W') : w = orthogonalSumInl W W' w.fst + orthogonalSumInr W W' w.snd := by
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ W W').injective
  ext <;> simp [orthogonalSumInl, orthogonalSumInr, orthogonalSumProd]
end MonopoleEquations.DegreeHomotopyInvariance
