import MonopoleEquations.LinearizationLimits.UnitQuaternionLogarithm
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations.SmallStabilizerLogarithm
variable {r s : ℕ}

theorem norm_fst_eq_one_of_mem_unitary {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) (i : Fin r) : ‖g.1 i‖ = 1 := by
  have h := congrArg (fun x : GaugeAmbientAlgebra r s => x.1 i) (Unitary.star_mul_self_of_mem hg)
  change star (g.1 i) * g.1 i = 1 at h
  rw [Quaternion.star_mul_self] at h
  have h2 : Quaternion.normSq (g.1 i) = 1 := by
    have := congrArg (fun q : ℍ => q.re) h; simpa using this
  rw [Quaternion.normSq_eq_norm_mul_self] at h2
  nlinarith [norm_nonneg (g.1 i)]

theorem norm_snd_apply_eq_one_of_mem_unitary {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) (j : Fin s) : ‖g.2 j‖ = 1 := by
  have h := congrArg (fun x : GaugeAmbientAlgebra r s => x.2 j) (Unitary.star_mul_self_of_mem hg)
  change star (g.2 j) * g.2 j = 1 at h
  rw [Complex.star_def, Complex.conj_mul'] at h
  have h2 : ‖g.2 j‖ ^ 2 = 1 := by exact_mod_cast h
  nlinarith [norm_nonneg (g.2 j)]

theorem exp_fst_apply (x : GaugeAmbientAlgebra r s) (i : Fin r) : (NormedSpace.exp x).1 i = NormedSpace.exp (x.1 i) :=
  NormedSpace.map_exp_of_mem_ball (𝕂 := ℝ) ((Pi.evalRingHom (fun _ : Fin r => ℍ) i).comp (RingHom.fst _ _))
    ((continuous_apply i).comp continuous_fst) x
    ((NormedSpace.expSeries_radius_eq_top ℝ (GaugeAmbientAlgebra r s)).symm ▸ edist_lt_top _ _)

theorem exp_snd_apply (x : GaugeAmbientAlgebra r s) (j : Fin s) : (NormedSpace.exp x).2 j = NormedSpace.exp (x.2 j) :=
  NormedSpace.map_exp_of_mem_ball (𝕂 := ℝ) ((Pi.evalRingHom (fun _ : Fin s => ℂ) j).comp (RingHom.snd _ _))
    ((continuous_apply j).comp continuous_snd) x
    ((NormedSpace.expSeries_radius_eq_top ℝ (GaugeAmbientAlgebra r s)).symm ▸ edist_lt_top _ _)

def realPartOnFactors (h : GaugeAmbientAlgebra r s) : GaugeFactor r s → ℝ := Sum.elim (fun i => (h.1 i).re) (fun j => (h.2 j).re)

theorem realPartOnFactors_eq_of_realPart_eq {h h' : GaugeAmbientAlgebra r s} (e : realPart h = realPart h') : realPartOnFactors h = realPartOnFactors h' := by
  funext f; rcases f with i | j
  · have := congrArg (fun x : GaugeAmbientAlgebra r s => (x.1 i).re) e; simpa [realPart, realPartOnFactors] using this
  · have := congrArg (fun x : GaugeAmbientAlgebra r s => (x.2 j).re) e; simpa [realPart, realPartOnFactors] using this

theorem exp_toGaugeAlgebra_ofGaugeAlgebra_mul_eq_self {h : GaugeAmbientAlgebra r s} (hh : h ∈ unitary (GaugeAmbientAlgebra r s)) (hre : ∀ f, -1 < realPartOnFactors h f)
    (c : GaugeFactor r s → ℝ) (hc : ∀ f, c f = arccosDivSqrtOneSubSq (realPartOnFactors h f)) :
    NormedSpace.exp (InfinitesimalGaugeAlgebra.toGaugeAlgebra (InfinitesimalGaugeAlgebra.ofGaugeAlgebra (centralOfReal c * h))) = h := by
  rw [toGaugeAlgebra_ofGaugeAlgebra, realPart_centralOfReal_mul, ← mul_sub]
  refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
  · rw [exp_fst_apply]
    change NormedSpace.exp (((c (Sum.inl i) : ℝ) : ℍ) * (h.1 i - ((h.1 i).re : ℍ))) = h.1 i
    rw [hc]; exact quaternion_exp_scaled_im_eq_self _ (norm_fst_eq_one_of_mem_unitary hh i) (hre (Sum.inl i))
  · rw [exp_snd_apply]
    change NormedSpace.exp (((c (Sum.inr j) : ℝ) : ℂ) * (h.2 j - ((h.2 j).re : ℂ))) = h.2 j
    rw [hc]; exact complex_exp_scaled_im_eq_self _ (norm_snd_apply_eq_one_of_mem_unitary hh j) (hre (Sum.inr j))

theorem abs_ofGaugeAlgebra_centralOfReal_mul_apply_le {h : GaugeAmbientAlgebra r s} (hh : h ∈ unitary (GaugeAmbientAlgebra r s)) (c : GaugeFactor r s → ℝ)
    (hc : ∀ f, c f = arccosDivSqrtOneSubSq (realPartOnFactors h f)) (α : GaugeAlgebraBasisIndex r s) :
    |InfinitesimalGaugeAlgebra.ofGaugeAlgebra (centralOfReal c * h) α| ≤ Real.arccos (realPartOnFactors h α.factor) := by
  rcases α with ⟨i, k⟩ | j
  · rw [ofGaugeAlgebra_inl]
    change |imCoords (((c (Sum.inl i) : ℝ) : ℍ) * h.1 i) k| ≤ Real.arccos (realPartOnFactors h (Sum.inl i))
    have hn := quaternion_sq_coords_sum_eq_one_of_norm_eq_one _ (norm_fst_eq_one_of_mem_unitary hh i)
    have hb : ∀ y : ℝ, y ^ 2 ≤ 1 - (h.1 i).re ^ 2 →
        |c (Sum.inl i) * y| ≤ Real.arccos (realPartOnFactors h (Sum.inl i)) := by
      intro y hy
      rw [abs_mul, abs_of_nonneg (by rw [hc]; exact arccosDivSqrtOneSubSq_nonneg _)]
      calc c (Sum.inl i) * |y| ≤ c (Sum.inl i) * Real.sqrt (1 - (h.1 i).re ^ 2) :=
            mul_le_mul_of_nonneg_left (Real.abs_le_sqrt hy) (by rw [hc]; exact arccosDivSqrtOneSubSq_nonneg _)
        _ ≤ _ := by rw [hc]; exact arccosDivSqrtOneSubSq_mul_sqrt_le_arccos _
    fin_cases k
    · simpa [imCoords] using hb _ (by nlinarith)
    · simpa [imCoords] using hb _ (by nlinarith)
    · simpa [imCoords] using hb _ (by nlinarith)
  · rw [ofGaugeAlgebra_inr]
    change |(((c (Sum.inr j) : ℝ) : ℂ) * h.2 j).im| ≤ Real.arccos (realPartOnFactors h (Sum.inr j))
    have hn := complex_re_sq_add_im_sq_eq_one _ (norm_snd_apply_eq_one_of_mem_unitary hh j)
    rw [show (((c (Sum.inr j) : ℝ) : ℂ) * h.2 j).im = c (Sum.inr j) * (h.2 j).im by simp, abs_mul,
      abs_of_nonneg (by rw [hc]; exact arccosDivSqrtOneSubSq_nonneg _)]
    calc c (Sum.inr j) * |(h.2 j).im| ≤ c (Sum.inr j) * Real.sqrt (1 - (h.2 j).re ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.abs_le_sqrt (by nlinarith)) (by rw [hc]; exact arccosDivSqrtOneSubSq_nonneg _)
      _ ≤ _ := by rw [hc]; exact arccosDivSqrtOneSubSq_mul_sqrt_le_arccos _

theorem norm_le_sum_abs_apply {ι : Type} [Fintype ι] (x : EuclideanSpace ℝ ι) : ‖x‖ ≤ ∑ i, |x i| := by
  rw [EuclideanSpace.norm_eq]
  apply Real.sqrt_le_iff.mpr
  refine ⟨Finset.sum_nonneg fun i _ => abs_nonneg _, ?_⟩
  simp only [Real.norm_eq_abs]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => abs_nonneg _

theorem norm_ofGaugeAlgebra_centralOfReal_mul_le {h : GaugeAmbientAlgebra r s} (hh : h ∈ unitary (GaugeAmbientAlgebra r s)) (c : GaugeFactor r s → ℝ)
    (hc : ∀ f, c f = arccosDivSqrtOneSubSq (realPartOnFactors h f)) (η : ℝ) (hη : ∀ f, Real.arccos (realPartOnFactors h f) ≤ η) :
    ‖InfinitesimalGaugeAlgebra.ofGaugeAlgebra (centralOfReal c * h)‖ ≤ Fintype.card (GaugeAlgebraBasisIndex r s) * η := by
  refine (norm_le_sum_abs_apply _).trans ?_
  calc ∑ α, |InfinitesimalGaugeAlgebra.ofGaugeAlgebra (centralOfReal c * h) α| ≤ ∑ _α : GaugeAlgebraBasisIndex r s, η :=
        Finset.sum_le_sum fun α _ => (abs_ofGaugeAlgebra_centralOfReal_mul_apply_le hh c hc α).trans (hη _)
    _ = _ := by simp

end MonopoleEquations.SmallStabilizerLogarithm
