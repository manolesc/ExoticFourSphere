import MonopoleEquations.BubblingCompactness.RemovableSingularityAndBubbling
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace IntegralLimitAtoms

variable {r s : ℕ}

theorem continuousOn_coframe {e : Frame} {W : Set RealFourSpace} (he : e.IsSmoothOn W) : ContinuousOn e.coframe W := by
  intro x hx
  obtain ⟨L, hL⟩ := he.isInvertible x hx
  have h1 : ContinuousAt e x := (he.contDiffOn.continuousOn.continuousAt (he.isOpen.mem_nhds hx))
  have h2 : ContinuousAt ContinuousLinearMap.inverse (e x) := by
    rw [← hL]; exact (contDiffAt_map_inverse (n := 0) L).continuousAt
  exact (h2.comp h1).continuousWithinAt

theorem contDiffOn_basisVector {e : Frame} {W : Set RealFourSpace} (he : e.IsSmoothOn W) (i : Fin 4) :
    ContDiffOn ℝ ∞ (e.basisVector i) W :=
  he.contDiffOn.clm_apply contDiffOn_const

theorem continuousOn_directionalDeriv {e : Frame} {W : Set RealFourSpace} (he : e.IsSmoothOn W) {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : RealFourSpace → F} (hf : ContDiffOn ℝ ∞ f W) (i : Fin 4) :
    ContinuousOn (e.directionalDeriv i f) W :=
  (hf.continuousOn_fderiv_of_isOpen he.isOpen (by simp)).clm_apply (contDiffOn_basisVector he i).continuousOn

theorem continuousOn_structureCoeff {e : Frame} {W : Set RealFourSpace} (he : e.IsSmoothOn W) (i j k : Fin 4) :
    ContinuousOn (e.structureCoeff i j k) W := by
  have hl : ContinuousOn (fun y => VectorField.lieBracket ℝ (e.basisVector i) (e.basisVector j) y) W := by
    simp only [VectorField.lieBracket]
    exact (continuousOn_directionalDeriv he (contDiffOn_basisVector he j) i).sub (continuousOn_directionalDeriv he (contDiffOn_basisVector he i) j)
  exact (continuous_apply k).comp_continuousOn
    ((PiLp.continuous_ofLp 2 _).comp_continuousOn ((continuousOn_coframe he).clm_apply hl))

theorem continuousOn_fieldStrength_apply {e : Frame} {W : Set RealFourSpace} (he : e.IsSmoothOn W) {A : GaugePotential r s}
    (hA : ContDiffOn ℝ ∞ A W) (m n : Fin 4) : ContinuousOn (fun y => fieldStrength e A y m n) W := by
  have comp : ∀ j, ContDiffOn ℝ ∞ (fun z => A z j) W := fun j =>
    (piLpProj (InfinitesimalGaugeAlgebra r s) j).contDiff.comp_contDiffOn hA
  have cj : ∀ j, ContinuousOn (fun z => A z j) W := fun j => (comp j).continuousOn
  have hbr : ContinuousOn (fun y => InfinitesimalGaugeAlgebra.bracket (A y m) (A y n)) W :=
    (InfinitesimalGaugeAlgebra.bracket.continuous.comp_continuousOn (cj m)).clm_apply (cj n)
  have hs : ContinuousOn (fun y => ∑ k, e.structureCoeff m n k y • A y k) W :=
    continuousOn_finsetSum _ fun k _ => (continuousOn_structureCoeff he m n k).smul (cj k)
  exact (((continuousOn_directionalDeriv he (comp n) m).sub (continuousOn_directionalDeriv he (comp m) n)).add hbr).sub hs

theorem continuousOn_fieldStrength {e : Frame} {W : Set RealFourSpace} (he : e.IsSmoothOn W) {A : GaugePotential r s}
    (hA : ContDiffOn ℝ ∞ A W) : ContinuousOn (fieldStrength e A) W := by
  have : ∀ m, ContinuousOn (fun y => fieldStrength e A y m) W := fun m =>
    (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun n => continuousOn_fieldStrength_apply he hA m n)
  exact (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 this)

theorem continuous_factorNormSq (f : GaugeFactor r s) : Continuous (factorNormSq f : SelfDualTensor (InfinitesimalGaugeAlgebra r s) → ℝ) := by
  unfold factorNormSq factorInner
  refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun α _ => ?_
  have h : Continuous fun w : SelfDualTensor (InfinitesimalGaugeAlgebra r s) => w a α :=
    ((piLpProj ℝ α).comp (piLpProj (InfinitesimalGaugeAlgebra r s) a)).continuous
  split_ifs
  · exact h.mul h
  · exact continuous_const

theorem continuousOn_factorNormSq_selfDualFieldStrength (f : GaugeFactor r s) {e : Frame} {W : Set RealFourSpace} (he : e.IsSmoothOn W) {A : GaugePotential r s}
    (hA : ContDiffOn ℝ ∞ A W) : ContinuousOn (fun y => factorNormSq f (selfDualFieldStrength e A y)) W :=
  (continuous_factorNormSq f).comp_continuousOn ((selfDualComponents (InfinitesimalGaugeAlgebra r s)).continuous.comp_continuousOn (continuousOn_fieldStrength he hA))

theorem continuousOn_factorNormSq_antiSelfDualFieldStrength (f : GaugeFactor r s) {e : Frame} {W : Set RealFourSpace} (he : e.IsSmoothOn W) {A : GaugePotential r s}
    (hA : ContDiffOn ℝ ∞ A W) : ContinuousOn (fun y => factorNormSq f (antiSelfDualFieldStrength e A y)) W :=
  (continuous_factorNormSq f).comp_continuousOn ((antiSelfDualComponents (InfinitesimalGaugeAlgebra r s)).continuous.comp_continuousOn (continuousOn_fieldStrength he hA))

theorem det_ne_zero {e : Frame} {W : Set RealFourSpace} (he : e.IsSmoothOn W) {x : RealFourSpace} (hx : x ∈ W) :
    (e x).det ≠ 0 := by
  obtain ⟨L, hL⟩ := he.isInvertible x hx
  rw [← hL]
  exact (LinearEquiv.isUnit_det' L.toLinearEquiv).ne_zero

theorem continuousOn_volumeDensity {e : Frame} {W : Set RealFourSpace} (he : e.IsSmoothOn W) : ContinuousOn e.volumeDensity W :=
  ((ContinuousLinearMap.continuous_det.comp_continuousOn he.contDiffOn.continuousOn).abs).inv₀
    fun x hx => abs_ne_zero.2 (det_ne_zero he hx)

theorem continuous_of_continuousOn_of_eq_zero_off_closed {f : RealFourSpace → ℝ} {O C : Set RealFourSpace} (hO : IsOpen O) (hC : IsClosed C) (hCO : C ⊆ O)
    (hf : ContinuousOn f O) (h0 : ∀ y ∉ C, f y = 0) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  by_cases hy : y ∈ O
  · exact hf.continuousAt (hO.mem_nhds hy)
  · have hyC : y ∉ C := fun h => hy (hCO h)
    have : (fun _ => (0 : ℝ)) =ᶠ[𝓝 y] f :=
      Filter.eventually_of_mem (hC.isOpen_compl.mem_nhds hyC) fun z hz => (h0 z hz).symm
    exact continuousAt_const.congr this

theorem integrable_of_continuousOn_of_eq_zero_off_compact {f : RealFourSpace → ℝ} {O C : Set RealFourSpace} (hO : IsOpen O) (hC : IsCompact C) (hCO : C ⊆ O)
    (hf : ContinuousOn f O) (h0 : ∀ y ∉ C, f y = 0) : Integrable f :=
  (continuous_of_continuousOn_of_eq_zero_off_closed hO hC.isClosed hCO hf h0).integrable_of_hasCompactSupport (HasCompactSupport.intro hC h0)

theorem tendstoUniformlyOn_mul {ι : Type} {l : Filter ι} {K : Set RealFourSpace} (hK : IsCompact K) {a b : ι → RealFourSpace → ℝ}
    {α β : RealFourSpace → ℝ} (hα : ContinuousOn α K) (hβ : ContinuousOn β K) (ha : TendstoUniformlyOn a α l K)
    (hb : TendstoUniformlyOn b β l K) :
    TendstoUniformlyOn (fun n y => a n y * b n y) (fun y => α y * β y) l K := by
  obtain ⟨Ma, hMa⟩ := hK.exists_bound_of_continuousOn hα
  obtain ⟨Bβ, hβbound⟩ := hK.exists_bound_of_continuousOn hβ
  rw [Metric.tendstoUniformlyOn_iff] at ha hb ⊢
  intro ε hε
  set M := |Ma| + |Bβ| + 1 with hM
  have hMp : 0 < M := by positivity
  set δ := min 1 (ε / (4 * M)) with hδ
  have hδp : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ ≤ ε / (4 * M) := min_le_right _ _
  filter_upwards [ha δ hδp, hb δ hδp] with n hna hnb y hy
  have h1 := hna y hy
  have h2 := hnb y hy
  rw [Real.dist_eq] at h1 h2 ⊢
  have e1 : ‖α y‖ ≤ Ma := hMa y hy
  have e2 : ‖β y‖ ≤ Bβ := hβbound y hy
  rw [Real.norm_eq_abs] at e1 e2
  have key : α y * β y - a n y * b n y = (α y - a n y) * β y + a n y * (β y - b n y) := by ring
  rw [key]
  have ha' : |a n y| ≤ M := by
    have := abs_sub_abs_le_abs_sub (a n y) (α y)
    rw [abs_sub_comm] at this
    linarith [le_abs_self Ma, abs_nonneg Bβ]
  have hb' : |β y| ≤ M := by linarith [le_abs_self Bβ, abs_nonneg Ma]
  have t1 : |α y - a n y| * |β y| ≤ δ * M := mul_le_mul h1.le hb' (abs_nonneg _) hδp.le
  have t2 : |a n y| * |β y - b n y| ≤ M * δ := mul_le_mul ha' h2.le (abs_nonneg _) hMp.le
  have t3 : δ * M ≤ ε / 4 := by
    calc δ * M ≤ ε / (4 * M) * M := mul_le_mul_of_nonneg_right hδ2 hMp.le
      _ = ε / 4 := by field_simp
  calc |(α y - a n y) * β y + a n y * (β y - b n y)|
      ≤ |(α y - a n y) * β y| + |a n y * (β y - b n y)| := abs_add_le _ _
    _ = |α y - a n y| * |β y| + |a n y| * |β y - b n y| := by rw [abs_mul, abs_mul]
    _ < ε := by linarith

theorem tendsto_integral_mul_of_tendstoUniformlyOn {ι : Type} {l : Filter ι} {K : Set RealFourSpace} (hK : IsCompact K) {w : ι → RealFourSpace → ℝ}
    {w0 : RealFourSpace → ℝ} {ψ : RealFourSpace → ℝ} (hψ : Continuous ψ) (hψK : ∀ y ∉ K, ψ y = 0)
    (hu : TendstoUniformlyOn w w0 l K) (hint : ∀ᶠ n in l, Integrable (fun y => ψ y * w n y))
    (hint0 : Integrable (fun y => ψ y * w0 y)) :
    Tendsto (fun n => ∫ y, ψ y * w n y) l (𝓝 (∫ y, ψ y * w0 y)) := by
  obtain ⟨M, hM⟩ := hψ.bounded_above_of_compact_support (HasCompactSupport.intro hK hψK)
  set M' := |M| + 1 with hM'
  have hM'p : 0 < M' := by positivity
  set V := volume.real K with hVdef
  have hV : 0 ≤ V := measureReal_nonneg
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ := ε / (2 * (M' * (V + 1))) with hδ
  have hδp : 0 < δ := by positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hu δ hδp, hint] with n hn hi
  rw [Real.dist_eq, ← integral_sub hi hint0]
  have hz : ∀ y, y ∉ K → ψ y * w n y - ψ y * w0 y = 0 := fun y hy => by simp [hψK y hy]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  have hb : ∀ y ∈ K, ‖ψ y * w n y - ψ y * w0 y‖ ≤ M' * δ := by
    intro y hy
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
    have h1 : |w n y - w0 y| ≤ δ := by
      have := hn y hy; rw [Real.dist_eq, abs_sub_comm] at this; exact this.le
    have h2 : |ψ y| ≤ M' := by
      have := hM y; rw [Real.norm_eq_abs] at this; linarith [le_abs_self M]
    exact mul_le_mul h2 h1 (abs_nonneg _) hM'p.le
  have := norm_setIntegral_le_of_norm_le_const (hK.measure_lt_top (μ := volume)) hb
  rw [Real.norm_eq_abs] at this
  have hMδ_nonneg : 0 ≤ M' * δ := by positivity
  calc _ ≤ M' * δ * V := this
    _ ≤ M' * δ * (V + 1) := by nlinarith
    _ = ε / 2 := by rw [hδ]; field_simp
    _ < ε := by linarith

def ballBump (ρ : ℝ) (z y : RealFourSpace) : ℝ := max 0 (min 1 (2 - dist y z / ρ))

theorem continuous_ballBump (ρ : ℝ) (z : RealFourSpace) : Continuous (ballBump ρ z) := by
  unfold ballBump; fun_prop

theorem ballBump_eq_one {ρ : ℝ} (hρ : 0 < ρ) {z y : RealFourSpace} (h : dist y z ≤ ρ) : ballBump ρ z y = 1 := by
  unfold ballBump
  have : dist y z / ρ ≤ 1 := (div_le_one hρ).2 h
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

theorem ballBump_eq_zero {ρ : ℝ} (hρ : 0 < ρ) {z y : RealFourSpace} (h : 2 * ρ ≤ dist y z) : ballBump ρ z y = 0 := by
  unfold ballBump
  have : 2 ≤ dist y z / ρ := (le_div_iff₀ hρ).2 h
  exact max_eq_left (le_trans (min_le_right _ _) (by linarith))

end IntegralLimitAtoms
end MonopoleEquations
