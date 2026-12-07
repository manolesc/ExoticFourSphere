import MonopoleEquations.BubbleTreeModels.BubbleTreeConvergence
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace SampleFunctionalConvergence

theorem le_half_mul_sq_add_inv {w δ : ℝ} (hδ : 0 < δ) : w ≤ (δ * w ^ 2 + δ⁻¹) / 2 := by
  have h : 0 ≤ (δ * w - 1) ^ 2 := sq_nonneg _
  have h2 : δ * w ≤ (δ * (δ * w ^ 2) + 1) / 2 := by nlinarith
  have : δ * w ≤ δ * ((δ * w ^ 2 + δ⁻¹) / 2) := by
    rw [mul_div_assoc', mul_add, mul_inv_cancel₀ hδ.ne']; linarith
  exact le_of_mul_le_mul_left this hδ

theorem abs_setIntegral_le_of_integral_sq_le {R K : Set RealFourSpace} (hRK : R ⊆ K) (hR : MeasurableSet R) (hKf : volume K < ⊤)
    {f w : RealFourSpace → ℝ} {B δ : ℝ} (hδ : 0 < δ) (hfm : AEStronglyMeasurable f (volume.restrict K))
    (hw : ∀ᵐ z ∂(volume.restrict K), |f z| ≤ w z)
    (hL2 : IntegrableOn (fun z => w z ^ 2) K) (hB : ∫ z in K, w z ^ 2 ≤ B) :
    IntegrableOn f K ∧ |∫ z in R, f z| ≤ (δ * B + (volume R).toReal / δ) / 2 := by
  have hKfin : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hKf.ne
  have hint : IntegrableOn f K := by
    refine Integrable.mono' ((hL2.const_mul δ).add (integrable_const (δ⁻¹)) |>.div_const 2) hfm ?_
    filter_upwards [hw] with z hz
    rw [Real.norm_eq_abs]
    exact hz.trans (le_half_mul_sq_add_inv hδ)
  refine ⟨hint, ?_⟩
  have hRf : volume R < ⊤ := (measure_mono hRK).trans_lt hKf
  have hwR : ∀ᵐ z ∂(volume.restrict R), |f z| ≤ w z := ae_restrict_of_ae_restrict_of_subset hRK hw
  calc |∫ z in R, f z| ≤ ∫ z in R, |f z| := abs_integral_le_integral_abs
    _ ≤ ∫ z in R, (δ * w z ^ 2 + δ⁻¹) / 2 := by
        refine integral_mono_ae (hint.mono_set hRK).abs ?_ ?_
        · exact (((hL2.mono_set hRK).const_mul δ).add (integrableOn_const hRf.ne)).div_const 2
        · filter_upwards [hwR] with z hz; exact hz.trans (le_half_mul_sq_add_inv hδ)
    _ = (δ * ∫ z in R, w z ^ 2) / 2 + (volume R).toReal * δ⁻¹ / 2 := by
        rw [integral_div, integral_add ((hL2.mono_set hRK).const_mul δ) (integrableOn_const hRf.ne),
          integral_const_mul, setIntegral_const, smul_eq_mul, measureReal_def]
        ring
    _ ≤ (δ * B) / 2 + (volume R).toReal * δ⁻¹ / 2 := by
        gcongr
        refine (setIntegral_mono_set hL2 (Eventually.of_forall fun z => sq_nonneg _) ?_).trans hB
        exact Eventually.of_forall hRK
    _ = (δ * B + (volume R).toReal / δ) / 2 := by ring

def farFromFinset (F : Finset RealFourSpace) (η : ℝ) : Set RealFourSpace := {z | ∀ x ∈ F, η ≤ dist z x}

theorem isClosed_farFromFinset (F : Finset RealFourSpace) (η : ℝ) : IsClosed (farFromFinset F η) := by
  have : farFromFinset F η = ⋂ x ∈ F, {z | η ≤ dist z x} := by ext z; simp [farFromFinset]
  rw [this]
  exact isClosed_biInter fun x _ => isClosed_le continuous_const (continuous_id.dist continuous_const)

theorem exists_volume_diff_farFromFinset_le (F : Finset RealFourSpace) (K : Set RealFourSpace) : ∀ ε > 0, ∃ η > 0, (volume (K \ farFromFinset F η)).toReal ≤ ε := by
  intro ε hε
  have hb : volume (ball (0 : RealFourSpace) 1) < ⊤ := measure_ball_lt_top
  set c := (volume (ball (0 : RealFourSpace) 1)).toReal
  have hc : 0 ≤ c := ENNReal.toReal_nonneg
  set N := (F.card : ℝ)
  obtain ⟨η, hη, hη1, hsmall⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ N * (η ^ 4 * c) ≤ ε := by
    refine ⟨min 1 (ε / (N * c + 1)), lt_min one_pos (div_pos hε (by positivity)), min_le_left _ _, ?_⟩
    set η := min 1 (ε / (N * c + 1))
    have h0 : 0 ≤ η := le_min zero_le_one (div_pos hε (by positivity)).le
    have h1 : η ^ 4 ≤ η := by
      have : η ≤ 1 := min_le_left _ _
      calc η ^ 4 = η * η ^ 3 := by ring
        _ ≤ η * 1 := by gcongr; exact pow_le_one₀ h0 this
        _ = η := mul_one η
    have h2 : η ≤ ε / (N * c + 1) := min_le_right _ _
    have hNc : 0 ≤ N * c := by positivity
    calc N * (η ^ 4 * c) = η ^ 4 * (N * c) := by ring
      _ ≤ η * (N * c) := by gcongr
      _ ≤ ε / (N * c + 1) * (N * c + 1) := by gcongr; linarith
      _ = ε := div_mul_cancel₀ _ (by positivity)
  refine ⟨η, hη, ?_⟩
  have hsub : K \ farFromFinset F η ⊆ ⋃ x ∈ F, ball x η := by
    intro z hz
    simp only [farFromFinset, mem_diff, mem_setOf_eq, not_forall, not_le] at hz
    obtain ⟨x, hx, hd⟩ := hz.2
    exact mem_biUnion hx hd
  have hball : ∀ x : RealFourSpace, volume (ball x η) = ENNReal.ofReal (η ^ 4) * volume (ball (0 : RealFourSpace) 1) := by
    intro x
    rw [Measure.addHaar_ball _ _ hη.le, finrank_euclideanSpace, Fintype.card_fin]
  have hle : volume (K \ farFromFinset F η) ≤ ∑ x ∈ F, volume (ball x η) :=
    (measure_mono hsub).trans (measure_biUnion_finset_le F _)
  have hfin : ∑ x ∈ F, volume (ball x η) < ⊤ := ENNReal.sum_lt_top.2 fun x _ => measure_ball_lt_top
  calc (volume (K \ farFromFinset F η)).toReal ≤ (∑ x ∈ F, volume (ball x η)).toReal :=
        ENNReal.toReal_mono hfin.ne hle
    _ = N * (η ^ 4 * c) := by
        rw [ENNReal.toReal_sum fun x _ => measure_ball_lt_top.ne]
        simp only [hball, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : (0:ℝ) ≤ η ^ 4)]
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ε := hsmall

theorem tendsto_integral_of_integral_sq_le_of_tendsto_off_finset [Fact TendstoIntegralOfContinuousConvergence] {ι : Type} (l : Ultrafilter ι) {K : Set RealFourSpace} (hK : IsCompact K) (F : Finset RealFourSpace)
    {G : Set RealFourSpace} (hG : IsOpen G) (hKG : volume (K \ G) = 0)
    {f w : ι → RealFourSpace → ℝ} {f₀ w₀ : RealFourSpace → ℝ} {B : ℝ}
    (hfK : ∀ᶠ n in (l : Filter ι), ∀ z ∉ K, f n z = 0) (hf₀K : ∀ z ∉ K, f₀ z = 0)
    (hm : ∀ᶠ n in (l : Filter ι), AEStronglyMeasurable (f n) (volume.restrict K))
    (hm₀ : AEStronglyMeasurable f₀ (volume.restrict K))
    (hw : ∀ᶠ n in (l : Filter ι), ∀ᵐ z ∂(volume.restrict K), |f n z| ≤ w n z)
    (hw₀ : ∀ᵐ z ∂(volume.restrict K), |f₀ z| ≤ w₀ z)
    (hL2 : ∀ᶠ n in (l : Filter ι), IntegrableOn (fun z => w n z ^ 2) K ∧ ∫ z in K, w n z ^ 2 ≤ B)
    (hL2₀ : IntegrableOn (fun z => w₀ z ^ 2) K ∧ ∫ z in K, w₀ z ^ 2 ≤ B)
    (hloc : ∀ η > 0, ∃ D, ∀ᶠ n in (l : Filter ι), ∀ z ∈ K ∩ farFromFinset F η, |f n z| ≤ D)
    (hc₀ : ContinuousOn f₀ (K ∩ G))
    (hconv : ∀ (z : ι → RealFourSpace) (z₀ : RealFourSpace), z₀ ∈ K ∩ G → (∀ n, z n ∈ K) → Tendsto z l (𝓝 z₀) →
      Tendsto (fun n => f n (z n)) l (𝓝 (f₀ z₀))) :
    Tendsto (fun n => ∫ z, f n z) l (𝓝 (∫ z, f₀ z)) := by
  have hKf : volume K < ⊤ := hK.measure_lt_top
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have eK : ∀ u : RealFourSpace → ℝ, (∀ z ∉ K, u z = 0) → ∫ z, u z = ∫ z in K, u z := fun u hu =>
    (setIntegral_eq_integral_of_forall_compl_eq_zero hu).symm
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ := ε / (6 * (|B| + 1)) with hδdef
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨η, hη, hν⟩ := exists_volume_diff_farFromFinset_le F K (δ * ε / 3) (by positivity)
  have hKη : IsCompact (K ∩ farFromFinset F η) := hK.inter_right (isClosed_farFromFinset F η)
  have hfm : MeasurableSet (farFromFinset F η) := (isClosed_farFromFinset F η).measurableSet
  obtain ⟨D, hD⟩ := hloc η hη
  have hmain : Tendsto (fun n => ∫ z in (K ∩ farFromFinset F η), f n z) l (𝓝 (∫ z in (K ∩ farFromFinset F η), f₀ z)) := by
    refine (Fact.out : TendstoIntegralOfContinuousConvergence) ι RealFourSpace ℝ volume l (K ∩ farFromFinset F η) G f f₀ D hKη hG
      (measure_mono_null (diff_subset_diff_left inter_subset_left) hKG)
      (hc₀.mono (inter_subset_inter_left _ inter_subset_left)) ?_ ?_
    · filter_upwards [hm, hD] with n hn hDn
      exact ⟨hn.mono_measure (Measure.restrict_mono inter_subset_left le_rfl),
        fun θ hθ => by rw [Real.norm_eq_abs]; exact hDn θ hθ⟩
    · intro θ θ₀ h0 hθ ht
      exact hconv θ θ₀ ⟨h0.1.1, h0.2⟩ (fun n => (hθ n).1) ht
  have hsmall : ∀ {u v : RealFourSpace → ℝ}, AEStronglyMeasurable u (volume.restrict K) →
      (∀ᵐ z ∂(volume.restrict K), |u z| ≤ v z) → IntegrableOn (fun z => v z ^ 2) K →
      ∫ z in K, v z ^ 2 ≤ B →
      IntegrableOn u K ∧ |∫ z in K \ farFromFinset F η, u z| ≤ ε / 4 := by
    intro u v hu huv hv2 hvB
    obtain ⟨h1, h2⟩ := abs_setIntegral_le_of_integral_sq_le (R := K \ farFromFinset F η) diff_subset (hKm.diff hfm) hKf hδ hu huv hv2
      (hvB.trans (le_abs_self B))
    refine ⟨h1, h2.trans ?_⟩
    have e1 : δ * |B| ≤ ε / 6 := by
      rw [hδdef, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [abs_nonneg B]
    have e2 : (volume (K \ farFromFinset F η)).toReal / δ ≤ ε / 3 := by
      rw [div_le_iff₀ hδ]; linarith
    linarith
  have split : ∀ u : RealFourSpace → ℝ, IntegrableOn u K →
      ∫ z in K, u z = (∫ z in (K ∩ farFromFinset F η), u z) + ∫ z in K \ farFromFinset F η, u z := fun u hu =>
    (integral_inter_add_diff hfm hu).symm
  obtain ⟨hi₀, hs₀⟩ := hsmall hm₀ hw₀ hL2₀.1 hL2₀.2
  filter_upwards [Metric.tendsto_nhds.1 hmain (ε / 3) (by positivity), hfK, hm, hw, hL2] with
    n hn hfKn hmn hwn hL2n
  obtain ⟨hin, hsn⟩ := hsmall hmn hwn hL2n.1 hL2n.2
  rw [eK _ hfKn, eK _ hf₀K, split _ hin, split _ hi₀, Real.dist_eq]
  rw [Real.dist_eq] at hn
  have key : ∀ a b c d : ℝ, |a - c| < ε / 3 → |b| ≤ ε / 4 → |d| ≤ ε / 4 → |a + b - (c + d)| < ε := by
    intro a b c d h1 h2 h3
    have a1 := abs_lt.1 h1
    have a2 := abs_le.1 h2
    have a3 := abs_le.1 h3
    rw [abs_lt]
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]
  exact key _ _ _ _ hn hsn hs₀

end SampleFunctionalConvergence
end MonopoleEquations
