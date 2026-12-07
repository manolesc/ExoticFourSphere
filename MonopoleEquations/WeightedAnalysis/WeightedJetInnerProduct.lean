import MonopoleEquations.WeightedAnalysis.WeightedJetIntegrand
open scoped Topology ContDiff RealInnerProductSpace
open MeasureTheory Set Filter
noncomputable section
namespace MonopoleEquations
namespace WeightedJetInnerProduct
open WeightedPuncturedPlane

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem exists_symm_bilinear_eq_integral {S : Type} [AddCommGroup S] [Module ℝ S] {α : Type} [MeasurableSpace α]
    (μ : Measure α) (Φ : S → S → α → ℝ) (hi : ∀ u v, Integrable (Φ u v) μ)
    (hs : ∀ u v, Φ u v = Φ v u) (hadd : ∀ u u' v, Φ (u + u') v =ᵐ[μ] Φ u v + Φ u' v)
    (hsmul : ∀ (c : ℝ) u v, Φ (c • u) v =ᵐ[μ] c • Φ u v) :
    ∃ B : S →ₗ[ℝ] S →ₗ[ℝ] ℝ, (∀ u v, B u v = ∫ x, Φ u v x ∂μ) ∧ ∀ u v, B u v = B v u := by
  refine ⟨LinearMap.mk₂ ℝ (fun u v => ∫ x, Φ u v x ∂μ) ?_ ?_ ?_ ?_, fun u v => rfl, ?_⟩
  · intro u u' v
    rw [integral_congr_ae (hadd u u' v)]
    exact integral_add (hi u v) (hi u' v)
  · intro c u v
    rw [integral_congr_ae (hsmul c u v)]
    exact integral_smul c (Φ u v)
  · intro u v v'
    simp only [hs u]
    rw [integral_congr_ae (hadd v v' u)]
    exact integral_add (hi v u) (hi v' u)
  · intro c u v
    simp only [hs u]
    rw [integral_congr_ae (hsmul c v u)]
    exact integral_smul c (Φ v u)
  · intro u v
    simp only [LinearMap.mk₂_apply, hs u v]

theorem isRapidlyDecaying_val {σ : W →L[ℝ] W} (u : rapidEquivariantSubmodule σ) : IsRapidlyDecaying u.1 := u.2.1
theorem val_apply_zero {σ : W →L[ℝ] W} (u : rapidEquivariantSubmodule σ) : u.1 0 = 0 := u.2.2.1
theorem contDiffAt_val_of_mem_puncturedPlane {σ : W →L[ℝ] W} (u : rapidEquivariantSubmodule σ) {z : ℂ} (hz : z ∈ originComplement) : ContDiffAt ℝ ∞ u.1 z :=
  (isRapidlyDecaying_val u 0).contDiffOn.contDiffAt (isOpen_puncturedPlane.mem_nhds hz)

theorem weightedJetIntegrand_add_left_ae {σ : W →L[ℝ] W} (i : ℕ) (u u' v : rapidEquivariantSubmodule σ) :
    (fun z => weightedJetIntegrand i (u + u').1 v.1 z) =ᵐ[volume] (fun z => weightedJetIntegrand i u.1 v.1 z) + (fun z => weightedJetIntegrand i u'.1 v.1 z) := by
  filter_upwards [ae_mem_puncturedPlane] with z hz
  simp only [Pi.add_apply, Submodule.coe_add, weightedJetIntegrand]
  rw [scaledJetInner_add_left (contDiffAt_val_of_mem_puncturedPlane u hz) (contDiffAt_val_of_mem_puncturedPlane u' hz)]; ring

theorem weightedJetIntegrand_smul_left_ae {σ : W →L[ℝ] W} (i : ℕ) (c : ℝ) (u v : rapidEquivariantSubmodule σ) :
    (fun z => weightedJetIntegrand i (c • u).1 v.1 z) =ᵐ[volume] c • (fun z => weightedJetIntegrand i u.1 v.1 z) := by
  filter_upwards [ae_mem_puncturedPlane] with z hz
  simp only [Pi.smul_apply, Submodule.coe_smul, smul_eq_mul, weightedJetIntegrand]
  rw [scaledJetInner_smul_left c (contDiffAt_val_of_mem_puncturedPlane u hz)]; ring

theorem eq_zero_of_integral_weightedJetIntegrand_eq_zero [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] {σ : W →L[ℝ] W} (u : rapidEquivariantSubmodule σ)
    (h : ∫ z, weightedJetIntegrand 0 u.1 u.1 z = 0) : u = 0 := by
  have hae := (integral_eq_zero_iff_of_nonneg (fun z => weightedJetIntegrand_self_nonneg 0 u.1 z)
    (integrable_weightedJetIntegrand 0 (isRapidlyDecaying_val u) (isRapidlyDecaying_val u))).1 h
  have heq : EqOn (weightedJetIntegrand 0 u.1 u.1) 0 originComplement :=
    Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae hae) isOpen_puncturedPlane
      (continuousOn_weightedJetIntegrand (isRapidlyDecaying_val u 0).contDiffOn (isRapidlyDecaying_val u 0).contDiffOn 0) continuousOn_const
  apply Subtype.ext
  funext z
  show u.1 z = 0
  by_cases hz : z = 0
  · subst hz; exact val_apply_zero u
  · have h1 := heq (show z ∈ originComplement from hz)
    rw [weightedJetIntegrand_zero, Pi.zero_apply, div_eq_zero_iff] at h1
    rcases h1 with h1 | h1
    · exact inner_self_eq_zero.1 h1
    · exact absurd h1 (pow_ne_zero _ (lengthScale_pos z).ne')

theorem exists_isStandardScale [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] (σ : W →L[ℝ] W) : ∃ s : InnerProductScale (rapidEquivariantSubmodule σ), IsStandardScale s := by
  choose T hT hTs using fun i : ℕ => exists_symm_bilinear_eq_integral (S := rapidEquivariantSubmodule σ) volume (fun u v z => weightedJetIntegrand i u.1 v.1 z)
    (fun u v => integrable_weightedJetIntegrand i (isRapidlyDecaying_val u) (isRapidlyDecaying_val v)) (fun u v => funext fun z => weightedJetIntegrand_comm i _ _ z)
    (fun u u' v => weightedJetIntegrand_add_left_ae i u u' v) (fun c u v => weightedJetIntegrand_smul_left_ae i c u v)
  have hTnn : ∀ i (u : rapidEquivariantSubmodule σ), 0 ≤ T i u u := fun i u => by
    rw [hT]; exact integral_nonneg fun z => weightedJetIntegrand_self_nonneg i u.1 z
  let ip : ℕ → rapidEquivariantSubmodule σ →ₗ[ℝ] rapidEquivariantSubmodule σ →ₗ[ℝ] ℝ := fun k => ∑ i ∈ Finset.range (k + 1), T i
  have hip : ∀ k (u v : rapidEquivariantSubmodule σ), ip k u v = ∑ i ∈ Finset.range (k + 1), T i u v := by
    intro k u v; simp only [ip, LinearMap.sum_apply]
  let s : InnerProductScale (rapidEquivariantSubmodule σ) :=
    { innerForm := ip
      inner_symm := fun k u v => by rw [hip, hip]; exact Finset.sum_congr rfl fun i _ => hTs i u v
      inner_zero_self_nonneg := fun u => by rw [hip]; exact Finset.sum_nonneg fun i _ => hTnn i u
      eq_zero_of_inner_self_eq_zero := fun u h => by
        rw [hip, Finset.sum_range_one, hT] at h
        exact eq_zero_of_integral_weightedJetIntegrand_eq_zero u h
      inner_self_le_succ := fun k u => by
        rw [hip, hip, Finset.sum_range_succ _ (k + 1)]
        linarith [hTnn (k + 1) u] }
  refine ⟨s, ⟨fun u v => ?_, fun k => ?_⟩⟩
  · show ip 0 u v = _
    rw [hip, Finset.sum_range_one, hT]
    exact integral_congr_ae (Eventually.of_forall fun z => weightedJetIntegrand_zero u.1 v.1 z)
  · refine ⟨(k + 1) * 2 ^ k, by positivity, fun u => ⟨?_, ?_⟩⟩
    · show ip k u u ≤ _
      rw [hip]
      have hle : ∀ i ∈ Finset.range (k + 1), T i u u ≤ 2 ^ k * weightedNormSq k k u.1 := fun i hi => by
        rw [hT, weightedNormSq, ← integral_const_mul]
        exact integral_mono (integrable_weightedJetIntegrand i (isRapidlyDecaying_val u) (isRapidlyDecaying_val u))
          ((integrable_weightedNormIntegrand_natCast k (isRapidlyDecaying_val u)).const_mul _)
          fun z => weightedJetIntegrand_self_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) u.1 z
      calc _ ≤ ∑ _i ∈ Finset.range (k + 1), 2 ^ k * weightedNormSq k k u.1 := Finset.sum_le_sum hle
        _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    · show weightedNormSq k k u.1 ≤ _ * ip k u u
      rw [hip]
      have h1 : weightedNormSq k k u.1 ≤ 2 ^ k * T k u u := by
        rw [hT, weightedNormSq, ← integral_const_mul]
        exact integral_mono (integrable_weightedNormIntegrand_natCast k (isRapidlyDecaying_val u))
          ((integrable_weightedJetIntegrand k (isRapidlyDecaying_val u) (isRapidlyDecaying_val u)).const_mul _) fun z => weightedNormIntegrand_le_weightedJetIntegrand k u.1 z
      have h2 : T k u u ≤ ∑ i ∈ Finset.range (k + 1), T i u u :=
        Finset.single_le_sum (fun i _ => hTnn i u) (Finset.self_mem_range_succ k)
      have h3 : (2 : ℝ) ^ k ≤ (k + 1) * 2 ^ k :=
        le_mul_of_one_le_left (by positivity) (by have := (Nat.cast_nonneg k : (0 : ℝ) ≤ k); linarith)
      have h4 : 0 ≤ T k u u := hTnn k u
      have h5 : (0 : ℝ) ≤ 2 ^ k := by positivity
      nlinarith

end WeightedJetInnerProduct

theorem existsStandardScale_of_scaleFunctionsProperties [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] : ExistsStandardScale := by
  intro W _ _ _ σ
  exact WeightedJetInnerProduct.exists_isStandardScale σ

instance instFactStandardExistence [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] : Fact ExistsStandardScale := ⟨existsStandardScale_of_scaleFunctionsProperties⟩

end MonopoleEquations
