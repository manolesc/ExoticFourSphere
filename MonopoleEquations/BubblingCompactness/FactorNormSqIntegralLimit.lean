import MonopoleEquations.BubblingCompactness.ConcentrationCompactnessStatements
import MonopoleEquations.BubblingCompactness.SetIntegralUniformLimit
open scoped ContDiff Topology Manifold
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace IntegralLimitUniformConvergence

theorem abs_add_sub_le (x y z : ℝ) : |x + y - z| ≤ |x| + |y| + |z| := by
  rw [sub_eq_add_neg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  gcongr
  exact abs_add_le _ _

theorem tendstoUniformlyOn_mul {ι : Type} {l : Filter ι} {K : Set RealFourSpace} {a b : ι → RealFourSpace → ℝ} {a' b' : RealFourSpace → ℝ}
    (ha : TendstoUniformlyOn a a' l K) (hb : TendstoUniformlyOn b b' l K) {A B : ℝ}
    (hA : ∀ x ∈ K, |a' x| ≤ A) (hB : ∀ x ∈ K, |b' x| ≤ B) :
    TendstoUniformlyOn (fun n x => a n x * b n x) (fun x => a' x * b' x) l K := by
  rw [Metric.tendstoUniformlyOn_iff] at ha hb ⊢
  intro ε hε
  have hA0 : 0 ≤ |A| := abs_nonneg A
  have hB0 : 0 ≤ |B| := abs_nonneg B
  have hpos : 0 < |A| + |B| + 2 := by positivity
  set δ := min 1 (ε / (|A| + |B| + 2)) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (div_pos hε hpos)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ * (|A| + |B| + 2) ≤ ε := (le_div_iff₀ hpos).mp (min_le_right _ _)
  filter_upwards [ha δ hδ0, hb δ hδ0] with n h1 h2 x hx
  have e1 := h1 x hx; have e2 := h2 x hx
  rw [Real.dist_eq] at e1 e2 ⊢
  have hAx : |a' x| ≤ |A| := (hA x hx).trans (le_abs_self A)
  have hBx : |b' x| ≤ |B| := (hB x hx).trans (le_abs_self B)
  have k2 : |a' x * b' x - a n x * b n x| ≤ |a' x| * |b' x - b n x| + |a' x - a n x| * |b' x|
      + |a' x - a n x| * |b' x - b n x| := by
    calc |a' x * b' x - a n x * b n x|
        = |a' x * (b' x - b n x) + (a' x - a n x) * b' x - (a' x - a n x) * (b' x - b n x)| := by
          congr 1; ring
      _ ≤ _ := by
          refine (abs_add_sub_le _ _ _).trans (le_of_eq ?_)
          rw [abs_mul, abs_mul, abs_mul]
  calc |a' x * b' x - a n x * b n x|
      ≤ |A| * δ + δ * |B| + δ * δ := by
        refine k2.trans ?_
        gcongr
    _ ≤ δ * (|A| + |B| + 1) := by nlinarith
    _ < ε := by nlinarith

theorem tendsto_setIntegral_mul_mul_of_tendstoSmoothLocally [Fact TendstoSmoothLocallyProperties] {ι : Type} {l : Ultrafilter ι} {U K : Set RealFourSpace} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) {ψ : RealFourSpace → ℝ} (hψ : ContinuousOn ψ K)
    (hψ0 : ∀ x ∈ U, x ∉ K → ψ x = 0) {a b : ι → RealFourSpace → ℝ} {a' b' : RealFourSpace → ℝ}
    (ha : TendstoSmoothLocally (l : Filter ι) U a a') (hb : TendstoSmoothLocally (l : Filter ι) U b b') :
    Tendsto (fun n => ∫ x in U, ψ x * (a n x * b n x)) (l : Filter ι)
      (𝓝 (∫ x in U, ψ x * (a' x * b' x))) := by
  have ha1 := ((((Fact.out : TendstoSmoothLocallyProperties) ι RealFourSpace ℝ U a a').1 l ha).2.2.2.1 K hKU hK)
  have hb1 := ((((Fact.out : TendstoSmoothLocallyProperties) ι RealFourSpace ℝ U b b').1 l hb).2.2.2.1 K hKU hK)
  have hac : ContinuousOn a' K := (ha.contDiffOn.continuousOn).mono hKU
  have hbc : ContinuousOn b' K := (hb.contDiffOn.continuousOn).mono hKU
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn hac
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hbc
  refine tendsto_setIntegral_mul_of_tendstoUniformlyOn hU.measurableSet hK hKU hψ hψ0 (hac.mul hbc) ?_
    (tendstoUniformlyOn_mul ha1.1 hb1.1 (fun x hx => by simpa using hA x hx) (fun x hx => by simpa using hB x hx))
  filter_upwards [ha1.2, hb1.2] with n h1 h2
  obtain ⟨O, hO, hKO, hc⟩ := h1
  obtain ⟨O', hO', hKO', hc'⟩ := h2
  exact (hc.continuousOn.mono hKO).mul (hc'.continuousOn.mono hKO')

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V}

theorem tendsto_integral_factorNormSq_of_convergesAfterGauge [Fact GaugeInvariantsConverge] [Fact EquationsPassToSmoothLimit] [Fact TendstoSmoothLocallyProperties] (hP : P.IsQuaternionicUnitary) {ι : Type}
    {l : Ultrafilter ι} {D : ι → LocalConfiguration r s V} {g : ι → RealFourSpace → GaugeAmbientAlgebra r s} {D' : LocalConfiguration r s V}
    (hG : ConvergesAfterGauge P (l : Filter ι) D g D') {K : Set RealFourSpace} (hK : IsCompact K) (hKU : K ⊆ D'.domain)
    {ψ : RealFourSpace → ℝ} (hψ : ContinuousOn ψ K) (hψ0 : ∀ x ∈ D'.domain, x ∉ K → ψ x = 0) (f : GaugeFactor r s) :
    Tendsto (fun n => ∫ x in D'.domain, ψ x * (factorNormSq f (selfDualFieldStrength (D n).frame (D n).potential x) * (D n).frame.volumeDensity x))
        (l : Filter ι) (𝓝 (∫ x in D'.domain, ψ x * (factorNormSq f (selfDualFieldStrength D'.frame D'.potential x) * D'.frame.volumeDensity x))) ∧
      Tendsto (fun n => ∫ x in D'.domain, ψ x * (factorNormSq f (antiSelfDualFieldStrength (D n).frame (D n).potential x) * (D n).frame.volumeDensity x))
        (l : Filter ι) (𝓝 (∫ x in D'.domain, ψ x * (factorNormSq f (antiSelfDualFieldStrength D'.frame D'.potential x) * D'.frame.volumeDensity x))) := by
  have hinv := (Fact.out : GaugeInvariantsConverge) r s V P (fun _ => 0) hP ι l D g D' hG
  have hfac := hinv.2.2.2.2.2.1 f
  have hLim := (Fact.out : EquationsPassToSmoothLimit) r s V P (fun _ => 0) hP ι l (fun n => (D n).applyGaugeTransform P (g n)) D'
    hG.frame_isSmoothOn hG.tendsto_frame hG.tendsto_potential hG.tendsto_spinor
  have hvol : TendstoSmoothLocally (l : Filter ι) D'.domain (fun n => (D n).frame.volumeDensity) D'.frame.volumeDensity := hLim.2.2.2.2.2.1
  have hUo : IsOpen D'.domain := hvol.isOpen
  exact ⟨tendsto_setIntegral_mul_mul_of_tendstoSmoothLocally hUo hK hKU hψ hψ0 hfac.1 hvol, tendsto_setIntegral_mul_mul_of_tendstoSmoothLocally hUo hK hKU hψ hψ0 hfac.2 hvol⟩

end IntegralLimitUniformConvergence
end MonopoleEquations
