import FourManifoldQuotient.TubeShearCutoffs.CutoffShearAndTubeProperties

open scoped Topology ContDiff
open Set Metric Complex

noncomputable section
namespace FourManifoldQuotient
namespace VerticalTubeChart

def radialFactor (k : Parameters) (f : ℂ) : ℝ := Real.exp (-k.neckLength) * Real.sqrt (k.interpolatedNorm f)

def baseCoordinate (g : ComplexTwoSpace → ℂ) (u : ComplexTwoSpace) : ℂ := g (u.1, rulingCoordinate u)

def tubeChartLeftInverse (k : Parameters) (g : ComplexTwoSpace → ℂ) (u : ComplexTwoSpace) : ComplexTwoSpace := (u.1 / (radialFactor k (baseCoordinate g u) : ℂ), baseCoordinate g u)

theorem contDiffAt_complex_div {f g : ComplexTwoSpace → ℂ} {v : ComplexTwoSpace} (hf : ContDiffAt ℝ ∞ f v) (hg : ContDiffAt ℝ ∞ g v)
    (h : g v ≠ 0) : ContDiffAt ℝ ∞ (fun u => f u / g u) v := by
  simpa [div_eq_mul_inv] using hf.mul (hg.inv h)

theorem contDiffAt_ofReal_comp {f : ComplexTwoSpace → ℝ} {v : ComplexTwoSpace} (hf : ContDiffAt ℝ ∞ f v) :
    ContDiffAt ℝ ∞ (fun u => ((f u : ℝ) : ℂ)) v :=
  Complex.ofRealCLM.contDiff.contDiffAt.comp v hf

theorem verticalTubeRadius_pos (hB : BasicCutoffProperties) (k : Parameters) (hc : 0 < k.cutoffRadius) (hc4 : k.cutoffRadius < 1 / 4) (f : ℂ) (hf : f ≠ 1) :
    0 < radialFactor k f :=
  mul_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (hB.interpolatedNorm_pos k f hc hc4 hf))

theorem contDiffAt_verticalTubeRadius_comp (hB : BasicCutoffProperties) (k : Parameters) (hc : 0 < k.cutoffRadius) (hc4 : k.cutoffRadius < 1 / 4) {h : ComplexTwoSpace → ℂ} {v : ComplexTwoSpace}
    (hh : ContDiffAt ℝ ∞ h v) (h1 : h v ≠ 1) :
    ContDiffAt ℝ ∞ (fun u => ((radialFactor k (h u) : ℝ) : ℂ)) v := by
  apply contDiffAt_ofReal_comp
  have hL : ContDiffAt ℝ ∞ (fun u => k.interpolatedNorm (h u)) v := (hB.contDiffAt_interpolatedNorm k (h v) hc hc4 h1).comp v hh
  exact contDiffAt_const.mul (hL.sqrt (hB.interpolatedNorm_pos k (h v) hc hc4 h1).ne')

theorem verticalTube_eq (k : Parameters) : k.verticalTube = fun p : ComplexTwoSpace =>
    (p.1 * ((radialFactor k p.2 : ℝ) : ℂ), -2 * (2 * (1 - p.2) - (k.cutoffNearOne p.2 : ℂ) * (p.1 * ((radialFactor k p.2 : ℝ) : ℂ)) * (1 + p.2)) /
      ((p.1 * ((radialFactor k p.2 : ℝ) : ℂ)) * (4 * p.2 + (k.cutoffNearOne p.2 : ℂ) * (p.1 * ((radialFactor k p.2 : ℝ) : ℂ)) * (1 + p.2)))) := rfl

theorem isOpen_chartDomain_vertical : IsOpen (TubeFace.chartDomain .vertical) := by
  have e : TubeFace.chartDomain .vertical = {p : ComplexTwoSpace | p.1 ≠ 0} ∩ {p : ComplexTwoSpace | ‖p.1‖ < Real.exp tubeRadialLength} ∩ {p : ComplexTwoSpace | p.2 ≠ 0} ∩
      {p : ComplexTwoSpace | p.2 ≠ 1} := by
    ext p; simp [TubeFace.chartDomain, TubeFace.thirdPuncture, and_assoc]
  rw [e]
  refine ((((isOpen_ne_fun continuous_fst continuous_const).inter
    (isOpen_lt (by fun_prop) continuous_const)).inter
    (isOpen_ne_fun continuous_snd continuous_const)).inter
    (isOpen_ne_fun continuous_snd continuous_const))

theorem contDiffAt_rulingCoordinate {v : ComplexTwoSpace} (h : v.1 * v.2 ≠ 1) : ContDiffAt ℝ ∞ rulingCoordinate v := by
  have : ContDiffAt ℝ ∞ (fun u : ComplexTwoSpace => 1 - u.1 * u.2) v :=
    contDiffAt_const.sub (contDiffAt_fst.mul contDiffAt_snd)
  exact this.inv (sub_ne_zero.mpr (Ne.symm h))

theorem contDiffAt_verticalTube (hB : BasicCutoffProperties) (k : Parameters) (hc : 0 < k.cutoffRadius) (hc4 : k.cutoffRadius < 1 / 4) {v : ComplexTwoSpace}
    (hv : v ∈ TubeFace.chartDomain .vertical) (hne : 4 * v.2 + (k.cutoffNearOne v.2 : ℂ) * (k.verticalTube v).1 * (1 + v.2) ≠ 0) :
    ContDiffAt ℝ ∞ k.verticalTube v := by
  obtain ⟨hN0, -, -, hf1⟩ := hv
  have hf1' : v.2 ≠ 1 := hf1
  have hr := contDiffAt_verticalTubeRadius_comp hB k hc hc4 (h := fun u : ComplexTwoSpace => u.2) contDiffAt_snd hf1'
  have hx : ContDiffAt ℝ ∞ (fun p : ComplexTwoSpace => p.1 * ((radialFactor k p.2 : ℝ) : ℂ)) v := contDiffAt_fst.mul hr
  have hχ : ContDiffAt ℝ ∞ (fun p : ComplexTwoSpace => ((k.cutoffNearOne p.2 : ℝ) : ℂ)) v :=
    contDiffAt_ofReal_comp ((hB.contDiff_cutoffNearOne k).contDiffAt.comp v contDiffAt_snd)
  have he : ContDiffAt ℝ ∞ (fun p : ComplexTwoSpace => (k.cutoffNearOne p.2 : ℂ) * (p.1 * ((radialFactor k p.2 : ℝ) : ℂ)) * (1 + p.2)) v :=
    (hχ.mul hx).mul (contDiffAt_const.add contDiffAt_snd)
  have hx0 : v.1 * ((radialFactor k v.2 : ℝ) : ℂ) ≠ 0 :=
    mul_ne_zero hN0 (by exact_mod_cast (verticalTubeRadius_pos hB k hc hc4 _ hf1').ne')
  rw [verticalTube_eq]
  refine hx.prodMk (contDiffAt_complex_div ?_ ?_ ?_)
  · exact contDiffAt_const.mul ((contDiffAt_const.mul (contDiffAt_const.sub contDiffAt_snd)).sub he)
  · exact hx.mul ((contDiffAt_const.mul contDiffAt_snd).add he)
  · exact mul_ne_zero hx0 hne

theorem baseCoordinate_verticalTube (k : Parameters) {g : ComplexTwoSpace → ℂ} (hg : k.IsShearInverse k.tubeShear g) {v : ComplexTwoSpace}
    (hx : ‖(k.verticalTube v).1‖ < k.cutoffRadius ^ 2) (hL : rulingCoordinate (k.verticalTube v) = k.tubeShear (k.verticalTube v).1 v.2) :
    baseCoordinate g (k.verticalTube v) = v.2 := by
  unfold baseCoordinate; rw [hL]; exact (hg _ _ hx).1

theorem tubeChartLeftInverse_verticalTube (hB : BasicCutoffProperties) (k : Parameters) (hc : 0 < k.cutoffRadius) (hc4 : k.cutoffRadius < 1 / 4) {g : ComplexTwoSpace → ℂ}
    (hg : k.IsShearInverse k.tubeShear g) {v : ComplexTwoSpace} (hv : v ∈ TubeFace.chartDomain .vertical)
    (hx : ‖(k.verticalTube v).1‖ < k.cutoffRadius ^ 2) (hL : rulingCoordinate (k.verticalTube v) = k.tubeShear (k.verticalTube v).1 v.2) :
    tubeChartLeftInverse k g (k.verticalTube v) = v := by
  have h2 := baseCoordinate_verticalTube k hg hx hL
  have hr : ((radialFactor k v.2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (verticalTubeRadius_pos hB k hc hc4 _ hv.2.2.2).ne'
  unfold tubeChartLeftInverse; rw [h2]
  refine Prod.ext ?_ rfl
  show v.1 * ((radialFactor k v.2 : ℝ) : ℂ) / ((radialFactor k v.2 : ℝ) : ℂ) = v.1
  field_simp

theorem contDiffAt_baseCoordinate (k : Parameters) {g : ComplexTwoSpace → ℂ} (hg : k.IsShearInverse k.tubeShear g) {v : ComplexTwoSpace} (h1 : ‖v.1‖ < k.cutoffRadius ^ 2)
    (h2 : v.1 * v.2 ≠ 1) : ContDiffAt ℝ ∞ (baseCoordinate g) v :=
  (hg v.1 (rulingCoordinate v) h1).2.2.1.comp v (contDiffAt_fst.prodMk (contDiffAt_rulingCoordinate h2))

theorem contDiffAt_tubeChartLeftInverse (hB : BasicCutoffProperties) (k : Parameters) (hc : 0 < k.cutoffRadius) (hc4 : k.cutoffRadius < 1 / 4) {g : ComplexTwoSpace → ℂ}
    (hg : k.IsShearInverse k.tubeShear g) {v : ComplexTwoSpace} (h1 : ‖v.1‖ < k.cutoffRadius ^ 2) (h2 : v.1 * v.2 ≠ 1) (h3 : baseCoordinate g v ≠ 1) :
    ContDiffAt ℝ ∞ (tubeChartLeftInverse k g) v := by
  have hs := contDiffAt_baseCoordinate k hg h1 h2
  have hr := contDiffAt_verticalTubeRadius_comp hB k hc hc4 hs h3
  exact (contDiffAt_complex_div contDiffAt_fst hr (by exact_mod_cast (verticalTubeRadius_pos hB k hc hc4 _ h3).ne')).prodMk hs

end VerticalTubeChart

open VerticalTubeChart in
theorem verticalTubeInjectiveLocalDiffeomorph [Fact LocalDiffeomorphCriteria] [Fact BasicCutoffProperties] [Fact VerticalShearEstimates] [Fact VerticalTubeLocation] : VerticalTubeInjectiveLocalDiffeomorph := by
  have hC : LocalDiffeomorphCriteria := Fact.out
  have hB : BasicCutoffProperties := Fact.out
  have hV : VerticalShearEstimates := Fact.out
  have hLV : VerticalTubeLocation := Fact.out
  filter_upwards [hB.eventually_isSmall (1 / 4) (by norm_num), hV, hLV 1 one_pos] with k hk hkV hkL
  obtain ⟨hc, hc4, -, -⟩ := hk
  obtain ⟨⟨g, hg⟩, hVpt⟩ := hkV
  have hL : ∀ p ∈ TubeFace.chartDomain .vertical, k.verticalTube p ∈ genericLocus ∧ ‖(k.verticalTube p).1‖ < k.cutoffRadius ^ 2 ∧
      rulingCoordinate (k.verticalTube p) = k.tubeShear (k.verticalTube p).1 p.2 := by
    intro p hp
    obtain ⟨a1, a2, a3, -⟩ := hkL p hp
    exact ⟨a1, by simpa using a2, a3⟩
  refine ⟨?_, ?_⟩
  · intro p hp p' hp' he
    obtain ⟨-, hx, hf⟩ := hL p hp
    obtain ⟨-, hx', hf'⟩ := hL p' hp'
    have e2 : p.2 = p'.2 := by
      rw [← baseCoordinate_verticalTube k hg hx hf, ← baseCoordinate_verticalTube k hg hx' hf', he]
    have e1 : (k.verticalTube p).1 = (k.verticalTube p').1 := by rw [he]
    have hr : ((radialFactor k p.2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (verticalTubeRadius_pos hB k hc hc4 _ hp.2.2.2).ne'
    have e1' : p.1 * ((radialFactor k p.2 : ℝ) : ℂ) = p'.1 * ((radialFactor k p'.2 : ℝ) : ℂ) := e1
    rw [← e2] at e1'
    exact Prod.ext (mul_right_cancel₀ hr e1') e2
  · intro p hp
    obtain ⟨hM, hx, hf⟩ := hL p hp
    refine hC.2.1 k.verticalTube (tubeChartLeftInverse k g) p ?_ ?_
    · filter_upwards [isOpen_chartDomain_vertical.mem_nhds hp] with v hv
      obtain ⟨-, hxv, hfv⟩ := hL v hv
      exact ⟨contDiffAt_verticalTube hB k hc hc4 hv ((hVpt _ v.2 hxv).2.2 hv.2.2.1),
        tubeChartLeftInverse_verticalTube hB k hc hc4 hg hv hxv hfv⟩
    · set u := k.verticalTube p with hu
      have hO : IsOpen {v : ComplexTwoSpace | ‖v.1‖ < k.cutoffRadius ^ 2 ∧ v.1 * v.2 ≠ 1} := by
        show IsOpen ({v : ComplexTwoSpace | ‖v.1‖ < k.cutoffRadius ^ 2} ∩ {v : ComplexTwoSpace | v.1 * v.2 ≠ 1})
        exact (isOpen_lt (by fun_prop) continuous_const).inter
          (isOpen_ne_fun (by fun_prop) continuous_const)
      have huO : u ∈ {v : ComplexTwoSpace | ‖v.1‖ < k.cutoffRadius ^ 2 ∧ v.1 * v.2 ≠ 1} := ⟨hx, hM.2.2.1⟩
      have hcont : ContinuousAt (baseCoordinate g) u := (contDiffAt_baseCoordinate k hg hx hM.2.2.1).continuousAt
      have hu1 : baseCoordinate g u ≠ 1 := by rw [hu, baseCoordinate_verticalTube k hg hx hf]; exact hp.2.2.2
      filter_upwards [hO.mem_nhds huO, hcont.eventually_ne hu1] with v hv hv1
      exact contDiffAt_tubeChartLeftInverse hB k hc hc4 hg hv.1 hv.2 hv1

instance instFactVerticalTubeInjectiveLocalDiffeomorph
    [Fact LocalDiffeomorphCriteria] [Fact BasicCutoffProperties] [Fact VerticalShearEstimates] [Fact VerticalTubeLocation] : Fact VerticalTubeInjectiveLocalDiffeomorph :=
  ⟨verticalTubeInjectiveLocalDiffeomorph⟩

end FourManifoldQuotient
