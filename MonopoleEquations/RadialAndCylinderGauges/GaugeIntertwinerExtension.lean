import MonopoleEquations.RadialAndCylinderGauges.CylinderCoverGluing
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations
namespace GaugeIntertwinerExtension

def cylinderIntertwiner (y : Fin 4 → ℝ) (g : ℂ → GaugeAmbientAlgebra 2 2) : ℂ → GaugeAmbientAlgebra 2 2 := torusExpIm (-y) * ((fun w => g (Complex.exp w)) * torusExpIm y)

lemma cylinderIntertwiner_apply (y : Fin 4 → ℝ) (g : ℂ → GaugeAmbientAlgebra 2 2) (w : ℂ) :
    cylinderIntertwiner y g w = torusExpIm (-y) w * (g (Complex.exp w) * torusExpIm y w) := rfl

lemma exp_add_piMulI (w : ℂ) : Complex.exp (w + piMulI) = -Complex.exp w := by
  rw [Complex.exp_add, Complex.exp_pi_mul_I]; ring

lemma exp_add_three_piMulI (w : ℂ) : Complex.exp (w + 3 * piMulI) = -Complex.exp w := by
  have : w + 3 * piMulI = (w + piMulI) + 2 * piMulI := by ring
  rw [this, Complex.exp_add, exp_add_piMulI]
  have h2 : Complex.exp (2 * piMulI) = 1 := by
    have : (2 : ℂ) * piMulI = 2 * Real.pi * Complex.I := by simp [piMulI]; ring
    rw [this, Complex.exp_two_pi_mul_I]
  rw [h2, mul_one]

lemma imaginaryUnitGauge_mem_unitary_and_pow_four [Fact FrameChangeActionProperties] [Fact ActionKernelProperties] : imaginaryUnitGauge ∈ unitary (GaugeAmbientAlgebra 2 2) ∧ imaginaryUnitGauge ^ 4 = 1 := by
  have hA := (Fact.out : FrameChangeActionProperties)
  obtain ⟨-, -, hGam, -, hepsC, heps2, -, -, -, -, -, hnn, -⟩ := (Fact.out : ActionKernelProperties)
  refine ⟨hA.2.2.2.2.2.2.2.2.1, ?_⟩
  have h := (hGam _ hnn).2.1
  rw [mul_assoc (imaginaryUnitGauge * imaginaryUnitGauge) centralInvolution, hepsC (imaginaryUnitGauge * imaginaryUnitGauge * centralInvolution)] at h
  simp only [mul_assoc, heps2, mul_one] at h
  rw [← h]; simp only [pow_succ, pow_zero, one_mul, mul_assoc]

lemma star_mul_conj_eq_of_central_unitary {R : Type*} [Ring R] [StarRing R] (n t P X : R) (h1 : t * n = n * t)
    (cent : ∀ x, (n * P) * x = x * (n * P)) (hu : star (n * P) * (n * P) = 1) :
    star P * star t * (star n * (X * n) * (t * P)) = star t * (X * t) := by
  have h1' : star t * star n = star n * star t := by
    have := congrArg star h1; simp only [star_mul] at this; exact this.symm
  calc _ = star P * (star t * star n) * X * (n * t) * P := by simp only [mul_assoc]
    _ = star (n * P) * (star t * (X * t)) * (n * P) := by
        rw [h1', ← h1, star_mul]; simp only [mul_assoc]
    _ = star (n * P) * (n * P) * (star t * (X * t)) := by rw [mul_assoc, ← cent, ← mul_assoc]
    _ = _ := by rw [hu, one_mul]

lemma cylinderIntertwiner_add_three_piMulI [Fact FrameChangeActionProperties] [Fact ActionKernelProperties] [Fact TypeClassificationProperties] (y : Fin 4 → ℝ) (hy : y ∈ allTypes) (g : ℂ → GaugeAmbientAlgebra 2 2)
    (hg : ∀ z ∈ puncturedPlane, g z * imaginaryUnitGauge = imaginaryUnitGauge * g (-z)) (w : ℂ) : cylinderIntertwiner y g (w + 3 * piMulI) = cylinderIntertwiner y g w := by
  have hA := (Fact.out : FrameChangeActionProperties)
  obtain ⟨hnU, hn4⟩ := imaginaryUnitGauge_mem_unitary_and_pow_four
  have tU : ∀ y θ, torusExp y θ ∈ unitary (GaugeAmbientAlgebra 2 2) := hA.2.2.2.2.2.2.2.2.2.1
  have tAdd : ∀ y θ θ', torusExp y (θ + θ') = torusExp y θ * torusExp y θ' := hA.2.2.2.2.2.2.2.2.2.2.1
  have tC : ∀ y θ, torusExp y θ * imaginaryUnitGauge = imaginaryUnitGauge * torusExp y θ := hA.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨-, hTT2, hTT3, -, hTT5, -⟩ := (Fact.out : TypeClassificationProperties)
  obtain ⟨-, -, hGam, -, hepsC, heps2, -⟩ := (Fact.out : ActionKernelProperties)
  have tNeg : ∀ θ, torusExp (-y) θ = star (torusExp y θ) := by
    intro θ
    rw [(hTT5 y y θ).2.1, show -y = (-1 : ℝ) • y by simp, (hTT5 y y θ).2.2]; ring_nf
  have hz0 : (typeIsotropy y ^ 3) * centralInvolution ∈ actionKernel := ((hTT2 y).2.1 (hTT3 y hy).1).2 hy
  have zC : ∀ x, typeIsotropy y ^ 3 * x = x * typeIsotropy y ^ 3 := by
    intro x
    have := (hGam _ hz0).1
    calc typeIsotropy y ^ 3 * x = typeIsotropy y ^ 3 * centralInvolution * (centralInvolution * x) := by
          rw [mul_assoc (typeIsotropy y ^ 3) centralInvolution, ← mul_assoc centralInvolution centralInvolution x, heps2, one_mul]
      _ = x * (typeIsotropy y ^ 3 * centralInvolution) * centralInvolution := by rw [hepsC x, ← mul_assoc, this x]
      _ = x * typeIsotropy y ^ 3 := by rw [mul_assoc, mul_assoc, heps2, mul_one]
  have sn : star imaginaryUnitGauge = imaginaryUnitGauge ^ 3 := by
    calc star imaginaryUnitGauge = star imaginaryUnitGauge * imaginaryUnitGauge ^ 4 := by rw [hn4, mul_one]
      _ = (star imaginaryUnitGauge * imaginaryUnitGauge) * imaginaryUnitGauge ^ 3 := by rw [mul_assoc, ← pow_succ']
      _ = imaginaryUnitGauge ^ 3 := by rw [Unitary.star_mul_self_of_mem hnU, one_mul]
  have cT : Commute (torusExp y Real.pi) imaginaryUnitGauge := tC y Real.pi
  have hY3 : typeIsotropy y ^ 3 = imaginaryUnitGauge * torusExp y Real.pi ^ 3 := by
    rw [typeIsotropy, sn, (cT.pow_right 3).mul_pow, ← pow_mul]
    rw [show imaginaryUnitGauge ^ (3 * 3) = (imaginaryUnitGauge ^ 4) ^ 2 * imaginaryUnitGauge by rw [← pow_mul, ← pow_succ], hn4, one_pow, one_mul]
    exact ((cT.pow_left 3).eq)
  have cent : ∀ x, (imaginaryUnitGauge * torusExp y Real.pi ^ 3) * x = x * (imaginaryUnitGauge * torusExp y Real.pi ^ 3) := by
    rw [← hY3]; exact zC
  have hu : star (imaginaryUnitGauge * torusExp y Real.pi ^ 3) * (imaginaryUnitGauge * torusExp y Real.pi ^ 3) = 1 :=
    Unitary.star_mul_self_of_mem (Submonoid.mul_mem _ hnU (Submonoid.pow_mem _ (tU y Real.pi) 3))
  have him : (w + 3 * piMulI).im = w.im + 3 * Real.pi := by simp [piMulI]
  have hP : torusExp y (w.im + 3 * Real.pi) = torusExp y w.im * torusExp y Real.pi ^ 3 := by
    rw [tAdd, show 3 * Real.pi = Real.pi + Real.pi + Real.pi by ring, tAdd, tAdd, pow_three']
  have hge : g (-Complex.exp w) = star imaginaryUnitGauge * (g (Complex.exp w) * imaginaryUnitGauge) := by
    rw [hg _ (Complex.exp_ne_zero w), ← mul_assoc, Unitary.star_mul_self_of_mem hnU, one_mul]
  rw [cylinderIntertwiner_apply, cylinderIntertwiner_apply, exp_add_three_piMulI]
  simp only [torusExpIm, him]
  rw [tNeg, tNeg, hP, hge, star_mul]
  exact star_mul_conj_eq_of_central_unitary imaginaryUnitGauge (torusExp y w.im) (torusExp y Real.pi ^ 3) _ (tC y w.im) cent hu

lemma isSmoothUnitaryGauge_mul {U : Set ℂ} {g h : ℂ → GaugeAmbientAlgebra 2 2} (hg : IsSmoothUnitaryGauge U g) (hh : IsSmoothUnitaryGauge U h) : IsSmoothUnitaryGauge U (g * h) :=
  ⟨hg.contDiffOn.mul hh.contDiffOn, fun z hz => Submonoid.mul_mem _ (hg.mem_unitary z hz) (hh.mem_unitary z hz)⟩

lemma isSmoothUnitaryGauge_comp_exp {g : ℂ → GaugeAmbientAlgebra 2 2} (hg : IsSmoothUnitaryGauge puncturedPlane g) : IsSmoothUnitaryGauge Set.univ (fun w => g (Complex.exp w)) :=
  ⟨(hg.contDiffOn.comp_contDiff (Complex.contDiff_exp (𝕜 := ℝ)) fun w => Complex.exp_ne_zero w).contDiffOn,
    fun w _ => hg.mem_unitary _ (Complex.exp_ne_zero w)⟩

lemma satisfiesShiftRelation_comp_exp [Fact FrameChangeActionProperties] [Fact ActionKernelProperties] {g : ℂ → GaugeAmbientAlgebra 2 2} (hgE : ∀ z ∈ puncturedPlane, g z * imaginaryUnitGauge = imaginaryUnitGauge * g (-z)) :
    SatisfiesShiftRelation Set.univ (star imaginaryUnitGauge) 1 (fun w => g (Complex.exp w)) := by
  intro w _
  obtain ⟨hnU, hn4⟩ := imaginaryUnitGauge_mem_unitary_and_pow_four
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hnc, -⟩ := (Fact.out : ActionKernelProperties)
  have sn : star imaginaryUnitGauge = imaginaryUnitGauge ^ 3 := by
    calc star imaginaryUnitGauge = star imaginaryUnitGauge * imaginaryUnitGauge ^ 4 := by rw [hn4, mul_one]
      _ = (star imaginaryUnitGauge * imaginaryUnitGauge) * imaginaryUnitGauge ^ 3 := by rw [mul_assoc, ← pow_succ']
      _ = imaginaryUnitGauge ^ 3 := by rw [Unitary.star_mul_self_of_mem hnU, one_mul]
  simp only [one_mul, exp_add_piMulI, sn, pow_three]
  rw [← mul_assoc, hgE _ (Complex.exp_ne_zero w), mul_assoc, ← hnc]; simp only [mul_assoc]

lemma gaugeAction_contDiffOn_and_equivariant [Fact CylinderCoverProperties] [Fact BranchedCylinderCoverProperties] [Fact FrameChangeActionProperties] [Fact ActionKernelProperties] [Fact GaugeActionCoordFormulas] (c : ℂ → FieldSpace)
    (hc : ContDiffOn ℝ ∞ c puncturedPlane) (he : ∀ z ∈ puncturedPlane, c z = fieldSymmetryAction negationLift (c (-z))) (g : ℂ → GaugeAmbientAlgebra 2 2) (hg : IsSmoothUnitaryGauge puncturedPlane g)
    (hgE : ∀ z ∈ puncturedPlane, g z * imaginaryUnitGauge = imaginaryUnitGauge * g (-z)) :
    ContDiffOn ℝ ∞ (planarGaugeAction (warpedMetric 0) g c) puncturedPlane ∧ (∀ z ∈ puncturedPlane, planarGaugeAction (warpedMetric 0) g c z = fieldSymmetryAction negationLift (planarGaugeAction (warpedMetric 0) g c (-z))) ∧
    toCylinderFrame (planarGaugeAction (warpedMetric 0) g c) = planarGaugeAction (cylinderMetric 0) (fun w => g (Complex.exp w)) (toCylinderFrame c) := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hZ := (Fact.out : CylinderCoverProperties)
  have hT := hZ.2.2.2.2.1 0 h0 g c hg hc
  have hsmooth : (cylinderMetric 0).IsSmoothPositiveOn Set.univ := (Fact.out : BranchedCylinderCoverProperties).1.isSmoothPositiveOn_source
  have hcC : ContDiff ℝ ∞ (toCylinderFrame c) := (hZ.2.1 c).2.2.2.2.1 hc
  have hf : ContDiff ℝ ∞ (planarGaugeAction (cylinderMetric 0) (fun w => g (Complex.exp w)) (toCylinderFrame c)) :=
    contDiffOn_univ.1 ((Fact.out : GaugeActionCoordFormulas) (cylinderMetric 0) Set.univ hsmooth _ (isSmoothUnitaryGauge_comp_exp hg) (toCylinderFrame c) hcC.contDiffOn).1
  obtain ⟨hnU, -⟩ := imaginaryUnitGauge_mem_unitary_and_pow_four
  have hP := (hZ.2.2.2.2.2 0 h0 (star imaginaryUnitGauge) 1 (fun w => g (Complex.exp w)) (toCylinderFrame c) (Unitary.star_mem hnU)
    (Fact.out : ActionKernelProperties).1 (isSmoothUnitaryGauge_comp_exp hg) (satisfiesShiftRelation_comp_exp hgE) hcC ((hZ.2.1 c).2.2.2.2.2 he)).1
  obtain ⟨hC1, -, hC3⟩ := hZ.2.2.1 _ hf hP
  have eq : ∀ z ∈ puncturedPlane, planarGaugeAction (warpedMetric 0) g c z = ofCylinderFrame (planarGaugeAction (cylinderMetric 0) (fun w => g (Complex.exp w)) (toCylinderFrame c)) z := by
    intro z hz; rw [← hT]; exact ((hZ.2.1 _).1 z hz).symm
  refine ⟨hC1.congr eq, fun z hz => ?_, hT⟩
  have hz' : -z ∈ puncturedPlane := neg_ne_zero.2 hz
  rw [eq z hz, eq (-z) hz', hC3 z hz]

lemma toBranchedFrame_congr [Fact BranchedCoverMetricProperties] (y : Fin 4 → ℝ) (c c' : ℂ → FieldSpace) (h : ∀ z ∈ puncturedPlane, c z = c' z) (u : ℂ) (hu : u ≠ 0) :
    toBranchedFrame y c u = toBranchedFrame y c' u := by
  have hz : threeHalvesPow u ∈ puncturedPlane := by
    intro h0
    have := ((Fact.out : BranchedCoverMetricProperties).2.1 u).1
    rw [Set.mem_singleton_iff.1 h0, norm_zero] at this
    exact (Real.rpow_pos_of_pos (norm_pos_iff.2 hu) _).ne' this.symm
  simp only [toBranchedFrame, toBranchedFrameVariation, h _ hz]

lemma deriv_eq_of_gaugeAction_eq [Fact GaugeActionCoordFormulas] [Fact BranchedCoverMetricProperties] (g : ℂ → GaugeAmbientAlgebra 2 2) (hg : IsSmoothUnitaryGauge puncturedPlane g) (c c' : ℂ → FieldSpace) (hc : ContDiff ℝ ∞ c)
    (h : ∀ u ∈ puncturedPlane, c' u = planarGaugeAction branchedCoverMetric g c u) (u : ℂ) (hu : u ∈ puncturedPlane) :
    derivAlongReal g u = g u * InfinitesimalGaugeAlgebra.toGaugeAlgebra (potentialRe branchedCoverMetric c u) - InfinitesimalGaugeAlgebra.toGaugeAlgebra (potentialRe branchedCoverMetric c' u) * g u ∧
    derivAlongImag g u = g u * InfinitesimalGaugeAlgebra.toGaugeAlgebra (potentialIm branchedCoverMetric c u) - InfinitesimalGaugeAlgebra.toGaugeAlgebra (potentialIm branchedCoverMetric c' u) * g u := by
  have hS : branchedCoverMetric.IsSmoothPositiveOn puncturedPlane := by
    have := (Fact.out : BranchedCoverMetricProperties).1
    exact ⟨isOpen_compl_singleton, this.contDiffOn_logConformalFactor.mono (Set.subset_univ _), this.contDiffOn_firstFiberWarp.mono (Set.subset_univ _),
      this.contDiffOn_secondFiberWarp.mono (Set.subset_univ _), fun z _ => this.fiberWarps_pos z trivial⟩
  obtain ⟨-, -, -, hF⟩ := (Fact.out : GaugeActionCoordFormulas) branchedCoverMetric puncturedPlane hS g hg c hc.contDiffOn
  obtain ⟨hAt, hAh, -, -, -, -, hdt, hdh, -⟩ := hF u hu
  have eAt : potentialRe branchedCoverMetric c' u = potentialRe branchedCoverMetric (planarGaugeAction branchedCoverMetric g c) u := by simp only [potentialRe, h u hu]
  have eAh : potentialIm branchedCoverMetric c' u = potentialIm branchedCoverMetric (planarGaugeAction branchedCoverMetric g c) u := by simp only [potentialIm, h u hu]
  have hsg : star (g u) * g u = 1 := Unitary.star_mul_self_of_mem (hg.mem_unitary u hu)
  constructor
  · have h1 := congrArg InfinitesimalGaugeAlgebra.toGaugeAlgebra (eAt.trans hAt)
    rw [map_sub, InfinitesimalGaugeAlgebra.toGaugeAlgebra_adjointAction, hdt] at h1
    calc derivAlongReal g u = derivAlongReal g u * star (g u) * g u := by rw [mul_assoc, hsg, mul_one]
      _ = (g u * InfinitesimalGaugeAlgebra.toGaugeAlgebra (potentialRe branchedCoverMetric c u) * star (g u) - InfinitesimalGaugeAlgebra.toGaugeAlgebra (potentialRe branchedCoverMetric c' u)) * g u := by
          rw [h1, sub_sub_cancel]
      _ = _ := by rw [sub_mul, mul_assoc _ (star (g u)), hsg, mul_one]
  · have h1 := congrArg InfinitesimalGaugeAlgebra.toGaugeAlgebra (eAh.trans hAh)
    rw [map_sub, InfinitesimalGaugeAlgebra.toGaugeAlgebra_adjointAction, hdh] at h1
    calc derivAlongImag g u = derivAlongImag g u * star (g u) * g u := by rw [mul_assoc, hsg, mul_one]
      _ = (g u * InfinitesimalGaugeAlgebra.toGaugeAlgebra (potentialIm branchedCoverMetric c u) * star (g u) - InfinitesimalGaugeAlgebra.toGaugeAlgebra (potentialIm branchedCoverMetric c' u)) * g u := by
          rw [h1, sub_sub_cancel]
      _ = _ := by rw [sub_mul, mul_assoc _ (star (g u)), hsg, mul_one]

lemma contDiff_potentialRe_potentialIm [Fact BranchedCoverMetricProperties] (c : ℂ → FieldSpace) (hc : ContDiff ℝ ∞ c) :
    ContDiff ℝ ∞ (fun u => InfinitesimalGaugeAlgebra.toGaugeAlgebra (potentialRe branchedCoverMetric c u)) ∧ ContDiff ℝ ∞ (fun u => InfinitesimalGaugeAlgebra.toGaugeAlgebra (potentialIm branchedCoverMetric c u)) := by
  have hσ : ContDiff ℝ ∞ branchedCoverMetric.logConformalFactor := contDiffOn_univ.1 (Fact.out : BranchedCoverMetricProperties).1.contDiffOn_logConformalFactor
  have he := Real.contDiff_exp.comp hσ
  let p : Fin 4 → FieldSpace →L[ℝ] GaugeAlgebra := fun i =>
    (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 4 => GaugeAlgebra) i) ∘L (orthogonalSumFst _ _)
  have hp : ∀ i, ContDiff ℝ ∞ (fun u => (c u).fst i) := fun i => (p i).contDiff.comp hc
  exact ⟨InfinitesimalGaugeAlgebra.toGaugeAlgebra.contDiff.comp (he.smul (hp 0)), InfinitesimalGaugeAlgebra.toGaugeAlgebra.contDiff.comp (he.smul (hp 2))⟩

lemma exists_extension_of_deriv_eq [Fact LinearFirstOrderSystemExtension] [Fact ActionKernelProperties] (gu : ℂ → GaugeAmbientAlgebra 2 2) (hg : IsSmoothUnitaryGauge puncturedPlane gu) (A A' B B' : ℂ → GaugeAmbientAlgebra 2 2)
    (hA : ContDiff ℝ ∞ A) (hA' : ContDiff ℝ ∞ A') (hB : ContDiff ℝ ∞ B) (hB' : ContDiff ℝ ∞ B')
    (hode : ∀ u ∈ puncturedPlane, derivAlongReal gu u = gu u * A u - A' u * gu u ∧ derivAlongImag gu u = gu u * B u - B' u * gu u) :
    ∃ gU, IsSmoothUnitaryGauge Set.univ gU ∧ ∀ u ∈ puncturedPlane, gU u = gu u := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hnorm, hcpt, -⟩ := (Fact.out : ActionKernelProperties)
  let M : GaugeAmbientAlgebra 2 2 →L[ℝ] GaugeAmbientAlgebra 2 2 →L[ℝ] GaugeAmbientAlgebra 2 2 := ContinuousLinearMap.mul ℝ (GaugeAmbientAlgebra 2 2)
  let L₁ : ℂ → GaugeAmbientAlgebra 2 2 →L[ℝ] GaugeAmbientAlgebra 2 2 := fun z => M.flip (A z) - M (A' z)
  let L₂ : ℂ → GaugeAmbientAlgebra 2 2 →L[ℝ] GaugeAmbientAlgebra 2 2 := fun z => M.flip (B z) - M (B' z)
  have hpb : puncturedDisc (2 * 1) ⊆ puncturedPlane := fun z hz => hz.2
  have hL : ∀ z ∈ puncturedDisc (2 * 1), derivAlongReal gu z = L₁ z (gu z) ∧ derivAlongImag gu z = L₂ z (gu z) := by
    intro z hz
    obtain ⟨h1, h2⟩ := hode z (hpb hz)
    simp only [L₁, L₂, M, sub_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.mul_apply']
    exact ⟨h1, h2⟩
  have hL₁ : ContDiffOn ℝ ∞ L₁ (ball 0 (2 * 1)) :=
    ((M.flip.contDiff.comp hA).sub (M.contDiff.comp hA')).contDiffOn
  have hL₂ : ContDiffOn ℝ ∞ L₂ (ball 0 (2 * 1)) :=
    ((M.flip.contDiff.comp hB).sub (M.contDiff.comp hB')).contDiffOn
  obtain ⟨F, hF, hFe⟩ := ((Fact.out : LinearFirstOrderSystemExtension) (GaugeAmbientAlgebra 2 2) 1 gu L₁ L₂ one_pos (hg.contDiffOn.mono hpb)
    ⟨1, fun z hz => hnorm _ (hg.mem_unitary z (hpb hz))⟩ hL).2 hL₁ hL₂
  classical
  let gU : ℂ → GaugeAmbientAlgebra 2 2 := fun u => if u = 0 then F 0 else gu u
  have hball : ball (0 : ℂ) (2 * 1) ∈ 𝓝 (0 : ℂ) := ball_mem_nhds 0 (by norm_num)
  have eF : ∀ z ∈ ball (0 : ℂ) (2 * 1), gU z = F z := by
    intro z hz
    by_cases h0 : z = 0
    · simp [gU, h0]
    · simp only [gU, h0, if_false]; exact (hFe z ⟨hz, h0⟩).symm
  have eO : ∀ z ∈ puncturedPlane, gU z = gu z := by
    intro z hz; simp only [gU, if_neg (show z ≠ 0 from hz)]
  refine ⟨gU, ⟨contDiffOn_univ.2 (contDiff_iff_contDiffAt.2 fun u => ?_), fun u _ => ?_⟩, eO⟩
  · by_cases hu : u = 0
    · subst hu
      exact (hF.contDiffAt hball).congr_of_eventuallyEq (Filter.mem_of_superset hball eF)
    · have hO : puncturedPlane ∈ 𝓝 u := isOpen_compl_singleton.mem_nhds hu
      exact (hg.contDiffOn.contDiffAt hO).congr_of_eventuallyEq (Filter.mem_of_superset hO eO)
  · by_cases hu : u = 0
    · subst hu
      rw [eF 0 (mem_ball_self (by norm_num))]
      have hc : Tendsto F (𝓝[≠] (0 : ℂ)) (𝓝 (F 0)) :=
        (hF.continuousOn.continuousAt hball).tendsto.mono_left nhdsWithin_le_nhds
      refine hcpt.isClosed.mem_of_tendsto hc ((eventually_nhdsWithin_iff).2 ?_)
      filter_upwards [hball] with z hz hz0
      rw [hFe z ⟨hz, hz0⟩]; exact hg.mem_unitary z hz0
    · rw [eO u hu]; exact hg.mem_unitary u hu

end GaugeIntertwinerExtension
open GaugeIntertwinerExtension

theorem extensionGaugeEquivalentOfWeighted_holds [Fact TorusGaugeCylinderProperties] [Fact BranchedCylinderCoverProperties] [Fact CylinderCoverProperties] [Fact TypeClassificationProperties] [Fact ActionKernelProperties] [Fact GaugeActionCoordFormulas]
    [Fact LinearFirstOrderSystemExtension] [Fact BranchedCoverMetricProperties] [Fact WeightedVariationCharacterization] [Fact FrameChangeActionProperties] : ExtensionGaugeEquivalentOfWeighted := by
  intro y hy c c' cU cU' hc hext hext' hW
  obtain ⟨g, hgW, hgc⟩ := hW
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨hcS, hcE, -⟩ := ((Fact.out : WeightedVariationCharacterization) 0 h0).2.2 y c hc
  have hgG : IsSmoothUnitaryGauge puncturedPlane g := ⟨hgW.1.contDiffOn, hgW.2⟩
  have hgE := hgW.1.mul_eq_mul_apply_neg
  obtain ⟨h2S, h2E, h2T⟩ := gaugeAction_contDiffOn_and_equivariant c hcS hcE g hgG hgE
  have hext2 : IsBranchedExtension y (planarGaugeAction (warpedMetric 0) g c) cU' :=
    ⟨hext'.1, fun u hu => by rw [hext'.2 u hu]; exact toBranchedFrame_congr y c' _ hgc u hu⟩
  have hT1 := ((((Fact.out : TorusGaugeCylinderProperties) y).2.2 c hcS hcE).2.2.2 hy).2.2 cU hext
  have hT2 := ((((Fact.out : TorusGaugeCylinderProperties) y).2.2 _ h2S h2E).2.2.2 hy).2.2 cU' hext2
  have hU := (Fact.out : BranchedCylinderCoverProperties)
  have hsmooth : (cylinderMetric 0).IsSmoothPositiveOn Set.univ := hU.1.isSmoothPositiveOn_source
  have hX : ContDiff ℝ ∞ (toCylinderFrameOfBranched cU) := (hU.2.1 cU).2.2.2.1 hext.1.contDiffOn
  have htg : IsSmoothUnitaryGauge Set.univ (torusExpIm y) := ((Fact.out : TorusGaugeCylinderProperties) y).2.1
  have htg' : IsSmoothUnitaryGauge Set.univ (torusExpIm (-y)) := ((Fact.out : TorusGaugeCylinderProperties) (-y)).2.1
  have hG0 := isSmoothUnitaryGauge_comp_exp hgG
  have e1 := ((Fact.out : GaugeActionCoordFormulas) (cylinderMetric 0) Set.univ hsmooth _ hG0 (toCylinderFrameOfBranched cU) hX.contDiffOn).2.1 (torusExpIm y) htg
  have e2 := ((Fact.out : GaugeActionCoordFormulas) (cylinderMetric 0) Set.univ hsmooth _ htg' (toCylinderFrameOfBranched cU) hX.contDiffOn).2.1 _
    (isSmoothUnitaryGauge_mul hG0 htg)
  have key : toCylinderFrameOfBranched cU' = planarGaugeAction (cylinderMetric 0) (cylinderIntertwiner y g) (toCylinderFrameOfBranched cU) := by
    rw [hT2.1, h2T, hT1.2.1]
    have f1 : planarGaugeAction (cylinderMetric 0) (fun w => g (Complex.exp w)) (planarGaugeAction (cylinderMetric 0) (torusExpIm y) (toCylinderFrameOfBranched cU)) =
        planarGaugeAction (cylinderMetric 0) ((fun w => g (Complex.exp w)) * torusExpIm y) (toCylinderFrameOfBranched cU) := funext fun z => (e1 z trivial).symm
    rw [f1]
    exact funext fun z => (e2 z trivial).symm
  have hGw : IsSmoothUnitaryGauge Set.univ (cylinderIntertwiner y g) := isSmoothUnitaryGauge_mul htg' (isSmoothUnitaryGauge_mul hG0 htg)
  obtain ⟨hgu, hgu2⟩ := hU.2.2.2.1 (cylinderIntertwiner y g) hGw (cylinderIntertwiner_add_three_piMulI y hy g hgE)
  have desc : ∀ g' : ℂ → GaugeAmbientAlgebra 2 2, IsSmoothUnitaryGauge puncturedPlane g' → (∀ w, g' (expTwoThirds w) = cylinderIntertwiner y g w) →
      ∀ u ∈ puncturedPlane, cU' u = planarGaugeAction branchedCoverMetric g' cU u := by
    intro g' hg' hg'e u hu
    have h := hU.2.2.2.2 g' cU hg' hext.1.contDiffOn
    rw [show (fun w => g' (expTwoThirds w)) = cylinderIntertwiner y g from funext hg'e, ← key] at h
    rw [← (hU.2.1 cU').1 u hu, ← h, (hU.2.1 _).1 u hu]
  have hode := deriv_eq_of_gaugeAction_eq _ hgu cU cU' hext.1 (desc _ hgu hgu2)
  obtain ⟨hA, hB⟩ := contDiff_potentialRe_potentialIm cU hext.1
  obtain ⟨hA', hB'⟩ := contDiff_potentialRe_potentialIm cU' hext'.1
  obtain ⟨gU, hgU, hgUe⟩ := exists_extension_of_deriv_eq _ hgu _ _ _ _ hA hA' hB hB' hode
  refine ⟨gU, hgU, ?_⟩
  have hc2 : Continuous (planarGaugeAction branchedCoverMetric gU cU) :=
    (contDiffOn_univ.1 ((Fact.out : GaugeActionCoordFormulas) branchedCoverMetric Set.univ (Fact.out : BranchedCoverMetricProperties).1 gU hgU cU
      hext.1.contDiffOn).1).continuous
  refine Continuous.ext_on (dense_compl_singleton 0) hext'.1.continuous hc2 (fun u hu => ?_)
  refine desc gU (⟨hgU.contDiffOn.mono (Set.subset_univ _), fun z _ => hgU.mem_unitary z trivial⟩) (fun w => ?_) u hu
  rw [hgUe _ (show expTwoThirds w ≠ 0 from Complex.exp_ne_zero _)]; exact hgu2 w

instance instFactExtensionGaugeEquivalentOfWeighted
    [Fact TorusGaugeCylinderProperties] [Fact BranchedCylinderCoverProperties] [Fact CylinderCoverProperties] [Fact TypeClassificationProperties] [Fact ActionKernelProperties] [Fact GaugeActionCoordFormulas]
    [Fact LinearFirstOrderSystemExtension] [Fact BranchedCoverMetricProperties] [Fact WeightedVariationCharacterization] [Fact FrameChangeActionProperties] : Fact ExtensionGaugeEquivalentOfWeighted := ⟨extensionGaugeEquivalentOfWeighted_holds⟩
end MonopoleEquations
