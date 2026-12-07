import MonopoleEquations.BubblingCompactness.LimitGaugeTransitionExistence
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace LimitConfigurationConvergence

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
  [IsManifold (𝓡 4) ∞ X] {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜} {ι : Type}
  {l : Ultrafilter ι} {M' : CompatibleMetric B} {Bn : ι → LiftedPrincipalBundle P 𝒜} {M : ∀ n, CompatibleMetric (Bn n)}
  {c : ι → Configuration 𝒜 r s V} {S : Set X} {g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} {c' : Configuration 𝒜 r s V}

def limitTransition (B : LiftedPrincipalBundle P 𝒜) (T : Fin 𝒜.numCharts → Fin 𝒜.numCharts → RealFourSpace → GaugeAmbientAlgebra r s) : Fin 𝒜.numCharts → Fin 𝒜.numCharts → RealFourSpace → SpinGaugeMonoid r s :=
  fun a b x => ((B.liftedTransition a b x).1, (B.liftedTransition a b x).2.1, T a b x)

section
variable {T : Fin 𝒜.numCharts → Fin 𝒜.numCharts → RealFourSpace → GaugeAmbientAlgebra r s}

theorem contDiffOn_limitTransition (hT : ∀ a b, IsSmoothUnitaryOn (T a b) (𝒜.overlap a b)) (a b : Fin 𝒜.numCharts) :
    ContDiffOn ℝ ∞ (limitTransition B T a b) (𝒜.overlap a b) :=
  (B.contDiffOn_liftedTransition a b).fst.prodMk ((B.contDiffOn_liftedTransition a b).snd.fst.prodMk (hT a b).contDiffOn)

theorem limitTransition_mem_unitary (hT : ∀ a b, IsSmoothUnitaryOn (T a b) (𝒜.overlap a b)) (a b : Fin 𝒜.numCharts) :
    ∀ x ∈ 𝒜.overlap a b, limitTransition B T a b x ∈ unitary (SpinGaugeMonoid r s) := fun x hx =>
  mem_unitary_spinGaugeMonoid_iff.2 ⟨(mem_unitary_spinGaugeMonoid_iff.1 (B.liftedTransition_mem_unitary a b x hx)).1, (mem_unitary_spinGaugeMonoid_iff.1 (B.liftedTransition_mem_unitary a b x hx)).2.1, (hT a b).mem_unitary x hx⟩

theorem eq_mul_of_mul_star_eq {R : Type} [Monoid R] [StarMul R] {X K z : R} (hK : K ∈ unitary R)
    (h : X * star K = z) : X = z * K := by
  rw [← h, mul_assoc, Unitary.star_mul_self_of_mem hK, mul_one]

variable [Fact AtlasPropertiesHold] [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp]

theorem limit_cocycle_of_liftedTransition_cocycle (h : ConvergesChartwiseOff (l : Filter ι) M' M c S g c')
    (hTc : ∀ a b, TendstoSmoothLocally (l : Filter ι) (𝒜.overlap a b ∩ 𝒜.chartTargetOver Sᶜ a)
      (fun n x => g n a x * SpinGaugeMonoid.gaugePart ((Bn n).liftedTransition a b) x * star (g n b (𝒜.transition a b x))) (T a b))
    {a b d : Fin 𝒜.numCharts} {y : RealFourSpace} (hy : y ∈ 𝒜.overlap a b ∩ 𝒜.overlap a d) (hyS : y ∈ 𝒜.chartTargetOver Sᶜ a) {z : SpinGaugeMonoid r s}
    (hz : P.IsIneffectiveCentral z) (hB : B.liftedTransition a b y * B.liftedTransition b d (𝒜.transition a b y) = z * B.liftedTransition a d y) :
    T a b y * T b d (𝒜.transition a b y) = z.2.2 * T a d y := by
  have hA := isAdmissible 𝒜
  have hy2 : 𝒜.transition a b y ∈ 𝒜.overlap b d ∩ 𝒜.chartTargetOver Sᶜ b := ⟨hA.transition_mem_overlap_of_mem_inter a b d y hy, transition_mem_chartTargetOver_compl hy.1 hyS⟩
  have t1 := SmoothLocalConvergenceGaugeFields.tendsto_of_tendstoSmoothLocally (hTc a b) y ⟨hy.1, hyS⟩
  have t2 := SmoothLocalConvergenceGaugeFields.tendsto_of_tendstoSmoothLocally (hTc b d) _ hy2
  have t3 := SmoothLocalConvergenceGaugeFields.tendsto_of_tendstoSmoothLocally (hTc a d) y ⟨hy.2, hyS⟩
  obtain ⟨ρ, hρ, hub⟩ := (h.convergesAfterGauge b).eventuallyUnitaryLocally _ hy2.2
  have hψψ : 𝒜.transition b d (𝒜.transition a b y) = 𝒜.transition a d y := hA.transition_transition a b d y hy.1
  have hBu : B.liftedTransition a d y ∈ unitary (SpinGaugeMonoid r s) := B.liftedTransition_mem_unitary a d y hy.2
  have hzB : B.liftedTransition a b y * B.liftedTransition b d (𝒜.transition a b y) * star (B.liftedTransition a d y) = z := by
    rw [hB, mul_assoc, Unitary.mul_star_self_of_mem hBu, mul_one]
  have hev : ∀ᶠ n in (l : Filter ι),
      g n a y * SpinGaugeMonoid.gaugePart ((Bn n).liftedTransition a b) y * star (g n b (𝒜.transition a b y)) *
        (g n b (𝒜.transition a b y) * SpinGaugeMonoid.gaugePart ((Bn n).liftedTransition b d) (𝒜.transition a b y) *
          star (g n d (𝒜.transition b d (𝒜.transition a b y)))) =
      z.2.2 * (g n a y * SpinGaugeMonoid.gaugePart ((Bn n).liftedTransition a d) y * star (g n d (𝒜.transition a d y))) := by
    filter_upwards [h.convergentFrameFamily.eventually_sameSpin_isSmoothConfiguration, hub] with n hn hu
    have hdef := hn.1.cocycleDefect_eq a b d y hy
    rw [hzB] at hdef
    have hk := eq_mul_of_mul_star_eq ((Bn n).liftedTransition_mem_unitary a d y hy.2) hdef
    have hk3 := congrArg (fun t : SpinGaugeMonoid r s => t.2.2) hk
    simp only [Prod.snd_mul] at hk3
    rw [hψψ]
    exact mul_mul_star_mul_eq_of_central (isIneffectiveCentral_mul_comm hz) (hu.mem_unitary _ (mem_ball_self hρ)) hk3
  exact tendsto_nhds_unique (t1.mul t2) ((t3.const_mul z.2.2).congr' (hev.mono fun n hn => hn.symm))

theorem eventually_limitTransition_cocycle (h : ConvergesChartwiseOff (l : Filter ι) M' M c S g c') (hTu : ∀ a b, IsSmoothUnitaryOn (T a b) (𝒜.overlap a b))
    (hTc : ∀ a b, TendstoSmoothLocally (l : Filter ι) (𝒜.overlap a b ∩ 𝒜.chartTargetOver Sᶜ a)
      (fun n x => g n a x * SpinGaugeMonoid.gaugePart ((Bn n).liftedTransition a b) x * star (g n b (𝒜.transition a b x))) (T a b))
    {a b d : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a b ∩ 𝒜.overlap a d) {z : SpinGaugeMonoid r s} (hz : P.IsIneffectiveCentral z)
    (hev : ∀ᶠ y in 𝓝 x, B.liftedTransition a b y * B.liftedTransition b d (𝒜.transition a b y) = z * B.liftedTransition a d y) :
    ∀ᶠ y in 𝓝 x, limitTransition B T a b y * limitTransition B T b d (𝒜.transition a b y) = z * limitTransition B T a d y := by
  have hA := isAdmissible 𝒜
  obtain ⟨N, hNs, hNo, hxN⟩ := _root_.mem_nhds_iff.1 hev
  have hWo : IsOpen (N ∩ (𝒜.overlap a b ∩ 𝒜.overlap a d)) :=
    hNo.inter ((hA.isOpen_overlap a b).inter (hA.isOpen_overlap a d))
  have hmaps : MapsTo (𝒜.transition a b) (N ∩ (𝒜.overlap a b ∩ 𝒜.overlap a d)) (𝒜.overlap b d) :=
    fun y hy => hA.transition_mem_overlap_of_mem_inter a b d y hy.2
  have hc1 : ContinuousOn (fun y => T a b y * T b d (𝒜.transition a b y)) (N ∩ (𝒜.overlap a b ∩ 𝒜.overlap a d)) :=
    ((hTu a b).contDiffOn.continuousOn.mono fun y hy => hy.2.1).mul
      ((hTu b d).contDiffOn.continuousOn.comp
        ((hA.contDiffOn_transition a b).continuousOn.mono fun y hy => hy.2.1) hmaps)
  have hc2 : ContinuousOn (fun y => z.2.2 * T a d y) (N ∩ (𝒜.overlap a b ∩ 𝒜.overlap a d)) :=
    continuousOn_const.mul ((hTu a d).contDiffOn.continuousOn.mono fun y hy => hy.2.2)
  have hG := eqOn_of_eqOn_diff_finite hWo (chartTargetOver_finite (𝒜 := 𝒜) h.finite_singularSet a) hc1 hc2 (fun y hy => by
    have hyS : y ∈ 𝒜.chartTargetOver Sᶜ a := by
      have := (overlap_diff_chartTargetOver (𝒜 := 𝒜) (S := S) a b).subset ⟨hy.1.2.1, hy.2⟩
      exact this.2
    exact limit_cocycle_of_liftedTransition_cocycle h hTc hy.1.2 hyS hz (hNs hy.1.1))
  refine Filter.eventually_of_mem (hWo.mem_nhds ⟨hxN, hx⟩) fun y hy => ?_
  have hB : B.liftedTransition a b y * B.liftedTransition b d (𝒜.transition a b y) = z * B.liftedTransition a d y := hNs hy.1
  have h1 := congrArg Prod.fst hB
  have h2 := congrArg (fun t : SpinGaugeMonoid r s => t.2.1) hB
  simp only [Prod.fst_mul, Prod.snd_mul] at h1 h2
  simp only [limitTransition]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simpa only [Prod.fst_mul] using h1
  · simpa only [Prod.snd_mul, Prod.fst_mul] using h2
  · simpa only [Prod.snd_mul] using hG hy
end

end LimitConfigurationConvergence
end MonopoleEquations
