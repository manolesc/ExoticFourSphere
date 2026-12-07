import MonopoleEquations.NeckSplicingLimits.RescalingMapComposition
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations

open RescalingMapComposition in
theorem resolvingNodeAffineInvariance [Fact RescaledBubbleLimitAtPoint] [Fact WeakLimitAffineReparametrization] [Fact WeakLimitUnique] [Fact NeckEstimates] [Fact CoordinatePotentialComparison]
    [Fact EnergyDensityProperties] [Fact LeftRightMulIsDoubleCover] [Fact GaugeConnectionIdentities] : ResolvingNodeAffineInvariance := by
  intro r s V _ _ _ P τ hP ι l C K e A j x₀ R₀ e' hL a v hG hR hsp c κ h hκ hh
  have hA : LeftRightMulIsDoubleCover := Fact.out
  have hGC : GaugeConnectionIdentities := Fact.out
  obtain ⟨z, lam, sp, g, vv, Kv, Nv⟩ := v
  simp only at hsp
  subst hsp
  have hsm : ∀ᶠ n in (l : Filter ι), ContDiffOn ℝ ∞ (A n) (ball x₀ R₀) := hL.eventually_controlled.mono fun n hn => hn.contDiffOn
  have hx : x₀ ∈ ball x₀ R₀ := mem_ball_self hL.radius_pos_and_le_one.1
  have hscl : IsBlowUpSequenceAt (l : Filter ι) z lam (1, 1) x₀ := hR.isBlowUpSequenceAt
  obtain ⟨hShr0, -, -, hmaps0, -⟩ := (Fact.out : CoordinatePotentialComparison).2 r s V P τ hP ι l (ball x₀ R₀) e e' A z lam
    (1, 1) x₀ hL.smoothOn_limitFrame hx hL.tendstoSmoothLocally_frames hsm hscl
  set L0 : ι → RealFourSpace →L[ℝ] RealFourSpace := fun n => frameLeftRightMulConj (e n) (z n) (1, 1) with hL0
  set L00 := frameLeftRightMulConj e' x₀ (1, 1) with hL00
  have hL0t : Tendsto L0 l (𝓝 L00) := hShr0.tendsto_linearPart
  have hu00 : IsUnit L00 := isUnit_of_isInvertible hShr0.isInvertible_limitLinearPart
  have hu0 : ∀ᶠ n in (l : Filter ι), IsUnit (L0 n) := hL0t.eventually (Units.isOpen.mem_nhds hu00)
  have hL0c : Tendsto (fun n => L0 n c) l (𝓝 (L00 c)) := ((ContinuousLinearMap.apply ℝ RealFourSpace c).continuous.tendsto L00).comp hL0t
  set z' : ι → RealFourSpace := fun n => rescalingMap (e n) (z n) (lam n) (1, 1) c with hz'
  set lam' : ι → ℝ := fun n => κ * lam n with hlam'
  have hz't : Tendsto z' l (𝓝 x₀) := by
    have h2 := hscl.tendsto_center.add (hscl.tendsto_scale_zero.smul hL0c)
    rw [zero_smul, add_zero] at h2
    exact h2
  have hScl' : IsBlowUpSequenceAt (l : Filter ι) z' lam' (star h, 1) x₀ := by
    refine ⟨fun n => mul_pos hκ (hscl.scale_pos n), ?_, hz't, ⟨by simp [hh], norm_one⟩⟩
    have := hscl.tendsto_scale_zero.const_mul κ
    rwa [mul_zero] at this
  obtain ⟨hShr1, -, -, -, -⟩ := (Fact.out : CoordinatePotentialComparison).2 r s V P τ hP ι l (ball x₀ R₀) e e' A z' lam'
    (star h, 1) x₀ hL.smoothOn_limitFrame hx hL.tendstoSmoothLocally_frames hsm hScl'
  set L1 : ι → RealFourSpace →L[ℝ] RealFourSpace := fun n => frameLeftRightMulConj (e n) (z' n) (star h, 1) with hL1
  set L10 := frameLeftRightMulConj e' x₀ (star h, 1) with hL10
  set M : ι → RealFourSpace →L[ℝ] RealFourSpace := fun n => κ • (Ring.inverse (L0 n) * L1 n) with hM
  set M₀ : RealFourSpace →L[ℝ] RealFourSpace := κ • leftRightMulCLM h 1 with hM₀
  have hM₀eq : κ • (Ring.inverse L00 * L10) = M₀ := by
    have e1 : L00 = e' x₀ := by
      show e' x₀ ∘L leftRightMulCLM (star 1) (star 1) = _
      rw [star_one, hA.2.1, ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id]
    have e2 : L10 = e' x₀ * leftRightMulCLM h 1 := by
      show e' x₀ ∘L leftRightMulCLM (star (star h)) (star 1) = _
      rw [star_star, star_one]; rfl
    rw [hM₀, e2, ← mul_assoc, ← e1, Ring.inverse_mul_cancel _ hu00, one_mul]
  have hMt : Tendsto M l (𝓝 M₀) := by
    rw [← hM₀eq]
    have hinv : Tendsto (fun n => Ring.inverse (L0 n)) l (𝓝 (Ring.inverse L00)) := by
      obtain ⟨U₀, hU₀⟩ := hu00
      have := NormedRing.inverse_continuousAt U₀
      rw [hU₀] at this
      exact this.tendsto.comp hL0t
    exact (hinv.mul hShr1.tendsto_linearPart).const_smul κ
  have hdens : ∀ᶠ n in (l : Filter ι), ∀ y,
      κ ^ 4 * (lam n ^ 4 * antiSelfDualEnergyDensity (e n) (A n) (rescalingMap (e n) (z n) (lam n) (1, 1) (c + M n y))) =
      lam' n ^ 4 * antiSelfDualEnergyDensity (e n) (A n) (rescalingMap (e n) (z' n) (lam' n) (star h, 1) y) := by
    filter_upwards [hu0] with n hn y
    have key : rescalingMap (e n) (z' n) (lam' n) (star h, 1) y =
        rescalingMap (e n) (z n) (lam n) (1, 1) (c + M n y) := rescalingMap_rescalingMap (e n) (z n) c (lam n) κ (star h, 1) hn y
    rw [key]
    show _ = (κ * lam n) ^ 4 * _
    ring
  have hM₀u : IsUnit M₀ := isUnit_smul_leftRightMulCLM hA hh hκ.ne'
  have hdet : |M₀.det| = κ ^ 4 := det_smul_leftRightMulCLM hA hh hκ
  obtain ⟨E₀, hE₀⟩ := isInvertible_of_isUnit hM₀u
  have hinj : Function.Injective (fun y => c + M₀ y) := by
    intro y y' hyy
    have h1 : M₀ y = M₀ y' := add_left_cancel hyy
    rw [← hE₀] at h1
    exact E₀.injective h1
  have hsurj : ∀ x, c + M₀ (E₀.symm (x - c)) = x := by
    intro x
    rw [← hE₀]
    simp
  set K' : Finset RealFourSpace := Kv.preimage (fun y => c + M₀ y) hinj.injOn with hK'def
  have hK' : ∀ y, y ∈ K' ↔ c + M₀ y ∈ Kv := fun y => Finset.mem_preimage
  have hvvasd : vv.IsSmoothAntiSelfDual := hR.limit_isSmoothAntiSelfDual
  obtain ⟨-, hvvcd, -, hvvfe, -, -, -, -, -, hvvmiff, -⟩ := (Fact.out : EnergyDensityProperties) r s V P τ hP vv hvvasd
  have hvvc : Continuous vv.energyDensity := hvvcd.continuous
  have hpos : ∀ R : ℝ, EventuallyContinuousNonnegOn (l : Filter ι)
      (fun n y => lam n ^ 4 * antiSelfDualEnergyDensity (e n) (A n) (rescalingMap (e n) (z n) (lam n) (1, 1) y)) (ball 0 R) := by
    intro R
    refine eventuallyContinuousNonnegOn_antiSelfDualEnergyDensity hGC (U := ball x₀ R₀) ?_ (fun n => ?_)
      ((hmaps0 R₀ hL.radius_pos_and_le_one.1 R).mono fun n hn => hn.2)
    · exact hL.eventually_controlled.mono fun n hn => ⟨(hn.jetDensityInequalities 0).frame_isSmoothOn, hn.contDiffOn⟩
    · exact (by have := (L0 n).continuous; fun_prop : Continuous fun y => z n + lam n • L0 n y)
  have hau : ∀ R : ℝ, TendstoUniformlyOn (fun (_ : ι) (_ : RealFourSpace) => κ ^ 4) (fun _ => |M₀.det|)
      (l : Filter ι) (ball 0 R) := by
    intro R
    rw [hdet]
    exact Metric.tendstoUniformlyOn_iff.2 fun ε hε => Eventually.of_forall fun n x _ => by simp [hε]
  have hMR := (Fact.out : WeakLimitAffineReparametrization) ι l
    (fun n y => lam n ^ 4 * antiSelfDualEnergyDensity (e n) (A n) (rescalingMap (e n) (z n) (lam n) (1, 1) y))
    (fun _ _ => κ ^ 4) vv.energyDensity Kv K' (fun w => 8 * Real.pi ^ 2 * Nv w) (fun _ => c) c M M₀ hpos hvvc
    hR.tendstoDensityAddAtoms tendsto_const_nhds hMt (isInvertible_of_isUnit hM₀u)
    (fun R => Eventually.of_forall fun n => continuousOn_const) hau hK'
  have hMR' := tendstoDensityAddAtoms_congr (u' := fun n y => lam' n ^ 4 * antiSelfDualEnergyDensity (e n) (A n)
    (rescalingMap (e n) (z' n) (lam' n) (star h, 1) y)) hdens hMR
  obtain ⟨g', v'', S, N'', μ, hok, hvc, hjb, hmass, hNpos, hmc⟩ :=
    (Fact.out : RescaledBubbleLimitAtPoint) r s V P τ hP ι l C K e A j x₀ R₀ e' hL z' lam' (star h, 1) hScl'
  obtain ⟨-, hcd'', -, hfe'', -, -, -, -, -, hmiff'', -⟩ := (Fact.out : EnergyDensityProperties) r s V P τ hP v'' hok
  obtain ⟨hf, hS, hm⟩ := (Fact.out : WeakLimitUnique) ι l
    (fun n y => lam' n ^ 4 * antiSelfDualEnergyDensity (e n) (A n) (rescalingMap (e n) (z' n) (lam' n) (star h, 1) y)) v''.energyDensity
    (fun y => |M₀.det| * vv.energyDensity (c + M₀ y)) S K' (fun w => 8 * Real.pi ^ 2 * N'' w)
    (fun y => 8 * Real.pi ^ 2 * Nv (c + M₀ y)) hcd''.continuous
    (continuous_const.mul (hvvc.comp (continuous_const.add M₀.continuous)))
    (fun w hw => mul_ne_zero (by positivity) (Nat.cast_ne_zero.2 (hNpos w hw).ne'))
    (fun w hw => mul_ne_zero (by positivity) (Nat.cast_ne_zero.2 (hR.charge_pos_and_lt _ ((hK' w).1 hw)).1.ne'))
    hmc hMR'
  have hSK : ∀ y, y ∈ S ↔ c + M₀ y ∈ Kv := fun y => by rw [hS]; exact hK' y
  have hen : ∀ y, v''.energyDensity y = κ ^ 4 * vv.energyDensity (c + M₀ y) := fun y => by
    rw [hf]; show |M₀.det| * _ = _; rw [hdet]
  obtain hbd : ∀ᶠ n in (l : Filter ι), ‖L0 n c‖ < ‖L00 c‖ + 1 :=
    hL0c.norm.eventually (gt_mem_nhds (lt_add_one _))
  refine ⟨⟨z', lam', (star h, 1), g', v'', S, N''⟩, ⟨hScl', ?_, ?_, hok, hvc, hjb, ?_, hmc, ?_, ⟨μ, hmass⟩,
    ?_⟩, rfl, fun y => hen y, fun y => hSK y⟩
  · show Tendsto (fun n => κ * lam n / a.scale n) l (𝓝 0)
    have := hR.tendsto_scale_div_atomScale.const_mul κ
    rw [mul_zero] at this
    simpa only [mul_div_assoc] using this
  · show Tendsto (fun n => ‖z' n - a.center n‖ / a.scale n) l (𝓝 0)
    have hup : Tendsto (fun n => ‖z n - a.center n‖ / a.scale n + lam n / a.scale n * ‖L0 n c‖) l (𝓝 0) := by
      have := hR.tendsto_dist_center_div_atomScale.add (hR.tendsto_scale_div_atomScale.mul hL0c.norm)
      rwa [zero_mul, add_zero] at this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [hG.eventually_scale_mem_Ioc] with n hn
      exact div_nonneg (norm_nonneg _) hn.1.le
    · filter_upwards [hG.eventually_scale_mem_Ioc] with n hn
      have hl := hscl.scale_pos n
      have e1 : ‖z n - a.center n‖ / a.scale n + lam n / a.scale n * ‖L0 n c‖ =
          (‖z n - a.center n‖ + lam n * ‖L0 n c‖) / a.scale n := by
        rw [add_div, mul_div_right_comm]
      rw [e1]
      refine div_le_div_of_nonneg_right ?_ hn.1.le
      calc ‖z' n - a.center n‖ = ‖(z n - a.center n) + lam n • L0 n c‖ := by
            congr 1; show z n + lam n • L0 n c - a.center n = _; abel
        _ ≤ ‖z n - a.center n‖ + ‖lam n • L0 n c‖ := norm_add_le _ _
        _ = ‖z n - a.center n‖ + lam n * ‖L0 n c‖ := by rw [norm_smul, Real.norm_of_nonneg hl.le]
  · set Cn : ℝ := max (max κ⁻¹ 1) (‖L00 c‖ + 1) with hCn
    have hCκ : κ⁻¹ ≤ Cn := le_max_of_le_left (le_max_left _ _)
    have hC1 : 1 ≤ Cn := le_max_of_le_left (le_max_right _ _)
    have hCL : ‖L00 c‖ + 1 ≤ Cn := le_max_right _ _
    have hNC := (Fact.out : NeckEstimates) ι l (fun n x => √(j n 0 x)) z lam a.scale
      (hG.eventually_scale_mem_Ioc.mono fun n hn => ⟨hscl.scale_pos n, hn.1⟩) hR.neckPointwiseDecay
    refine hNC.2.2 (fun n x => √(j n 0 x)) z' lam' a.scale id x₀ 1 1 Cn one_pos one_pos
      (by linarith) (fun x _ y _ => ⟨(one_mul _).le, le_mul_of_one_le_left (norm_nonneg _) hC1⟩)
      hz't ?_
    filter_upwards [hG.eventually_scale_mem_Ioc, hbd] with n hn hb
    have hl := hscl.scale_pos n
    refine ⟨mul_pos hκ hl, hn.1, ?_, le_mul_of_one_le_left hn.1.le hC1, hn.2.trans hC1, ?_,
      fun x _ => le_mul_of_one_le_left (Real.sqrt_nonneg _) hC1⟩
    · show lam n ≤ Cn * (κ * lam n)
      calc lam n = κ⁻¹ * (κ * lam n) := by field_simp
        _ ≤ Cn * (κ * lam n) := mul_le_mul_of_nonneg_right hCκ (by positivity)
    · show ‖z n + lam n • L0 n c - z n‖ ≤ Cn * lam n
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hl.le, mul_comm]
      exact mul_le_mul_of_nonneg_right (hb.le.trans hCL) hl.le
  · intro w hw
    have hw0 : w ∈ S := hw
    refine ⟨hNpos w hw0, ?_⟩
    have hw' : c + M₀ w ∈ Kv := (hSK w).1 hw0
    have h8 := hm w hw0
    have heq : N'' w = Nv (c + M₀ w) := by
      have h8' : (8 * Real.pi ^ 2 : ℝ) ≠ 0 := by positivity
      exact_mod_cast mul_left_cancel₀ h8' h8
    show N'' w < a.charge
    rw [heq]
    exact (hR.charge_pos_and_lt _ hw').2
  · intro h0
    have hz0 : ∀ y, v''.energyDensity y = 0 := by
      intro y
      rw [← hfe'' y, hmiff''.1 h0 y, norm_zero]
      norm_num
    have hvz : ∀ x, vv.energyDensity x = 0 := by
      intro x
      have := hen (E₀.symm (x - c))
      rw [hz0, hsurj] at this
      have hk : κ ^ 4 ≠ 0 := by positivity
      exact (mul_eq_zero.1 this.symm).resolve_left hk
    have hvm : vv.energy = 0 := hvvmiff.2 fun x => by
      have := hvvfe x
      rw [hvz x] at this
      exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
    obtain ⟨w, hw, w', hw', hne⟩ := hR.exists_ne_mem_of_energy_eq_zero hvm
    refine ⟨E₀.symm (w - c), (hSK _).2 (by rw [hsurj]; exact hw), E₀.symm (w' - c),
      (hSK _).2 (by rw [hsurj]; exact hw'), fun heq => hne ?_⟩
    rw [← hsurj w, ← hsurj w', heq]

instance instFactBubbleRecentering
    [Fact RescaledBubbleLimitAtPoint] [Fact WeakLimitAffineReparametrization] [Fact WeakLimitUnique] [Fact NeckEstimates] [Fact CoordinatePotentialComparison] [Fact EnergyDensityProperties]
    [Fact LeftRightMulIsDoubleCover] [Fact GaugeConnectionIdentities] : Fact ResolvingNodeAffineInvariance := ⟨resolvingNodeAffineInvariance⟩

end MonopoleEquations
