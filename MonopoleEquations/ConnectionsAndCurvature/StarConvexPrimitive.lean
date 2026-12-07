import MonopoleEquations.ConnectionsAndCurvature.ParametricIntegralSmoothness
open scoped ContDiff Topology Interval
open MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace RadialHomotopyIntegral
variable {H W : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

def radialHomotopyPreimage (z : H) (U : Set H) : Set (ℝ × H) := {p | z + p.1 • (p.2 - z) ∈ U}

theorem isOpen_radialHomotopyPreimage {z : H} {U : Set H} (hU : IsOpen U) : IsOpen (radialHomotopyPreimage z U) :=
  hU.preimage (by fun_prop)

theorem add_smul_sub_mem_of_starConvex {z : H} {U : Set H} (hz : StarConvex ℝ z U) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    {y : H} (hy : y ∈ U) : z + t • (y - z) ∈ U := by
  have := hz hy (sub_nonneg.2 ht.2) ht.1 (by ring)
  convert this using 1
  rw [smul_sub, sub_smul, one_smul]; abel

theorem unitInterval_prod_subset_radialHomotopyPreimage {z : H} {U : Set H} (hz : StarConvex ℝ z U) : Icc (0:ℝ) 1 ×ˢ U ⊆ radialHomotopyPreimage z U := by
  rintro ⟨t, y⟩ ⟨ht, hy⟩
  exact add_smul_sub_mem_of_starConvex hz ht hy

theorem hasFDerivAt_homothety (z : H) (t : ℝ) (x : H) :
    HasFDerivAt (fun y : H => z + t • (y - z)) (t • ContinuousLinearMap.id ℝ H) x :=
  (((hasFDerivAt_id x).sub_const z).const_smul t).const_add z

theorem hasDerivAt_lineMap (z x : H) (t : ℝ) :
    HasDerivAt (fun s : ℝ => z + s • (x - z)) (x - z) t := by
  simpa using ((hasDerivAt_id t).smul_const (x - z)).const_add z

theorem hasFDerivAt_apply_homothety_sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : H → H →L[ℝ] E} {z x : H} {t : ℝ}
    (hd : DifferentiableAt ℝ c (z + t • (x - z))) :
    HasFDerivAt (fun y => c (z + t • (y - z)) (y - z))
      ((c (z + t • (x - z))).comp (ContinuousLinearMap.id ℝ H) +
        ((fderiv ℝ c (z + t • (x - z))).comp (t • ContinuousLinearMap.id ℝ H)).flip (x - z)) x :=
  (hd.hasFDerivAt.comp x (hasFDerivAt_homothety z t x)).clm_apply ((hasFDerivAt_id x).sub_const z)

theorem hasFDerivAt_apply_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {β : H → H →L[ℝ] H →L[ℝ] E} {x : H} (h : DifferentiableAt ℝ β x) (v w : H) :
    HasFDerivAt (fun y => β y v w) ((ContinuousLinearMap.apply ℝ E w ∘L
      ContinuousLinearMap.apply ℝ (H →L[ℝ] E) v) ∘L fderiv ℝ β x) x :=
  (ContinuousLinearMap.apply ℝ E w ∘L ContinuousLinearMap.apply ℝ (H →L[ℝ] E) v).hasFDerivAt.comp x
    h.hasFDerivAt

theorem fderiv_antisymm_of_antisymm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {β : H → H →L[ℝ] H →L[ℝ] E} {U : Set H} (hU : IsOpen U) {x : H} (hx : x ∈ U)
    (h : DifferentiableAt ℝ β x) (hs : ∀ y ∈ U, ∀ v w, β y v w = -β y w v) (u v w : H) :
    fderiv ℝ β x u v w = -fderiv ℝ β x u w v := by
  have h1 := hasFDerivAt_apply_apply h v w
  have h2 := (hasFDerivAt_apply_apply h w v).neg
  have h3 : HasFDerivAt (fun y => β y v w) (-((ContinuousLinearMap.apply ℝ E v ∘L
      ContinuousLinearMap.apply ℝ (H →L[ℝ] E) w) ∘L fderiv ℝ β x)) x :=
    h2.congr_of_eventuallyEq (Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy => hs y hy v w)
  have := congrArg (fun L => L u) (h1.unique h3)
  simpa using this

theorem exists_primitive_of_fderiv_symm {U : Set H} {z : H} {α : H → H →L[ℝ] W} (hU : IsOpen U)
    (hz : StarConvex ℝ z U) (hα : ContDiffOn ℝ ∞ α U)
    (hsym : ∀ x ∈ U, ∀ v w, fderiv ℝ α x v w = fderiv ℝ α x w v) :
    ∃ f : H → W, ContDiffOn ℝ ∞ f U ∧ ∀ x ∈ U, HasFDerivAt f (α x) x := by
  set F : ℝ × H → W := fun p => α (z + p.1 • (p.2 - z)) (p.2 - z) with hFdef
  have hF : ContDiffOn ℝ ∞ F (radialHomotopyPreimage z U) :=
    (hα.comp (by fun_prop : ContDiff ℝ ∞ (fun p : ℝ × H => z + p.1 • (p.2 - z))).contDiffOn
      (fun p hp => hp)).clm_apply (by fun_prop)
  refine ⟨fun y => ∫ t in (0:ℝ)..1, F (t, y),
    contDiffOn_integral_unitInterval (isOpen_radialHomotopyPreimage hU) hU hF (unitInterval_prod_subset_radialHomotopyPreimage hz), fun x hx => ?_⟩
  convert hasFDerivAt_integral_fderivSnd (isOpen_radialHomotopyPreimage hU) hF (unitInterval_prod_subset_radialHomotopyPreimage hz) hx using 1
  have hdiff : ∀ t ∈ Icc (0:ℝ) 1, DifferentiableAt ℝ α (z + t • (x - z)) := fun t ht =>
    (hα.contDiffAt (hU.mem_nhds (add_smul_sub_mem_of_starConvex hz ht hx))).differentiableAt (by simp)
  have hpd : ∀ t ∈ Icc (0:ℝ) 1, ∀ v, fderivSnd F (t, x) v =
      α (z + t • (x - z)) v + t • fderiv ℝ α (z + t • (x - z)) v (x - z) := by
    intro t ht v
    have := (hasFDerivAt_fderivSnd (isOpen_radialHomotopyPreimage hU) hF (unitInterval_prod_subset_radialHomotopyPreimage hz ⟨ht, hx⟩)).unique
      (hasFDerivAt_apply_homothety_sub (hdiff t ht))
    rw [this]; simp
  have hcont : ContinuousOn (fun t : ℝ => fderivSnd F (t, x)) (Icc 0 1) :=
    (contDiffOn_fderivSnd (isOpen_radialHomotopyPreimage hU) hF).continuousOn.comp (Continuous.continuousOn (by fun_prop))
      (fun t ht => unitInterval_prod_subset_radialHomotopyPreimage hz ⟨ht, hx⟩)
  ext v
  rw [ContinuousLinearMap.intervalIntegral_apply (hcont.intervalIntegrable_of_Icc zero_le_one)]
  have hft : ∀ t ∈ uIcc (0:ℝ) 1, HasDerivAt (fun s : ℝ => s • α (z + s • (x - z)) v)
      (fderivSnd F (t, x) v) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have h1 : HasDerivAt (fun s : ℝ => α (z + s • (x - z)) v)
        (fderiv ℝ α (z + t • (x - z)) (x - z) v) t := by
      have := ((ContinuousLinearMap.apply ℝ W v).hasFDerivAt.comp _ (hdiff t ht).hasFDerivAt
        ).comp_hasDerivAt t (hasDerivAt_lineMap z x t)
      exact this
    have h2 : HasDerivAt (fun s : ℝ => s • α (z + s • (x - z)) v)
        (t • fderiv ℝ α (z + t • (x - z)) (x - z) v + (1 : ℝ) • α (z + t • (x - z)) v) t :=
      (hasDerivAt_id' t).smul h1
    convert h2 using 1
    rw [hpd t ht v, hsym _ (add_smul_sub_mem_of_starConvex hz ht hx)]
    simp [add_comm]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hft
    ((ContinuousLinearMap.apply ℝ W v).continuous.comp_continuousOn hcont
      |>.intervalIntegrable_of_Icc zero_le_one)]
  simp

end RadialHomotopyIntegral
end MonopoleEquations
