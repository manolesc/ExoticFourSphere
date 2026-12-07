import MonopoleEquations.QuotientGluingModel.LocalDiffeomorphAtCalculus
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.TorusTubeCoordinates

noncomputable def angleExp (x : (ℝ × ℝ) × ℂ) : CircleProdCircle × ℂ := ((Circle.exp x.1.1, Circle.exp x.1.2), x.2)

noncomputable def relativeArg (a : ℝ) (c : Circle) : ℝ := Complex.arg ((c * (Circle.exp a)⁻¹ : Circle) : ℂ)

noncomputable def liftAngles (a b : ℝ) (y : CircleProdCircle × ℂ) : (ℝ × ℝ) × ℂ :=
  ((a + relativeArg a y.1.1, b + relativeArg b y.1.2), y.2)

theorem contDiffAt_arg_of_mem_slitPlane {z : ℂ} (hz : z ∈ Complex.slitPlane) : ContDiffAt ℝ ∞ Complex.arg z := by
  have h2 : ContDiffAt ℝ ∞ Complex.log z := (Complex.contDiffAt_log hz).restrict_scalars ℝ
  have h4 := Complex.imCLM.contDiff.contDiffAt.comp z h2
  refine h4.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
  simp [Complex.log_im]

theorem contMDiffAt_relativeArg (a : ℝ) {c : Circle}
    (hc : ((c * (Circle.exp a)⁻¹ : Circle) : ℂ) ∈ Complex.slitPlane) :
    ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ (relativeArg a) c := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := Complex.finrank_real_complex_fact
  have h1 : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle => (z : ℂ)) := contMDiff_coe_sphere
  have h2 : ContMDiff (𝓡 1) (𝓡 1) ∞ (fun z : Circle => z * (Circle.exp a)⁻¹) :=
    contMDiff_id.mul contMDiff_const
  exact (contDiffAt_arg_of_mem_slitPlane hc).contMDiffAt.comp c ((h1.comp h2).contMDiffAt)

theorem relativeArg_circleExp {a x : ℝ} (h : |x - a| < Real.pi) : relativeArg a (Circle.exp x) = x - a := by
  rw [relativeArg, ← Circle.exp_neg, ← Circle.exp_add, ← sub_eq_add_neg]
  rw [abs_lt] at h
  exact Circle.arg_exp h.1 h.2.le

theorem circleExp_add_relativeArg (a : ℝ) (c : Circle) : Circle.exp (a + relativeArg a c) = c := by
  rw [Circle.exp_add, relativeArg, Circle.exp_arg]
  simp

theorem abs_relativeArg_lt_pi (a : ℝ) {c : Circle}
    (hc : ((c * (Circle.exp a)⁻¹ : Circle) : ℂ) ∈ Complex.slitPlane) : |relativeArg a c| < Real.pi := by
  rw [Complex.mem_slitPlane_iff_arg] at hc
  rw [abs_lt, relativeArg]
  exact ⟨Complex.neg_pi_lt_arg _, lt_of_le_of_ne (Complex.arg_le_pi _) hc.1⟩

theorem circleExp_mem_slitPlane {x : ℝ} (h : |x| < Real.pi) : ((Circle.exp x : Circle) : ℂ) ∈ Complex.slitPlane := by
  rw [abs_lt] at h
  rw [Complex.mem_slitPlane_iff_arg, Circle.arg_exp h.1 h.2.le]
  exact ⟨h.2.ne, by simp⟩

theorem isLocalDiffeomorphAt_angleExp (x : (ℝ × ℝ) × ℂ) : IsLocalDiffeomorphAt 𝓘(ℝ, (ℝ × ℝ) × ℂ) modelWithCornersTorusComplex ∞ angleExp x := by
  set a := x.1.1
  set b := x.1.2
  let S : Set ((ℝ × ℝ) × ℂ) := {y | |y.1.1 - a| < Real.pi ∧ |y.1.2 - b| < Real.pi}
  let T : Set (CircleProdCircle × ℂ) := {y | ((y.1.1 * (Circle.exp a)⁻¹ : Circle) : ℂ) ∈ Complex.slitPlane ∧
    ((y.1.2 * (Circle.exp b)⁻¹ : Circle) : ℂ) ∈ Complex.slitPlane}
  have hS : IsOpen S := by
    refine (isOpen_lt (by fun_prop : Continuous fun y : (ℝ × ℝ) × ℂ => |y.1.1 - a|)
      continuous_const).inter (isOpen_lt (by fun_prop : Continuous fun y : (ℝ × ℝ) × ℂ => |y.1.2 - b|)
      continuous_const)
  have hT : IsOpen T := by
    refine (Complex.isOpen_slitPlane.preimage ?_).inter (Complex.isOpen_slitPlane.preimage ?_)
    · exact continuous_subtype_val.comp ((continuous_fst.comp continuous_fst).mul continuous_const)
    · exact continuous_subtype_val.comp ((continuous_snd.comp continuous_fst).mul continuous_const)
  have hsub : ∀ (u v : ℝ), Circle.exp u * (Circle.exp v)⁻¹ = Circle.exp (u - v) := by
    intro u v; rw [← Circle.exp_neg, ← Circle.exp_add, sub_eq_add_neg]
  refine isLocalDiffeomorphAt_of_inverse_on_open (g := liftAngles a b) hS hT ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro y hy
    refine ⟨?_, ?_⟩
    · show ((Circle.exp y.1.1 * (Circle.exp a)⁻¹ : Circle) : ℂ) ∈ _
      rw [hsub]; exact circleExp_mem_slitPlane hy.1
    · show ((Circle.exp y.1.2 * (Circle.exp b)⁻¹ : Circle) : ℂ) ∈ _
      rw [hsub]; exact circleExp_mem_slitPlane hy.2
  · intro y hy
    refine ⟨?_, ?_⟩
    · simpa [liftAngles] using abs_relativeArg_lt_pi a hy.1
    · simpa [liftAngles] using abs_relativeArg_lt_pi b hy.2
  · intro y hy
    simp only [liftAngles, angleExp, relativeArg_circleExp hy.1, relativeArg_circleExp hy.2]
    ext <;> simp
  · intro y _
    simp only [liftAngles, angleExp, circleExp_add_relativeArg]
  · intro y _
    have h1 : ContMDiff 𝓘(ℝ, (ℝ × ℝ) × ℂ) 𝓘(ℝ, ℝ) ∞ (fun y : (ℝ × ℝ) × ℂ => y.1.1) :=
      (contDiff_fst.comp contDiff_fst).contMDiff
    have h2 : ContMDiff 𝓘(ℝ, (ℝ × ℝ) × ℂ) 𝓘(ℝ, ℝ) ∞ (fun y : (ℝ × ℝ) × ℂ => y.1.2) :=
      (contDiff_snd.comp contDiff_fst).contMDiff
    have h3 : ContMDiff 𝓘(ℝ, (ℝ × ℝ) × ℂ) 𝓘(ℝ, ℂ) ∞ (fun y : (ℝ × ℝ) × ℂ => y.2) :=
      contDiff_snd.contMDiff
    exact (((contMDiff_circleExp.comp h1).prodMk (contMDiff_circleExp.comp h2)).prodMk
      h3).contMDiffAt.contMDiffWithinAt
  · intro y hy
    apply ContMDiffAt.contMDiffWithinAt
    have g1 : ContMDiffAt modelWithCornersTorusComplex (𝓡 1) ∞ (fun y : CircleProdCircle × ℂ => y.1.1) y :=
      contMDiffAt_fst.comp y contMDiffAt_fst
    have g2 : ContMDiffAt modelWithCornersTorusComplex (𝓡 1) ∞ (fun y : CircleProdCircle × ℂ => y.1.2) y :=
      contMDiffAt_snd.comp y contMDiffAt_fst
    have k1 := (contMDiffAt_relativeArg a hy.1).comp y g1
    have k2 := (contMDiffAt_relativeArg b hy.2).comp y g2
    have h1 : ContMDiffAt modelWithCornersTorusComplex 𝓘(ℝ, ℝ) ∞ (fun y : CircleProdCircle × ℂ => a + relativeArg a y.1.1) y :=
      contMDiffAt_const.add k1
    have h2 : ContMDiffAt modelWithCornersTorusComplex 𝓘(ℝ, ℝ) ∞ (fun y : CircleProdCircle × ℂ => b + relativeArg b y.1.2) y :=
      contMDiffAt_const.add k2
    have h3 : ContMDiffAt modelWithCornersTorusComplex 𝓘(ℝ, ℂ) ∞ (fun y : CircleProdCircle × ℂ => y.2) y := contMDiffAt_snd
    exact (h1.prodMk_space h2).prodMk_space h3
  · show |x.1.1 - x.1.1| < Real.pi ∧ |x.1.2 - x.1.2| < Real.pi
    simp [Real.pi_pos]

def polarMap (H : ℝ → ℝ) (q : ℝ × ℝ) : ℂ := cexp ((H q.2 : ℂ) + (q.1 : ℂ) * I)

theorem isLocalDiffeomorphAt_polarMap [Fact LocalDiffeomorphCriteria] {H : ℝ → ℝ} {q : ℝ × ℝ} (hH : ∀ᶠ h in 𝓝 q.2, ContDiffAt ℝ ∞ H h)
    (hd : deriv H q.2 ≠ 0) : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ (polarMap H) q := by
  refine (Fact.out : LocalDiffeomorphCriteria).1 (ℝ × ℝ) ℂ (polarMap H) q ?_ ?_
  · have h0 : ∀ᶠ v in 𝓝 q, ContDiffAt ℝ ∞ H v.2 := continuousAt_snd.eventually hH
    filter_upwards [h0] with v hv
    have e1 : ContDiffAt ℝ ∞ (fun v : ℝ × ℝ => (H v.2 : ℂ)) v :=
      ofRealCLM.contDiff.contDiffAt.comp v (hv.comp v contDiffAt_snd)
    have e2 : ContDiffAt ℝ ∞ (fun v : ℝ × ℝ => (v.1 : ℂ) * I) v :=
      (ofRealCLM.contDiff.contDiffAt.comp v contDiffAt_fst).mul contDiffAt_const
    exact (e1.add e2).cexp
  · have hd' : HasDerivAt H (deriv H q.2) q.2 :=
      (hH.self_of_nhds.differentiableAt (by simp)).hasDerivAt
    let K : ℝ × ℝ →L[ℝ] ℂ := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight I
    have h1 : HasFDerivAt (fun v : ℝ × ℝ => (H v.2 : ℂ))
        ((ContinuousLinearMap.toSpanSingleton ℝ ((deriv H q.2 : ℝ) : ℂ)).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) q :=
      (hd'.ofReal_comp).hasFDerivAt.comp q hasFDerivAt_snd
    have h2 : HasFDerivAt (fun v : ℝ × ℝ => (v.1 : ℂ) * I) K q := by
      have := K.hasFDerivAt (x := q)
      convert this using 1
      funext v; simp [K, Complex.real_smul]
    have h3 : HasFDerivAt (fun v : ℝ × ℝ => cexp ((H v.2 : ℂ) + (v.1 : ℂ) * I))
        (cexp ((H q.2 : ℂ) + (q.1 : ℂ) * I) •
        (((ContinuousLinearMap.toSpanSingleton ℝ ((deriv H q.2 : ℝ) : ℂ)).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) + K)) q :=
      (h1.add h2).cexp
    rw [show polarMap H = fun v : ℝ × ℝ => cexp ((H v.2 : ℂ) + (v.1 : ℂ) * I) from rfl, h3.fderiv]
    have hinj : Function.Injective (cexp ((H q.2 : ℂ) + (q.1 : ℂ) * I) •
        (((ContinuousLinearMap.toSpanSingleton ℝ ((deriv H q.2 : ℝ) : ℂ)).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) + K)) := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply, K,
        ContinuousLinearMap.toSpanSingleton_apply, Complex.real_smul,
        ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst', ContinuousLinearMap.one_apply,
        smul_eq_mul] at hv
      have hv2 := (mul_eq_zero.1 hv).resolve_left (Complex.exp_ne_zero _)
      have hre := congrArg Complex.re hv2
      have him := congrArg Complex.im hv2
      simp at hre him
      have : v.2 = 0 := by
        rcases hre with h | h
        · exact h
        · exact absurd h hd
      exact Prod.ext him this
    refine ⟨hinj, ?_⟩
    have hfr : Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ ℂ := by
      rw [Module.finrank_prod, Module.finrank_self, Complex.finrank_real_complex]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).1 hinj

def rearrange (x : (ℝ × ℝ) × ℂ) : (ℝ × ℝ) × (ℝ × ℝ) := ((x.1.1, x.2.im), (x.1.2, x.2.re))

def rearrangeSymm (q : (ℝ × ℝ) × (ℝ × ℝ)) : (ℝ × ℝ) × ℂ := ((q.1.1, q.2.1), (q.2.2 : ℂ) + (q.1.2 : ℂ) * I)

theorem isLocalDiffeomorphAt_rearrange (x : (ℝ × ℝ) × ℂ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, (ℝ × ℝ) × ℂ) 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) ∞ rearrange x := by
  refine isLocalDiffeomorphAt_of_inverse_on_open (g := rearrangeSymm) isOpen_univ isOpen_univ (mapsTo_univ _ _) (mapsTo_univ _ _) ?_ ?_ ?_ ?_
    (mem_univ x)
  · intro y _
    simp only [rearrangeSymm, rearrange]
    refine Prod.ext rfl ?_
    exact Complex.re_add_im y.2
  · intro y _
    simp [rearrangeSymm, rearrange]
  · rw [contMDiffOn_iff_contDiffOn]
    refine ContDiff.contDiffOn ?_
    have a1 : ContDiff ℝ ∞ (fun x : (ℝ × ℝ) × ℂ => x.2.im) := imCLM.contDiff.comp contDiff_snd
    have a2 : ContDiff ℝ ∞ (fun x : (ℝ × ℝ) × ℂ => x.2.re) := reCLM.contDiff.comp contDiff_snd
    exact ((contDiff_fst.comp contDiff_fst).prodMk a1).prodMk ((contDiff_snd.comp contDiff_fst).prodMk a2)
  · rw [contMDiffOn_iff_contDiffOn]
    refine ContDiff.contDiffOn ?_
    have a1 : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × (ℝ × ℝ) => ((q.2.2 : ℂ) + (q.1.2 : ℂ) * I)) :=
      (ofRealCLM.contDiff.comp (contDiff_snd.comp contDiff_snd)).add
        ((ofRealCLM.contDiff.comp (contDiff_snd.comp contDiff_fst)).mul contDiff_const)
    exact ((contDiff_fst.comp contDiff_fst).prodMk (contDiff_fst.comp contDiff_snd)).prodMk a1

def coverCoords (H : ℝ → ℝ) (D : ℝ × ℝ → ℂ) (x : (ℝ × ℝ) × ℂ) : ComplexTwoSpace :=
  ((Real.exp (H x.2.im) : ℝ) * (Circle.exp x.1.1 : ℂ), D (x.1.2, x.2.re))

theorem coverCoords_eq_prodMap_comp_rearrange (H : ℝ → ℝ) (D : ℝ × ℝ → ℂ) : coverCoords H D = Prod.map (polarMap H) D ∘ rearrange := by
  funext x
  simp only [coverCoords, Function.comp, rearrange, Prod.map, polarMap, Circle.coe_exp, ofReal_exp, ← Complex.exp_add]

theorem isLocalDiffeomorphAt_coverCoords [Fact LocalDiffeomorphCriteria] {H : ℝ → ℝ} {D : ℝ × ℝ → ℂ} {x : (ℝ × ℝ) × ℂ}
    (hH : ∀ᶠ h in 𝓝 x.2.im, ContDiffAt ℝ ∞ H h) (hd : deriv H x.2.im ≠ 0)
    (hD : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ D (x.1.2, x.2.re)) :
    IsLocalDiffeomorphAt 𝓘(ℝ, (ℝ × ℝ) × ℂ) modelComplexTwoSpace ∞ (coverCoords H D) x := by
  rw [coverCoords_eq_prodMap_comp_rearrange]
  exact isLocalDiffeomorphAt_comp (isLocalDiffeomorphAt_prodMap (isLocalDiffeomorphAt_polarMap (q := (x.1.1, x.2.im)) hH hd) hD) (isLocalDiffeomorphAt_rearrange x) rfl

end MonopoleEquations.TorusTubeCoordinates
