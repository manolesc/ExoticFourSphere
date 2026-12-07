import MonopoleEquations.BubblingCompactness.DirectionalDerivativeCalculus
open scoped ContDiff Topology RealInnerProductSpace
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace GaugeTransformCovariance
variable {r s : ℕ} {e : Frame} {U : Set RealFourSpace} {x : RealFourSpace} {A : GaugePotential r s} {g : RealFourSpace → GaugeAmbientAlgebra r s}

theorem contDiffOn_gaugePotential_apply (hA : ContDiffOn ℝ ∞ A U) (k : Fin 4) : ContDiffOn ℝ ∞ (fun y => A y k) U :=
  (contDiffOn_piLp 2).1 hA k

theorem gaugeTransform_apply (i : Fin 4) : gaugeTransform e g A x i =
    InfinitesimalGaugeAlgebra.adjointAction (g x) (A x i) - InfinitesimalGaugeAlgebra.ofGaugeAlgebra (e.directionalDeriv i g x * star (g x)) := rfl

theorem directionalDeriv_star (hg : DifferentiableAt ℝ g x) (i : Fin 4) :
    e.directionalDeriv i (fun y => star (g y)) x = star (e.directionalDeriv i g x) :=
  directionalDeriv_continuousLinearMap GaugeAlgebraBracketFormulas.starCLM hg i

theorem differentiableAt_star (hg : DifferentiableAt ℝ g x) : DifferentiableAt ℝ (fun y => star (g y)) x :=
  (GaugeAlgebraBracketFormulas.starCLM (r := r) (s := s)).differentiableAt.comp x hg

theorem isSmoothUnitaryOn_star (hg : IsSmoothUnitaryOn g U) : IsSmoothUnitaryOn (fun y => star (g y)) U :=
  ⟨GaugeAlgebraBracketFormulas.starCLM.contDiff.comp_contDiffOn hg.contDiffOn, fun y hy => Unitary.star_mem (hg.mem_unitary y hy)⟩

theorem isSmoothUnitaryOn_mul {h : RealFourSpace → GaugeAmbientAlgebra r s} (hh : IsSmoothUnitaryOn h U) (hg : IsSmoothUnitaryOn g U) :
    IsSmoothUnitaryOn (fun y => h y * g y) U :=
  ⟨hh.contDiffOn.mul hg.contDiffOn, fun y hy => mul_mem (hh.mem_unitary y hy) (hg.mem_unitary y hy)⟩

theorem star_directionalDeriv_mul_star_eq_neg (hU : IsOpen U) (hg : IsSmoothUnitaryOn g U) (hx : x ∈ U) (i : Fin 4) :
    star (e.directionalDeriv i g x * star (g x)) = -(e.directionalDeriv i g x * star (g x)) := by
  have hd := differentiableAt_of_contDiffOn_of_isOpen hU hg.contDiffOn hx
  have h0 : e.directionalDeriv i (fun y => g y * star (g y)) x = 0 := by
    rw [directionalDeriv_congr_of_eqOn hU hx (g := fun _ => (1 : GaugeAmbientAlgebra r s))
      (fun y hy => Unitary.mul_star_self_of_mem (hg.mem_unitary y hy)) i]
    exact directionalDeriv_const _ i
  rw [directionalDeriv_mul hd (differentiableAt_star hd), directionalDeriv_star hd] at h0
  rw [star_mul, star_star]
  exact eq_neg_iff_add_eq_zero.mpr (by rw [add_comm]; exact h0)

theorem toGaugeAlgebra_gaugeTransform (hU : IsOpen U) (hg : IsSmoothUnitaryOn g U) (hx : x ∈ U) (i : Fin 4) :
    InfinitesimalGaugeAlgebra.toGaugeAlgebra (gaugeTransform e g A x i) =
      g x * InfinitesimalGaugeAlgebra.toGaugeAlgebra (A x i) * star (g x) - e.directionalDeriv i g x * star (g x) := by
  rw [gaugeTransform_apply, map_sub, InfinitesimalGaugeAlgebra.toGaugeAlgebra_adjointAction, InfinitesimalGaugeAlgebra.toGaugeAlgebra_ofGaugeAlgebra_of_star_eq_neg (star_directionalDeriv_mul_star_eq_neg hU hg hx i)]

theorem directionalDeriv_eq_sub_toGaugeAlgebra_gaugeTransform (hU : IsOpen U) (hg : IsSmoothUnitaryOn g U) (hx : x ∈ U) (i : Fin 4) :
    e.directionalDeriv i g x = g x * InfinitesimalGaugeAlgebra.toGaugeAlgebra (A x i) - InfinitesimalGaugeAlgebra.toGaugeAlgebra (gaugeTransform e g A x i) * g x := by
  have h1 := Unitary.star_mul_self_of_mem (hg.mem_unitary x hx)
  have h2 : ∀ X : GaugeAmbientAlgebra r s, X * star (g x) * g x = X := fun X => by rw [mul_assoc, h1, mul_one]
  rw [toGaugeAlgebra_gaugeTransform hU hg hx, sub_mul, h2, h2, sub_sub_cancel]

theorem toGaugeAlgebra_gaugeTransform_mul (hU : IsOpen U) (hg : IsSmoothUnitaryOn g U) (hx : x ∈ U) (i : Fin 4) :
    InfinitesimalGaugeAlgebra.toGaugeAlgebra (gaugeTransform e g A x i) * g x = g x * InfinitesimalGaugeAlgebra.toGaugeAlgebra (A x i) - e.directionalDeriv i g x := by
  rw [directionalDeriv_eq_sub_toGaugeAlgebra_gaugeTransform (e := e) (A := A) hU hg hx i]; abel

theorem star_mul_toGaugeAlgebra_gaugeTransform (hU : IsOpen U) (hg : IsSmoothUnitaryOn g U) (hx : x ∈ U) (i : Fin 4) :
    star (g x) * InfinitesimalGaugeAlgebra.toGaugeAlgebra (gaugeTransform e g A x i) =
      InfinitesimalGaugeAlgebra.toGaugeAlgebra (A x i) * star (g x) + star (e.directionalDeriv i g x) := by
  have h := congrArg star (toGaugeAlgebra_gaugeTransform_mul (e := e) (A := A) hU hg hx i)
  simp only [star_mul, star_sub, InfinitesimalGaugeAlgebra.star_toGaugeAlgebra] at h
  calc star (g x) * InfinitesimalGaugeAlgebra.toGaugeAlgebra (gaugeTransform e g A x i)
      = -(star (g x) * -InfinitesimalGaugeAlgebra.toGaugeAlgebra (gaugeTransform e g A x i)) := by noncomm_ring
    _ = -(-InfinitesimalGaugeAlgebra.toGaugeAlgebra (A x i) * star (g x) - star (e.directionalDeriv i g x)) := by rw [h]
    _ = _ := by noncomm_ring

theorem contDiffOn_gaugeTransform (he : e.IsSmoothOn U) (hA : ContDiffOn ℝ ∞ A U) (hg : IsSmoothUnitaryOn g U) :
    ContDiffOn ℝ ∞ (gaugeTransform e g A) U := by
  refine (contDiffOn_piLp 2).2 fun i => ?_
  simp only [gaugeTransform_apply]
  exact ((InfinitesimalGaugeAlgebra.contDiff_adjointAction.comp_contDiffOn hg.contDiffOn).clm_apply (contDiffOn_gaugePotential_apply hA i)).sub
    (InfinitesimalGaugeAlgebra.ofGaugeAlgebra.contDiff.comp_contDiffOn ((contDiffOn_directionalDeriv he i hg.contDiffOn).mul
      (GaugeAlgebraBracketFormulas.starCLM.contDiff.comp_contDiffOn hg.contDiffOn)))

end GaugeTransformCovariance
end MonopoleEquations
