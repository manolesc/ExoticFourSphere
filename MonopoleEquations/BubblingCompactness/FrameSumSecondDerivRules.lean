import MonopoleEquations.BubblingCompactness.EllipticRegularityStatements
open scoped ContDiff Topology
open Filter Set
noncomputable section
namespace MonopoleEquations

section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

theorem contDiffOn_basisVector {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) (i : Fin 4) :
    ContDiffOn ℝ ∞ (e.basisVector i) U :=
  he.contDiffOn.clm_apply contDiffOn_const

theorem contDiffOn_frameDeriv {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) (i : Fin 4) {f : RealFourSpace → A}
    (hf : ContDiffOn ℝ ∞ f U) : ContDiffOn ℝ ∞ (e.directionalDeriv i f) U :=
  (hf.fderiv_of_isOpen he.isOpen (by simp)).clm_apply (contDiffOn_basisVector he i)
end

namespace FrameDirectionalDeriv
variable {e : Frame} {U : Set RealFourSpace} {u v : RealFourSpace → ℝ} {x : RealFourSpace}

theorem differentiableAt_of_contDiffOn (hU : IsOpen U) {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {f : RealFourSpace → A}
    (hf : ContDiffOn ℝ ∞ f U) (hx : x ∈ U) : DifferentiableAt ℝ f x :=
  (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)

theorem directionalDeriv_congr_of_eventuallyEq {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {f g : RealFourSpace → A} (i : Fin 4)
    (h : f =ᶠ[𝓝 x] g) : e.directionalDeriv i f x = e.directionalDeriv i g x := by
  simp only [Frame.directionalDeriv, h.fderiv_eq]

theorem directionalDeriv_mul (i : Fin 4) (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    e.directionalDeriv i (fun y => u y * v y) x = u x * e.directionalDeriv i v x + v x * e.directionalDeriv i u x := by
  simp [Frame.directionalDeriv, fderiv_fun_mul hu hv]

theorem directionalDeriv_add (i : Fin 4) (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    e.directionalDeriv i (fun y => u y + v y) x = e.directionalDeriv i u x + e.directionalDeriv i v x := by
  simp [Frame.directionalDeriv, fderiv_fun_add hu hv]

theorem directionalDeriv_comp (i : Fin 4) {φ : ℝ → ℝ} (hφ : DifferentiableAt ℝ φ (u x))
    (hu : DifferentiableAt ℝ u x) :
    e.directionalDeriv i (fun y => φ (u y)) x = deriv φ (u x) * e.directionalDeriv i u x := by
  have h := (hφ.hasDerivAt.comp_hasFDerivAt x hu.hasFDerivAt).fderiv
  have h' : fderiv ℝ (fun y => φ (u y)) x = deriv φ (u x) • fderiv ℝ u x := h
  simp [Frame.directionalDeriv, h']

theorem directionalDeriv_directionalDeriv_eq (he : e.IsSmoothOn U) (hu : ContDiffOn ℝ ∞ u U) (hx : x ∈ U) (i : Fin 4) :
    e.directionalDeriv i (e.directionalDeriv i u) x = fderiv ℝ (fderiv ℝ u) x (e.basisVector i x) (e.basisVector i x) +
      fderiv ℝ u x (fderiv ℝ (e.basisVector i) x (e.basisVector i x)) := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ u) x :=
    differentiableAt_of_contDiffOn he.isOpen (hu.fderiv_of_isOpen he.isOpen (by simp)) hx
  have h2 : DifferentiableAt ℝ (e.basisVector i) x := differentiableAt_of_contDiffOn he.isOpen (contDiffOn_basisVector he i) hx
  change fderiv ℝ (fun y => fderiv ℝ u y (e.basisVector i y)) x (e.basisVector i x) = _
  rw [fderiv_clm_apply h1 h2]
  simp [add_comm]

theorem fderiv_fderiv_apply_nonpos_of_isLocalMax (hU : IsOpen U) (hu : ContDiffOn ℝ ∞ u U) (hx : x ∈ U) (hm : IsLocalMax u x)
    (v : RealFourSpace) : fderiv ℝ (fderiv ℝ u) x v v ≤ 0 := by
  by_contra hpos
  rw [not_le] at hpos
  set γ : ℝ → RealFourSpace := fun t => x + t • v with hγ
  have hγc : Continuous γ := by fun_prop
  have hγ0 : γ 0 = x := by simp [hγ]
  have hγd : ∀ t, HasDerivAt γ v t := fun t => by
    have h := ((hasDerivAt_id t).smul_const v).const_add x
    rw [one_smul] at h
    exact h
  set g : ℝ → ℝ := fun t => u (γ t) with hg
  have hUn : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ U :=
    hγc.continuousAt.eventually_mem (by rw [hγ0]; exact hU.mem_nhds hx)
  have hddu : DifferentiableAt ℝ (fderiv ℝ u) (γ 0) := by
    rw [hγ0]; exact differentiableAt_of_contDiffOn hU (hu.fderiv_of_isOpen hU (by simp)) hx
  have hd1 : deriv g =ᶠ[𝓝 0] fun t => fderiv ℝ u (γ t) v := by
    filter_upwards [hUn] with t ht
    exact ((differentiableAt_of_contDiffOn hU hu ht).hasFDerivAt.comp_hasDerivAt t (hγd t)).deriv
  have hd2 : deriv (deriv g) 0 = fderiv ℝ (fderiv ℝ u) x v v := by
    rw [hd1.deriv_eq]
    have h1 : HasDerivAt (fun t => fderiv ℝ u (γ t)) (fderiv ℝ (fderiv ℝ u) (γ 0) v) 0 :=
      hddu.hasFDerivAt.comp_hasDerivAt 0 (hγd 0)
    have h2 := h1.clm_apply (hasDerivAt_const (0 : ℝ) v)
    rw [hγ0] at h2
    simpa using h2.deriv
  have hd0 : deriv g 0 = 0 := by
    rw [hd1.eq_of_nhds]; simp [hγ0, hm.fderiv_eq_zero]
  have hgc : ContinuousAt g 0 := by
    have : ContinuousAt u (γ 0) := by rw [hγ0]; exact (differentiableAt_of_contDiffOn hU hu hx).continuousAt
    exact ContinuousAt.comp (f := γ) this hγc.continuousAt
  have hmin : IsLocalMin g 0 :=
    isLocalMin_of_deriv_deriv_pos (by rw [hd2]; exact hpos) hd0 hgc
  have hmax : IsLocalMax g 0 := by
    have : IsLocalMax u (γ 0) := by rw [hγ0]; exact hm
    exact this.comp_continuous hγc.continuousAt
  have hconst : g =ᶠ[𝓝 0] fun _ => g 0 := by
    filter_upwards [hmin, hmax] with t h1 h2
    exact le_antisymm h2 h1
  have h0 := hconst.deriv.deriv_eq
  simp only [deriv_const', deriv_const] at h0
  linarith
end FrameDirectionalDeriv

open FrameDirectionalDeriv

theorem frameSumSecondDeriv_eq_sum_fderiv {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) {u : RealFourSpace → ℝ}
    (hu : ContDiffOn ℝ ∞ u U) {x : RealFourSpace} (hx : x ∈ U) : frameSumSecondDeriv e u x =
    ∑ i, (fderiv ℝ (fderiv ℝ u) x (e.basisVector i x) (e.basisVector i x) +
      fderiv ℝ u x (fderiv ℝ (e.basisVector i) x (e.basisVector i x))) :=
  Finset.sum_congr rfl fun i _ => directionalDeriv_directionalDeriv_eq he hu hx i

theorem frameSumSecondDeriv_nonpos_of_isLocalMax {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) {u : RealFourSpace → ℝ}
    (hu : ContDiffOn ℝ ∞ u U) {x : RealFourSpace} (hx : x ∈ U) (hm : IsLocalMax u x) :
    frameSumSecondDeriv e u x ≤ 0 ∧ ∀ i, e.directionalDeriv i u x = 0 := by
  refine ⟨?_, fun i => by simp [Frame.directionalDeriv, hm.fderiv_eq_zero]⟩
  rw [frameSumSecondDeriv_eq_sum_fderiv he hu hx]
  refine Finset.sum_nonpos fun i _ => ?_
  simpa [hm.fderiv_eq_zero] using fderiv_fderiv_apply_nonpos_of_isLocalMax he.isOpen hu hx hm (e.basisVector i x)

theorem frameSumSecondDeriv_mul {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) {u v : RealFourSpace → ℝ}
    (hu : ContDiffOn ℝ ∞ u U) (hv : ContDiffOn ℝ ∞ v U) {x : RealFourSpace} (hx : x ∈ U) :
    frameSumSecondDeriv e (fun y => u y * v y) x =
      u x * frameSumSecondDeriv e v x + v x * frameSumSecondDeriv e u x + 2 * ∑ i, e.directionalDeriv i u x * e.directionalDeriv i v x := by
  have hU := he.isOpen
  have step : ∀ i, e.directionalDeriv i (e.directionalDeriv i (fun y => u y * v y)) x =
      u x * e.directionalDeriv i (e.directionalDeriv i v) x + v x * e.directionalDeriv i (e.directionalDeriv i u) x + 2 * (e.directionalDeriv i u x * e.directionalDeriv i v x) := by
    intro i
    have h1 : e.directionalDeriv i (fun y => u y * v y) =ᶠ[𝓝 x]
        fun y => u y * e.directionalDeriv i v y + v y * e.directionalDeriv i u y := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact directionalDeriv_mul i (differentiableAt_of_contDiffOn hU hu hy) (differentiableAt_of_contDiffOn hU hv hy)
    have hdu := differentiableAt_of_contDiffOn hU (contDiffOn_frameDeriv he i hu) hx
    have hdv := differentiableAt_of_contDiffOn hU (contDiffOn_frameDeriv he i hv) hx
    have hu' := differentiableAt_of_contDiffOn hU hu hx
    have hv' := differentiableAt_of_contDiffOn hU hv hx
    have hA : DifferentiableAt ℝ (fun y => u y * e.directionalDeriv i v y) x := hu'.mul hdv
    have hB : DifferentiableAt ℝ (fun y => v y * e.directionalDeriv i u y) x := hv'.mul hdu
    rw [directionalDeriv_congr_of_eventuallyEq i h1, directionalDeriv_add i hA hB, directionalDeriv_mul i hu' hdv, directionalDeriv_mul i hv' hdu]
    ring
  simp only [frameSumSecondDeriv, step, Finset.sum_add_distrib, Finset.mul_sum]

theorem frameSumSecondDeriv_add {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) {u v : RealFourSpace → ℝ}
    (hu : ContDiffOn ℝ ∞ u U) (hv : ContDiffOn ℝ ∞ v U) {x : RealFourSpace} (hx : x ∈ U) :
    frameSumSecondDeriv e (fun y => u y + v y) x = frameSumSecondDeriv e u x + frameSumSecondDeriv e v x := by
  have hU := he.isOpen
  have step : ∀ i, e.directionalDeriv i (e.directionalDeriv i (fun y => u y + v y)) x =
      e.directionalDeriv i (e.directionalDeriv i u) x + e.directionalDeriv i (e.directionalDeriv i v) x := by
    intro i
    have h1 : e.directionalDeriv i (fun y => u y + v y) =ᶠ[𝓝 x] fun y => e.directionalDeriv i u y + e.directionalDeriv i v y := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact directionalDeriv_add i (differentiableAt_of_contDiffOn hU hu hy) (differentiableAt_of_contDiffOn hU hv hy)
    rw [directionalDeriv_congr_of_eventuallyEq i h1, directionalDeriv_add i (differentiableAt_of_contDiffOn hU (contDiffOn_frameDeriv he i hu) hx)
      (differentiableAt_of_contDiffOn hU (contDiffOn_frameDeriv he i hv) hx)]
  simp only [frameSumSecondDeriv, step, Finset.sum_add_distrib]

theorem directionalDeriv_comp_of_contDiffOn {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) {u : RealFourSpace → ℝ} {φ : ℝ → ℝ}
    {I : Set ℝ} (hI : IsOpen I) (hφ : ContDiffOn ℝ ∞ φ I) (hu : ContDiffOn ℝ ∞ u U)
    (hmap : MapsTo u U I) {x : RealFourSpace} (hx : x ∈ U) (i : Fin 4) :
    e.directionalDeriv i (fun y => φ (u y)) x = deriv φ (u x) * e.directionalDeriv i u x :=
  directionalDeriv_comp i ((hφ.contDiffAt (hI.mem_nhds (hmap hx))).differentiableAt (by simp))
    (differentiableAt_of_contDiffOn he.isOpen hu hx)

theorem frameSumSecondDeriv_comp {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) {u : RealFourSpace → ℝ} {φ : ℝ → ℝ}
    {I : Set ℝ} (hI : IsOpen I) (hφ : ContDiffOn ℝ ∞ φ I) (hu : ContDiffOn ℝ ∞ u U)
    (hmap : MapsTo u U I) {x : RealFourSpace} (hx : x ∈ U) :
    frameSumSecondDeriv e (fun y => φ (u y)) x =
      deriv φ (u x) * frameSumSecondDeriv e u x + deriv (deriv φ) (u x) * frameGradientSq e u x := by
  have hU := he.isOpen
  have hφ' : ContDiffOn ℝ ∞ (deriv φ) I := hφ.deriv_of_isOpen hI (by simp)
  have step : ∀ i, e.directionalDeriv i (e.directionalDeriv i (fun y => φ (u y))) x =
      deriv φ (u x) * e.directionalDeriv i (e.directionalDeriv i u) x + deriv (deriv φ) (u x) * (e.directionalDeriv i u x) ^ 2 := by
    intro i
    have h1 : e.directionalDeriv i (fun y => φ (u y)) =ᶠ[𝓝 x] fun y => deriv φ (u y) * e.directionalDeriv i u y := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact directionalDeriv_comp_of_contDiffOn he hI hφ hu hmap hy i
    have hdφ : DifferentiableAt ℝ (deriv φ) (u x) :=
      (hφ'.contDiffAt (hI.mem_nhds (hmap hx))).differentiableAt (by simp)
    have hu' := differentiableAt_of_contDiffOn hU hu hx
    have hB : DifferentiableAt ℝ (fun y => deriv φ (u y)) x := hdφ.comp x hu'
    rw [directionalDeriv_congr_of_eventuallyEq i h1, directionalDeriv_mul i hB (differentiableAt_of_contDiffOn hU (contDiffOn_frameDeriv he i hu) hx), directionalDeriv_comp i hdφ hu']
    ring
  simp only [frameSumSecondDeriv, frameGradientSq, step, Finset.sum_add_distrib, Finset.mul_sum]

theorem frameSumSecondDerivRules : FrameSumSecondDerivRules := fun _ _ he =>
  ⟨fun _ hu _ hx hm => frameSumSecondDeriv_nonpos_of_isLocalMax he hu hx hm,
   fun _ _ hu hv _ hx => ⟨frameSumSecondDeriv_mul he hu hv hx, frameSumSecondDeriv_add he hu hv hx⟩,
   fun _ _ _ hI hφ hu hmap _ hx => ⟨frameSumSecondDeriv_comp he hI hφ hu hmap hx,
     fun i => directionalDeriv_comp_of_contDiffOn he hI hφ hu hmap hx i⟩,
   fun _ hu _ hx => frameSumSecondDeriv_eq_sum_fderiv he hu hx⟩

instance instFactFrameSumSecondDerivRules : Fact FrameSumSecondDerivRules := ⟨frameSumSecondDerivRules⟩

end MonopoleEquations
