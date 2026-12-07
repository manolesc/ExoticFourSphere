import MonopoleEquations.ConnectionsAndCurvature.LocalIsometryPullbackMetric
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace LocalIsometryFrameChange

variable {e e' : Frame} {U U' : Set RealFourSpace} {ψ : RealFourSpace → RealFourSpace} {O : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)} {x : RealFourSpace}

theorem differentiableAt_frameChange_coord (h : e.IsLocalIsometry U e' U' ψ O) (hx : x ∈ U) (m j : Fin 4) :
    DifferentiableAt ℝ (fun y => O y (EuclideanSpace.single j (1 : ℝ) : RealFourSpace) m) x :=
  h.source_smoothOn.differentiableAt (contDiffOn_frameChange_coord h m j) hx

theorem directionalDeriv_directionalDeriv_comp (h : e.IsLocalIsometry U e' U' ψ O) (hx : x ∈ U) {f : RealFourSpace → ℝ} (hf : ContDiffOn ℝ ∞ f U')
    (i j : Fin 4) : e.directionalDeriv i (e.directionalDeriv j (fun y => f (ψ y))) x =
      ∑ q, e.directionalDeriv i (fun y => O y (EuclideanSpace.single j (1 : ℝ) : RealFourSpace) q) x * e'.directionalDeriv q f (ψ x) +
      ∑ q, ∑ p, O x (EuclideanSpace.single j (1 : ℝ) : RealFourSpace) q *
        (O x (EuclideanSpace.single i (1 : ℝ) : RealFourSpace) p * e'.directionalDeriv p (e'.directionalDeriv q f) (ψ x)) := by
  have hev : e.directionalDeriv j (fun y => f (ψ y)) =ᶠ[𝓝 x]
      fun y => ∑ q, O y (EuclideanSpace.single j (1 : ℝ) : RealFourSpace) q * e'.directionalDeriv q f (ψ y) :=
    Filter.eventually_of_mem (h.source_smoothOn.isOpen.mem_nhds hx) fun y hy => by
      rw [directionalDeriv_comp h hy (h.target_smoothOn.differentiableAt hf (h.mapsTo hy))]
      rfl
  have hψ : DifferentiableAt ℝ ψ x := h.source_smoothOn.differentiableAt h.contDiffOn hx
  have hq : ∀ q, DifferentiableAt ℝ (fun y => e'.directionalDeriv q f (ψ y)) x := fun q =>
    (h.target_smoothOn.differentiableAt (h.target_smoothOn.contDiffOn_directionalDeriv hf q) (h.mapsTo hx)).comp x hψ
  rw [Frame.directionalDeriv_congr hev i, Frame.directionalDeriv_sum
    (f := fun q y => O y (EuclideanSpace.single j (1 : ℝ) : RealFourSpace) q * e'.directionalDeriv q f (ψ y)) _
    (fun q _ => (differentiableAt_frameChange_coord h hx q j).mul (hq q)) i,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Frame.directionalDeriv_mul (differentiableAt_frameChange_coord h hx q j) (hq q),
    directionalDeriv_comp h hx (h.target_smoothOn.differentiableAt (h.target_smoothOn.contDiffOn_directionalDeriv hf q) (h.mapsTo hx)) i, Finset.mul_sum]
  rfl

theorem sum_structureCoeff_mul_frameChange_eq (h : e.IsLocalIsometry U e' U' ψ O) (hx : x ∈ U) (i j m : Fin 4) :
    ∑ k, e.structureCoeff i j k x * O x (EuclideanSpace.single k (1 : ℝ) : RealFourSpace) m =
      e.directionalDeriv i (fun y => O y (EuclideanSpace.single j (1 : ℝ) : RealFourSpace) m) x -
      e.directionalDeriv j (fun y => O y (EuclideanSpace.single i (1 : ℝ) : RealFourSpace) m) x +
      ∑ p, ∑ q, O x (EuclideanSpace.single i (1 : ℝ) : RealFourSpace) p *
        O x (EuclideanSpace.single j (1 : ℝ) : RealFourSpace) q * e'.structureCoeff p q m (ψ x) := by
  set g : RealFourSpace →L[ℝ] ℝ := (EuclideanSpace.proj m : RealFourSpace →L[ℝ] ℝ).comp (e'.coframe (ψ x)) with hg
  have hgs : ContDiffOn ℝ ∞ (⇑g) U' := g.contDiff.contDiffOn
  have hd1 : ∀ z q, e'.directionalDeriv q (⇑g) z = g (e'.basisVector q z) := fun z q => by
    show fderiv ℝ g z (e'.basisVector q z) = _
    rw [ContinuousLinearMap.fderiv]
  have hδ : ∀ q, e'.directionalDeriv q (⇑g) (ψ x) = if m = q then 1 else 0 := fun q => by
    rw [hd1]
    simp [hg, Frame.basisVector, h.target_smoothOn.coframe_apply_frame (h.mapsTo hx), PiLp.single_apply]
  have hF : ContDiffOn ℝ ∞ (fun y => g (ψ y)) U := g.contDiff.comp_contDiffOn h.contDiffOn
  have hc := h.source_smoothOn.directionalDeriv_commutator hF hx i j
  have hk : ∀ k, e.directionalDeriv k (fun y => g (ψ y)) x = O x (EuclideanSpace.single k (1 : ℝ) : RealFourSpace) m :=
    fun k => by
      rw [directionalDeriv_comp h hx (g.differentiableAt) k]
      simp [hδ]
  simp only [hk, smul_eq_mul] at hc
  rw [← hc, directionalDeriv_directionalDeriv_comp h hx hgs, directionalDeriv_directionalDeriv_comp h hx hgs]
  simp only [hδ, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hc' : ∀ p q, e'.directionalDeriv p (e'.directionalDeriv q (⇑g)) (ψ x) - e'.directionalDeriv q (e'.directionalDeriv p (⇑g)) (ψ x) = e'.structureCoeff p q m (ψ x) :=
    fun p q => by
      rw [h.target_smoothOn.directionalDeriv_commutator hgs (h.mapsTo hx) p q]
      simp [hδ]
  have e1 : ∑ q, ∑ p, O x (EuclideanSpace.single j (1 : ℝ) : RealFourSpace) q *
      (O x (EuclideanSpace.single i (1 : ℝ) : RealFourSpace) p * e'.directionalDeriv p (e'.directionalDeriv q (⇑g)) (ψ x)) =
      ∑ p, ∑ q, O x (EuclideanSpace.single i (1 : ℝ) : RealFourSpace) p *
        O x (EuclideanSpace.single j (1 : ℝ) : RealFourSpace) q * e'.directionalDeriv p (e'.directionalDeriv q (⇑g)) (ψ x) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  have e2 : ∑ q, ∑ p, O x (EuclideanSpace.single i (1 : ℝ) : RealFourSpace) q *
      (O x (EuclideanSpace.single j (1 : ℝ) : RealFourSpace) p * e'.directionalDeriv p (e'.directionalDeriv q (⇑g)) (ψ x)) =
      ∑ p, ∑ q, O x (EuclideanSpace.single i (1 : ℝ) : RealFourSpace) p *
        O x (EuclideanSpace.single j (1 : ℝ) : RealFourSpace) q * e'.directionalDeriv q (e'.directionalDeriv p (⇑g)) (ψ x) :=
    Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  have e3 : ∑ p, ∑ q, O x (EuclideanSpace.single i (1 : ℝ) : RealFourSpace) p *
      O x (EuclideanSpace.single j (1 : ℝ) : RealFourSpace) q * e'.structureCoeff p q m (ψ x) =
      ∑ p, ∑ q, O x (EuclideanSpace.single i (1 : ℝ) : RealFourSpace) p *
        O x (EuclideanSpace.single j (1 : ℝ) : RealFourSpace) q * e'.directionalDeriv p (e'.directionalDeriv q (⇑g)) (ψ x) -
      ∑ p, ∑ q, O x (EuclideanSpace.single i (1 : ℝ) : RealFourSpace) p *
        O x (EuclideanSpace.single j (1 : ℝ) : RealFourSpace) q * e'.directionalDeriv q (e'.directionalDeriv p (⇑g)) (ψ x) := by
    simp only [← hc', mul_sub, Finset.sum_sub_distrib]
  rw [e1, e2, e3]
  ring

end LocalIsometryFrameChange
end MonopoleEquations
