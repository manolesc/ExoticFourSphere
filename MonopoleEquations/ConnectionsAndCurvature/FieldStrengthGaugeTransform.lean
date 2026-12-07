import MonopoleEquations.ConnectionsAndCurvature.TransitionSelfDualTensorNorms
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace TransitionFieldEquations
variable {r s : ℕ}

theorem curvature_conj_ring_identity {R : Type} [Ring R] (G Gs bi bj dbij dbji hi hj hsi hsj ddij ddji Sa Sh : R)
    (h1 : Gs * G = 1) (h2 : G * Gs = 1) (hi' : G * hsi = -(hi * Gs)) (hj' : G * hsj = -(hj * Gs))
    (hd : ddij - ddji = Sh) :
    ((hi * bj + G * dbij) * Gs + G * bj * hsi - (ddij * Gs + hj * hsi)) -
      ((hj * bi + G * dbji) * Gs + G * bi * hsj - (ddji * Gs + hi * hsj)) +
      ((G * bi * Gs - hi * Gs) * (G * bj * Gs - hj * Gs) - (G * bj * Gs - hj * Gs) * (G * bi * Gs - hi * Gs)) -
      (G * Sa * Gs - Sh * Gs) = G * (dbij - dbji + (bi * bj - bj * bi) - Sa) * Gs := by
  have e1 : ∀ X, Gs * (G * X) = X := fun X => by rw [← mul_assoc, h1, one_mul]
  have e2 : ∀ X, G * (Gs * X) = X := fun X => by rw [← mul_assoc, h2, one_mul]
  have ehi : hsi = -(Gs * hi * Gs) := by rw [← e1 hsi, hi']; noncomm_ring
  have ehj : hsj = -(Gs * hj * Gs) := by rw [← e1 hsj, hj']; noncomm_ring
  have ed : ddij = ddji + Sh := by rw [← hd]; abel
  subst ehi ehj ed
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_neg, neg_mul, mul_assoc, e1, e2, h1, h2, mul_one]
  noncomm_ring

theorem fieldStrength_gaugeTransform {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) {g : RealFourSpace → GaugeAmbientAlgebra r s}
    (hg : ContDiffOn ℝ ∞ g U) (hu : ∀ y ∈ U, g y ∈ unitary (GaugeAmbientAlgebra r s)) {B : GaugePotential r s}
    (hB : ContDiffOn ℝ ∞ B U) {x : RealFourSpace} (hx : x ∈ U) (i j : Fin 4) :
    fieldStrength e (gaugeTransform e g B) x i j = InfinitesimalGaugeAlgebra.adjointAction (g x) (fieldStrength e B x i j) := by
  have hUo : IsOpen U := he.isOpen
  have hux := hu x hx
  have hGs1 : star (g x) * g x = 1 := Unitary.star_mul_self_of_mem hux
  have hGs2 : g x * star (g x) = 1 := Unitary.mul_star_self_of_mem hux
  have dg : DifferentiableAt ℝ g x := he.differentiableAt hg hx
  have dsg : DifferentiableAt ℝ (fun y => star (g y)) x :=
    (QuaternionStarNorm.starContinuousLinearMap : GaugeAmbientAlgebra r s →L[ℝ] GaugeAmbientAlgebra r s).differentiableAt.comp x dg
  have dh : ∀ k, DifferentiableAt ℝ (e.directionalDeriv k g) x := fun k => he.differentiableAt (he.contDiffOn_directionalDeriv hg k) hx
  have dBk : ∀ k, DifferentiableAt ℝ (fun y => B y k) x := fun k =>
    (piLpProj (InfinitesimalGaugeAlgebra r s) k).differentiableAt.comp x (he.differentiableAt hB hx)
  have db : ∀ k, DifferentiableAt ℝ (fun y => InfinitesimalGaugeAlgebra.toGaugeAlgebra (B y k)) x := fun k =>
    (InfinitesimalGaugeAlgebra.toGaugeAlgebra : InfinitesimalGaugeAlgebra r s →L[ℝ] GaugeAmbientAlgebra r s).differentiableAt.comp x (dBk k)
  have dstar : ∀ k, e.directionalDeriv k (fun y => star (g y)) x = star (e.directionalDeriv k g x) := fun k =>
    Frame.directionalDeriv_continuousLinearMap (QuaternionStarNorm.starContinuousLinearMap : GaugeAmbientAlgebra r s →L[ℝ] GaugeAmbientAlgebra r s) dg k
  have skew : ∀ k, star (e.directionalDeriv k g x * star (g x)) = -(e.directionalDeriv k g x * star (g x)) := fun k =>
    (star_fderiv_mul_star_eq_neg_of_unitary dg.hasFDerivAt (Filter.eventually_of_mem (hUo.mem_nhds hx) hu) (e.basisVector k x)).1
  have hsk : ∀ k, g x * star (e.directionalDeriv k g x) = -(e.directionalDeriv k g x * star (g x)) := fun k => by
    have := skew k; rwa [star_mul, star_star] at this
  have d1 : ∀ k, DifferentiableAt ℝ (fun y => g y * InfinitesimalGaugeAlgebra.toGaugeAlgebra (B y k)) x := fun k => dg.mul (db k)
  have d2 : ∀ k, DifferentiableAt ℝ (fun y => g y * InfinitesimalGaugeAlgebra.toGaugeAlgebra (B y k) * star (g y)) x := fun k =>
    (d1 k).mul dsg
  have d3 : ∀ k, DifferentiableAt ℝ (fun y => e.directionalDeriv k g y * star (g y)) x := fun k => (dh k).mul dsg
  obtain ⟨F, hF⟩ : ∃ F : Fin 4 → RealFourSpace → GaugeAmbientAlgebra r s,
      F = fun k y => g y * InfinitesimalGaugeAlgebra.toGaugeAlgebra (B y k) * star (g y) - e.directionalDeriv k g y * star (g y) := ⟨_, rfl⟩
  have hCF : ∀ y ∈ U, ∀ k, gaugeTransform e g B y k = InfinitesimalGaugeAlgebra.ofGaugeAlgebra (F k y) := by
    intro y _ k
    rw [hF]
    show InfinitesimalGaugeAlgebra.adjointAction (g y) (B y k) - InfinitesimalGaugeAlgebra.ofGaugeAlgebra (e.directionalDeriv k g y * star (g y)) = _
    rw [GaugeAlgebraBracketFormulas.adjointAction_def, ← map_sub]
  have dF : ∀ k, DifferentiableAt ℝ (F k) x := fun k => by
    rw [hF]; exact (d2 k).sub (d3 k)
  have hdC : ∀ k l, e.directionalDeriv l (fun y => gaugeTransform e g B y k) x = InfinitesimalGaugeAlgebra.ofGaugeAlgebra (e.directionalDeriv l (F k) x) := by
    intro k l
    rw [Frame.directionalDeriv_congr (f := fun y => gaugeTransform e g B y k) (g := fun y => InfinitesimalGaugeAlgebra.ofGaugeAlgebra (F k y))
      (Filter.eventually_of_mem (hUo.mem_nhds hx) fun y hy => hCF y hy k) l]
    exact Frame.directionalDeriv_continuousLinearMap _ (dF k) l
  have hFx : ∀ k, F k x = g x * InfinitesimalGaugeAlgebra.toGaugeAlgebra (B x k) * star (g x) - e.directionalDeriv k g x * star (g x) := by
    intro k; rw [hF]
  have hFskew : ∀ k, star (F k x) = -(F k x) := by
    intro k; rw [hFx, star_sub, skew k]
    simp only [star_mul, star_star, InfinitesimalGaugeAlgebra.star_toGaugeAlgebra]; noncomm_ring
  have hdF : ∀ k l, e.directionalDeriv l (F k) x = (e.directionalDeriv l g x * InfinitesimalGaugeAlgebra.toGaugeAlgebra (B x k) +
      g x * InfinitesimalGaugeAlgebra.toGaugeAlgebra (e.directionalDeriv l (fun y => B y k) x)) * star (g x) +
      g x * InfinitesimalGaugeAlgebra.toGaugeAlgebra (B x k) * star (e.directionalDeriv l g x) -
      (e.directionalDeriv l (e.directionalDeriv k g) x * star (g x) + e.directionalDeriv k g x * star (e.directionalDeriv l g x)) := by
    intro k l
    have e1 := Frame.directionalDeriv_sub (e := e) (i := l) (d2 k) (d3 k)
    rw [show F k = fun y => g y * InfinitesimalGaugeAlgebra.toGaugeAlgebra (B y k) * star (g y) - e.directionalDeriv k g y * star (g y) by rw [hF], e1,
      Frame.directionalDeriv_mul (d1 k) dsg, Frame.directionalDeriv_mul dg (db k), Frame.directionalDeriv_mul (dh k) dsg, dstar,
      Frame.directionalDeriv_continuousLinearMap InfinitesimalGaugeAlgebra.toGaugeAlgebra (dBk k)]
  have hCx : ∀ k, gaugeTransform e g B x k = InfinitesimalGaugeAlgebra.ofGaugeAlgebra (F k x) := fun k => hCF x hx k
  have lhs : fieldStrength e (gaugeTransform e g B) x i j = InfinitesimalGaugeAlgebra.ofGaugeAlgebra (e.directionalDeriv i (F j) x - e.directionalDeriv j (F i) x +
      (F i x * F j x - F j x * F i x) - ∑ k, e.structureCoeff i j k x • F k x) := by
    show e.directionalDeriv i (fun y => gaugeTransform e g B y j) x - e.directionalDeriv j (fun y => gaugeTransform e g B y i) x +
      InfinitesimalGaugeAlgebra.bracket (gaugeTransform e g B x i) (gaugeTransform e g B x j) - ∑ k, e.structureCoeff i j k x • gaugeTransform e g B x k = _
    rw [hdC, hdC]
    simp only [hCx]
    rw [GaugeAlgebraBracketFormulas.bracket_def, InfinitesimalGaugeAlgebra.toGaugeAlgebra_ofGaugeAlgebra_of_star_eq_neg (hFskew i), InfinitesimalGaugeAlgebra.toGaugeAlgebra_ofGaugeAlgebra_of_star_eq_neg (hFskew j)]
    simp only [map_sub, map_add, map_sum, map_smul]
  have rhs : InfinitesimalGaugeAlgebra.toGaugeAlgebra (fieldStrength e B x i j) = InfinitesimalGaugeAlgebra.toGaugeAlgebra (e.directionalDeriv i (fun y => B y j) x) -
      InfinitesimalGaugeAlgebra.toGaugeAlgebra (e.directionalDeriv j (fun y => B y i) x) + (InfinitesimalGaugeAlgebra.toGaugeAlgebra (B x i) * InfinitesimalGaugeAlgebra.toGaugeAlgebra (B x j) -
      InfinitesimalGaugeAlgebra.toGaugeAlgebra (B x j) * InfinitesimalGaugeAlgebra.toGaugeAlgebra (B x i)) - ∑ k, e.structureCoeff i j k x • InfinitesimalGaugeAlgebra.toGaugeAlgebra (B x k) := by
    show InfinitesimalGaugeAlgebra.toGaugeAlgebra (e.directionalDeriv i (fun y => B y j) x - e.directionalDeriv j (fun y => B y i) x +
      InfinitesimalGaugeAlgebra.bracket (B x i) (B x j) - ∑ k, e.structureCoeff i j k x • B x k) = _
    simp only [map_sub, map_add, map_sum, map_smul, InfinitesimalGaugeAlgebra.toGaugeAlgebra_bracket]
  have hsum : ∑ k, e.structureCoeff i j k x • F k x = g x * (∑ k, e.structureCoeff i j k x • InfinitesimalGaugeAlgebra.toGaugeAlgebra (B x k)) * star (g x) -
      (∑ k, e.structureCoeff i j k x • e.directionalDeriv k g x) * star (g x) := by
    simp only [hFx, smul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
      smul_mul_assoc]
  rw [lhs, GaugeAlgebraBracketFormulas.adjointAction_def, rhs, hdF, hdF, hsum, hFx i, hFx j]
  congr 1
  exact curvature_conj_ring_identity _ _ _ _ _ _ _ _ _ _ _ _ _ _ hGs1 hGs2 (hsk i) (hsk j) (he.directionalDeriv_commutator hg hx i j)

end TransitionFieldEquations
end MonopoleEquations
