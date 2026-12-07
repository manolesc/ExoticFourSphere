import MonopoleEquations.ConnectionsAndCurvature.ConformalRescaleFrameCoefficients
import MonopoleEquations.ConnectionsAndCurvature.ConformalCurvatureIdentity
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace ConformalCurvature

variable {e : Frame} {U : Set RealFourSpace} {φ : RealFourSpace → ℝ}

theorem directionalDeriv_ite_zero (e : Frame) (P : Prop) [Decidable P] (g : RealFourSpace → ℝ) (x : RealFourSpace) (i : Fin 4) :
    e.directionalDeriv i (fun y => if P then g y else 0) x = if P then e.directionalDeriv i g x else 0 := by
  split_ifs <;> simp

theorem differentiableAt_ite_zero (P : Prop) [Decidable P] {g : RealFourSpace → ℝ} {x : RealFourSpace} (hg : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fun y => if P then g y else 0) x := by
  split_ifs
  · exact hg
  · exact differentiableAt_const _

theorem directionalDeriv_connectionCoeff_conformalRescale (h : e.IsSmoothOn U) (hφ : ContDiffOn ℝ ∞ φ U) (hpos : ∀ x ∈ U, 0 < φ x)
    {x : RealFourSpace} (hx : x ∈ U) (i j k l : Fin 4) :
    (e.conformalRescale φ).directionalDeriv i ((e.conformalRescale φ).connectionCoeff j k l) x = φ x * (e.directionalDeriv i φ x * e.connectionCoeff j k l x +
      φ x * e.directionalDeriv i (e.connectionCoeff j k l) x + (if j = k then e.directionalDeriv i (e.directionalDeriv l φ) x else 0) -
      (if j = l then e.directionalDeriv i (e.directionalDeriv k φ) x else 0)) := by
  rw [directionalDeriv_conformalRescale, smul_eq_mul]
  congr 1
  have hEq : Set.EqOn ((e.conformalRescale φ).connectionCoeff j k l) (fun y => φ y * e.connectionCoeff j k l y +
      (if j = k then e.directionalDeriv l φ y else 0) - (if j = l then e.directionalDeriv k φ y else 0)) U :=
    fun y hy => connectionCoeff_conformalRescale h hφ hpos hy j k l
  have hφd : DifferentiableAt ℝ φ x := h.differentiableAt hφ hx
  have hLd : DifferentiableAt ℝ (e.connectionCoeff j k l) x := h.differentiableAt (h.contDiffOn_connectionCoeff j k l) hx
  have hd1 : DifferentiableAt ℝ (e.directionalDeriv l φ) x := h.differentiableAt (h.contDiffOn_directionalDeriv hφ l) hx
  have hd2 : DifferentiableAt ℝ (e.directionalDeriv k φ) x := h.differentiableAt (h.contDiffOn_directionalDeriv hφ k) hx
  have hm : DifferentiableAt ℝ (fun y => φ y * e.connectionCoeff j k l y) x := hφd.mul hLd
  have ha : DifferentiableAt ℝ (fun y => φ y * e.connectionCoeff j k l y + (if j = k then e.directionalDeriv l φ y else 0)) x :=
    hm.add (differentiableAt_ite_zero _ hd1)
  rw [Frame.eqOn_directionalDeriv h.isOpen hEq i hx, Frame.directionalDeriv_sub ha (differentiableAt_ite_zero _ hd2), Frame.directionalDeriv_add hm (differentiableAt_ite_zero _ hd1),
    Frame.directionalDeriv_mul hφd hLd, directionalDeriv_ite_zero, directionalDeriv_ite_zero]

theorem covariantDerivAlong_zero (e : Frame) (φ : RealFourSpace → ℝ) (b : Fin 4) : covariantDerivAlong e (0 : Connection ℝ) b φ = e.directionalDeriv b φ :=
  funext fun y => by simp [covariantDerivAlong]

theorem secondCovariantDeriv_zero (h : e.IsSmoothOn U) (hφ : ContDiffOn ℝ ∞ φ U) {x : RealFourSpace} (hx : x ∈ U)
    (a b : Fin 4) : iteratedCovariantDerivTwo e (0 : Connection ℝ) φ x a b =
      e.directionalDeriv a (e.directionalDeriv b φ) x - ∑ m, e.connectionCoeff a b m x * e.directionalDeriv m φ x := by
  have hc : DifferentiableAt ℝ (covariantDeriv e (0 : Connection ℝ) φ) x :=
    h.differentiableAt (contDiffOn_covariantDeriv h contDiffOn_const hφ) hx
  rw [secondCovariantDeriv_apply hc, covariantDerivAlong_zero, covariantDerivAlong_zero]
  simp [covariantDerivAlong_zero, smul_eq_mul]

theorem sq_norm_covariantDeriv_zero (e : Frame) (φ : RealFourSpace → ℝ) (x : RealFourSpace) :
    ‖covariantDeriv e (0 : Connection ℝ) φ x‖ ^ 2 = ∑ m, e.directionalDeriv m φ x ^ 2 := by
  rw [sq_norm_covariantDeriv_eq_sum]
  simp [covariantDerivAlong_zero]

theorem skewLastPair_half_connectionCoeff (e : Frame) (x : RealFourSpace) : skewLastPair (fun a b m => e.connectionCoeff a b m x / 2) = fun a b m => e.connectionCoeff a b m x := by
  funext a b m
  simp only [skewLastPair]
  rw [Frame.connectionCoeff_swap_right e a b m x]
  ring

theorem structureCoeff_connectionCoeff (e : Frame) (x : RealFourSpace) : structureCoeff (fun a b m => e.connectionCoeff a b m x) = fun a b m => e.structureCoeff a b m x := by
  funext a b m
  simp only [structureCoeff]
  exact Frame.connectionCoeff_sub_swap e a b m x

theorem curvatureTensor_conformalRescale [Fact CurvatureOfInducedConnections] (h : e.IsSmoothOn U) (hφ : ContDiffOn ℝ ∞ φ U)
    (hpos : ∀ x ∈ U, 0 < φ x) (x : RealFourSpace) (hx : x ∈ U) (i j k l : Fin 4) :
    (e.conformalRescale φ).curvatureTensor x i j k l = φ x ^ 2 * e.curvatureTensor x i j k l +
      φ x * ((if j = k then iteratedCovariantDerivTwo e (0 : Connection ℝ) φ x i l else 0) +
        (if i = l then iteratedCovariantDerivTwo e (0 : Connection ℝ) φ x j k else 0) -
        (if i = k then iteratedCovariantDerivTwo e (0 : Connection ℝ) φ x j l else 0) -
        (if j = l then iteratedCovariantDerivTwo e (0 : Connection ℝ) φ x i k else 0)) -
      ‖covariantDeriv e (0 : Connection ℝ) φ x‖ ^ 2 *
        ((if j = k ∧ i = l then 1 else 0) - if i = k ∧ j = l then 1 else 0) := by
  have h' := isSmoothOn_conformalRescale h hφ hpos
  have key := conformalCurvatureIdentityAt i (φ x) (fun a => e.directionalDeriv a φ x) (fun a b => e.directionalDeriv a (e.directionalDeriv b φ) x)
    (fun a b m => e.connectionCoeff a b m x / 2) (e.directionalDeriv i (e.connectionCoeff j k l) x) (e.directionalDeriv j (e.connectionCoeff i k l) x) j k l
  rw [skewLastPair_half_connectionCoeff] at key
  have hL : (e.conformalRescale φ).curvatureTensor x i j k l = conformalCurvatureExpansion (φ x) (fun a => e.directionalDeriv a φ x) (fun a b => e.directionalDeriv a (e.directionalDeriv b φ) x)
      (fun a b m => e.connectionCoeff a b m x) (e.directionalDeriv i (e.connectionCoeff j k l) x) (e.directionalDeriv j (e.connectionCoeff i k l) x) i j k l := by
    rw [(Fact.out : CurvatureOfInducedConnections).curvatureTensor_eq_connectionCoeff h' x hx, directionalDeriv_connectionCoeff_conformalRescale h hφ hpos hx, directionalDeriv_connectionCoeff_conformalRescale h hφ hpos hx]
    simp only [conformalCurvatureExpansion, conformalConnectionCoeff, conformalStructureCoeff, structureCoeff_connectionCoeff, connectionCoeff_conformalRescale h hφ hpos hx, structureCoeff_conformalRescale h hφ hpos hx]
  have hR : conformalCurvatureFormula (φ x) (fun a => e.directionalDeriv a φ x) (fun a b => e.directionalDeriv a (e.directionalDeriv b φ) x)
      (fun a b m => e.connectionCoeff a b m x) (e.directionalDeriv i (e.connectionCoeff j k l) x) (e.directionalDeriv j (e.connectionCoeff i k l) x) i j k l =
      φ x ^ 2 * e.curvatureTensor x i j k l +
      φ x * ((if j = k then iteratedCovariantDerivTwo e (0 : Connection ℝ) φ x i l else 0) +
        (if i = l then iteratedCovariantDerivTwo e (0 : Connection ℝ) φ x j k else 0) -
        (if i = k then iteratedCovariantDerivTwo e (0 : Connection ℝ) φ x j l else 0) -
        (if j = l then iteratedCovariantDerivTwo e (0 : Connection ℝ) φ x i k else 0)) -
      ‖covariantDeriv e (0 : Connection ℝ) φ x‖ ^ 2 *
        ((if j = k ∧ i = l then 1 else 0) - if i = k ∧ j = l then 1 else 0) := by
    rw [(Fact.out : CurvatureOfInducedConnections).curvatureTensor_eq_connectionCoeff h x hx, sq_norm_covariantDeriv_zero]
    simp only [conformalCurvatureFormula, covariantSecondDerivCoord, structureCoeff_connectionCoeff, secondCovariantDeriv_zero h hφ hx]
  rw [hL, key, hR]

end ConformalCurvature
end MonopoleEquations
