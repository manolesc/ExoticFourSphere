import MonopoleEquations.SectionSpacesAndFibreAlgebras.OrientedExtensionRealization
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentation
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace ExtendedConfigurationCorrespondence

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
  [InnerProductSpace ℝ W']

theorem smoothSections_ext {κ : TransitionCocycle 𝒜 W} {u v : κ.smoothSections} (h : ∀ a, ∀ x ∈ 𝒜.chartTarget a, u.1 a x = v.1 a x) : u = v := by
  apply Subtype.ext
  funext a x
  by_cases hx : x ∈ 𝒜.chartTarget a
  · exact h a x hx
  · rw [u.2.2 a x hx, v.2.2 a x hx]

theorem isOpen_chartTarget (a : Fin 𝒜.numCharts) : IsOpen (𝒜.chartTarget a) := (𝒜.chart a).open_target

theorem orthogonalSum_ext {u v : OrthogonalSum W W'} (h1 : u.fst = v.fst) (h2 : u.snd = v.snd) : u = v :=
  congrArg (WithLp.toLp 2) (Prod.ext h1 h2 : u.ofLp = v.ofLp)
@[simp] theorem fst_toLp (p : W) (q : W') : (WithLp.toLp 2 (p, q) : OrthogonalSum W W').fst = p := rfl
@[simp] theorem snd_toLp (p : W) (q : W') : (WithLp.toLp 2 (p, q) : OrthogonalSum W W').snd = q := rfl
end

section
variable {S S' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']

theorem hasDerivAt_smul_bilinear_of_hasDerivAt (σ : InnerProductScale S') (Q : S →ₗ[ℝ] S →ₗ[ℝ] S') {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivAt f f' 0)
    (x0 x1 y0 y1 : S) :
    HasDerivAt (fun s : ℝ => σ.toCompletedLevel 0 (f s • Q (x0 + s • x1) (y0 + s • y1)))
      (σ.toCompletedLevel 0 (f' • Q x0 y0 + f 0 • (Q x0 y1 + Q x1 y0))) 0 := by
  have e : (fun s : ℝ => σ.toCompletedLevel 0 (f s • Q (x0 + s • x1) (y0 + s • y1))) = fun s =>
      f s • (σ.toCompletedLevel 0 (Q x0 y0) + s • σ.toCompletedLevel 0 (Q x0 y1 + Q x1 y0) + (s * s) • σ.toCompletedLevel 0 (Q x1 y1)) := by
    funext s
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_add, mul_smul]
    abel
  rw [e]
  have h1 := (hasDerivAt_id (0 : ℝ)).smul_const (σ.toCompletedLevel 0 (Q x0 y1 + Q x1 y0))
  have h2 := ((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))).smul_const (σ.toCompletedLevel 0 (Q x1 y1))
  have hg := ((hasDerivAt_const (0 : ℝ) (σ.toCompletedLevel 0 (Q x0 y0))).add h1).add h2
  have := hf.smul hg
  refine this.congr_deriv ?_
  simp only [Pi.add_apply, Pi.mul_apply, id_eq, map_add, map_smul, mul_zero, zero_smul, smul_zero, add_zero,
    zero_add, one_smul, mul_one, zero_mul]
  module
end

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (P : QuaternionicRepresentation r s V)
  (c : GaugeFactor r s → ℝ)

theorem scaledMomentMap_add_left (v v' w : V) : P.scaledMomentMap c (v + v') w = P.scaledMomentMap c v w + P.scaledMomentMap c v' w := by
  ext a : 1; simp [QuaternionicRepresentation.scaledMomentMap]
theorem scaledMomentMap_smul_left (k : ℝ) (v w : V) : P.scaledMomentMap c (k • v) w = k • P.scaledMomentMap c v w := by
  ext a : 1; simp [QuaternionicRepresentation.scaledMomentMap]
theorem scaledMomentMap_sum_left {ι : Type} (S : Finset ι) (g : ι → V) (w : V) :
    P.scaledMomentMap c (∑ i ∈ S, g i) w = ∑ i ∈ S, P.scaledMomentMap c (g i) w :=
  map_sum (AddMonoidHom.mk' (fun v => P.scaledMomentMap c v w) fun v v' => scaledMomentMap_add_left P c v v' w) g S
theorem scaledMomentMap_comm (hP : P.IsQuaternionicUnitary) (v w : V) : P.scaledMomentMap c v w = P.scaledMomentMap c w v := by
  ext a : 1; simp only [QuaternionicRepresentation.scaledMomentMap, PiLp.toLp_apply, hP.polarizedMomentMap_comm]

theorem equationQuadraticPart_toLp_zero (p q : V) : P.equationQuadraticPart c (WithLp.toLp 2 (0, p)) (WithLp.toLp 2 (0, q)) =
    WithLp.toLp 2 (-P.scaledMomentMap c p q, 0) := by
  have h0 : (WithLp.toLp 2 fun _ : Fin 4 => WithLp.toLp 2 fun _ : Fin 4 => (0 : InfinitesimalGaugeAlgebra r s) :
      CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra r s))) = 0 := by ext i j; simp
  simp [QuaternionicRepresentation.equationQuadraticPart, h0]
end

end ExtendedConfigurationCorrespondence
end MonopoleEquations
