import MonopoleEquations.BubbleTreeModels.LinearDistBoundLocality
open scoped ContDiff Topology RealInnerProductSpace NNReal Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.WeightDistControl

def starCLM : ℍ →L[ℝ] ℍ := LinearMap.toContinuousLinearMap
  { toFun := star, map_add' := star_add, map_smul' := fun c p => by ext <;> simp }
def quaternionCoordCLM (m : Fin 4) : ℍ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  { toFun := fun p => quaternionCoords p m
    map_add' := fun p q => by fin_cases m <;> simp [quaternionCoords]
    map_smul' := fun c p => by fin_cases m <;> simp [quaternionCoords] }
theorem contDiff_leftRightMulCLM : ContDiff ℝ ∞ (fun pq : ℍ × ℍ => leftRightMulCLM pq.1 pq.2) := by
  refine contDiff_clm_apply_iff.2 fun v => ?_
  refine (contDiff_piLp 2).2 fun m => ?_
  have e : (fun pq : ℍ × ℍ => leftRightMulCLM pq.1 pq.2 v m) = fun pq => ∑ n, quaternionCoordCLM m (pq.1 * quaternionBasis n * star pq.2) * v n := by
    funext pq; simp [leftRightMulCLM, leftRightMulMatrix, quaternionCoordCLM, piLpCLM]
  rw [e]
  refine ContDiff.sum fun n _ => ContDiff.mul ?_ contDiff_const
  exact (quaternionCoordCLM m).contDiff.comp ((contDiff_fst.mul contDiff_const).mul (starCLM.contDiff.comp contDiff_snd))

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜} {𝒟 : DeformationPath B} {p : ThickeningChoice 𝒜 r s V} {ε₀ : ℝ} {k d n : ℕ} {D : Set (StandardInnerSpace d)} {B₀ : B.EquivalentOffFinite}
  {par : Fin n → Option (Fin n)} {ch : Fin n → Fin 𝒜.numCharts} {z : StandardInnerSpace d → StabilizedConfiguration 𝒜 r s V p.numWords}
  {g : Fin n → RealFourSpace → GaugeAmbientAlgebra r s} {pt : StandardInnerSpace d → Fin n → X} {att : StandardInnerSpace d → Fin n → RealFourSpace} {vx : StandardInnerSpace d → Fin n → TwoChartConnection r s}
  {χ0 : StandardInnerSpace d → Fin k → ThickenedTargetSpace 𝒜 V p.numWords} {χv : StandardInnerSpace d → Fin k → Fin n → RealFourSpace → V} {x₀ : StandardInnerSpace d}

theorem exists_root_vertex_point_eq (hadm : ∀ x ∈ D, (MomentDistControlledDependence.treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).IsAdmissible 𝒟 ε₀)
    (hx₀ : x₀ ∈ D) (v : Fin n) :
    ∃ w, par w = none ∧ ch w = ch v ∧ ∀ x ∈ D, pt x v = pt x w := by
  induction v using WellFoundedLT.induction with
  | ind v ih =>
  cases hp : par v with
  | none => exact ⟨v, hp, rfl, fun _ _ => rfl⟩
  | some u =>
    have h0 := (hadm x₀ hx₀).parent_lt_and_basePoint_eq v u hp
    obtain ⟨w, hw, hcw, hpw⟩ := ih u h0.1
    refine ⟨w, hw, hcw.trans h0.2.2.1.symm, fun x hx => ?_⟩
    rw [← hpw x hx]
    exact ((hadm x hx).parent_lt_and_basePoint_eq v u hp).2.1

theorem exists_chart_point_eq_attachment (hadm : ∀ x ∈ D, (MomentDistControlledDependence.treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).IsAdmissible 𝒟 ε₀)
    (hx₀ : x₀ ∈ D) (v : Fin n) :
    ∃ w, ∀ x ∈ D, pt x v ∈ (𝒜.chart (ch v)).source ∧ 𝒜.chart (ch v) (pt x v) = att x w := by
  obtain ⟨w, hw, hcw, hpw⟩ := exists_root_vertex_point_eq hadm hx₀ v
  refine ⟨w, fun x hx => ⟨((hadm x hx).basePoint_mem_chart_source v).1, ?_⟩⟩
  rw [hpw x hx, ← hcw]
  exact (((hadm x hx).basePoint_mem_chart_source w).2 hw).symm

theorem exists_linearDistBoundOn_time_attachment_energy (hF : DistControlledTreeFamily (N := p.numWords) (k := k) D B₀ n par ch g z pt att vx χ0 χv) : ∃ K : ℝ≥0,
    LipschitzOnWith K (fun x => (z x).time) D ∧ (∀ w, LipschitzOnWith K (fun x => att x w) D) ∧
    ∀ v, LipschitzOnWith K (fun x => (vx x v).energy) D := by
  obtain ⟨K, hK⟩ := hF.exists_dist_le_mul_dist_finiteData
  refine ⟨K, ?_, fun w => ?_, fun v => ?_⟩
  · simpa [Function.comp_def] using (LipschitzWith.prod_fst).comp_lipschitzOnWith hK
  · have := ((LipschitzWith.eval w).comp (LipschitzWith.prod_fst.comp (LipschitzWith.prod_snd.comp
      (LipschitzWith.prod_snd.comp (LipschitzWith.prod_snd.comp LipschitzWith.prod_snd))))).comp_lipschitzOnWith hK
    simpa [Function.comp_def] using this
  · have := ((LipschitzWith.eval v).comp (LipschitzWith.prod_snd.comp (LipschitzWith.prod_snd.comp
      (LipschitzWith.prod_snd.comp (LipschitzWith.prod_snd.comp LipschitzWith.prod_snd))))).comp_lipschitzOnWith hK
    simpa [Function.comp_def] using this

end MonopoleEquations.WeightDistControl
