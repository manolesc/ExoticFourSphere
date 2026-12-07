import MonopoleEquations.PhaseTransitionEnergy.UniformGeometryBounds
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace SecondRepresentationComparison

def couplingPath (T s : ℝ) : GaugeFactor 2 2 → ℝ :=
  Sum.elim ![1 + (T - 1) * (1 - s) ^ 2, 1 / 2] ![1 + (T - 1) * (1 - s) ^ 2, 3 + T * (1 - s) ^ 2]

theorem contDiff_couplingPath (T : ℝ) : ContDiff ℝ ∞ (couplingPath T) := by
  refine contDiff_pi.2 fun f => ?_
  rcases f with i | b
  · fin_cases i
    · show ContDiff ℝ ∞ fun s : ℝ => 1 + (T - 1) * (1 - s) ^ 2
      fun_prop
    · exact contDiff_const
  · fin_cases b
    · show ContDiff ℝ ∞ fun s : ℝ => 1 + (T - 1) * (1 - s) ^ 2
      fun_prop
    · show ContDiff ℝ ∞ fun s : ℝ => 3 + T * (1 - s) ^ 2
      fun_prop

theorem couplingPath_inl_zero (T s : ℝ) : couplingPath T s (.inl 0) = 1 + (T - 1) * (1 - s) ^ 2 := rfl
theorem couplingPath_inl_one (T s : ℝ) : couplingPath T s (.inl 1) = 1 / 2 := rfl
theorem couplingPath_inr_zero (T s : ℝ) : couplingPath T s (.inr 0) = 1 + (T - 1) * (1 - s) ^ 2 := rfl
theorem couplingPath_inr_one (T s : ℝ) : couplingPath T s (.inr 1) = 3 + T * (1 - s) ^ 2 := rfl

theorem couplingPath_lower_bounds {T : ℝ} (hT : 1 ≤ T) (s : ℝ) : 1 ≤ couplingPath T s (.inl 0) ∧ couplingPath T s (.inl 1) = 1 / 2 ∧
    1 ≤ couplingPath T s (.inr 0) ∧ 3 ≤ couplingPath T s (.inr 1) := by
  rw [couplingPath_inl_zero, couplingPath_inl_one, couplingPath_inr_zero, couplingPath_inr_one]
  have h1 : 0 ≤ (T - 1) * (1 - s) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have h2 : 0 ≤ T * (1 - s) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  refine ⟨by linarith, rfl, by linarith, by linarith⟩

theorem couplingPath_pos {T : ℝ} (hT : 1 ≤ T) (s : ℝ) (f : GaugeFactor 2 2) : 0 < couplingPath T s f := by
  obtain ⟨h0, h1, h2, h3⟩ := couplingPath_lower_bounds hT s
  rcases f with i | b
  · fin_cases i
    · exact lt_of_lt_of_le one_pos h0
    · show 0 < couplingPath T s (.inl 1); rw [h1]; norm_num
  · fin_cases b
    · exact lt_of_lt_of_le one_pos h2
    · show 0 < couplingPath T s (.inr 1); linarith

theorem couplingPath_one (T : ℝ) : couplingPath T 1 = firstRepCouplings := by
  funext f
  rcases f with i | b
  · fin_cases i <;> simp [couplingPath, firstRepCouplings, doubletCouplings]
  · fin_cases b <;> simp [couplingPath, firstRepCouplings, doubletCouplings]

theorem couplingPath_zero (T : ℝ) : couplingPath T 0 (.inl 0) = T ∧ couplingPath T 0 (.inr 0) = T ∧ couplingPath T 0 (.inr 1) = 3 + T := by
  rw [couplingPath_inl_zero, couplingPath_inr_zero, couplingPath_inr_one]; refine ⟨by ring, by ring, by ring⟩

theorem projInr_apply_inr (v : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)) (b : Fin 2) : QuaternionInnerProductSpace.projInr v (.inr b) = v (.inr b) := by
  fin_cases b <;> simp [QuaternionInnerProductSpace.projInr, QuaternionInnerProductSpace.rightMatrixAction, blockDiagonal, Fintype.sum_sum_type]

theorem inr_eq_zero_of_projInr_eq_zero {v : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)} (h : QuaternionInnerProductSpace.projInr v = 0) (b : Fin 2) : v (.inr b) = 0 := by
  have := congrArg (fun w : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2) => w (.inr b)) h
  simpa [projInr_apply_inr] using this

theorem isIneffectiveCentral_secondRep_of_firstRep (z : SpinGaugeMonoid 2 2) (hz : bifundamentalDoubletFirstRep.IsIneffectiveCentral z) (h : z.2.2.1 0 = z.2.2.1 1) : bifundamentalDoubletSecondRep.IsIneffectiveCentral z := by
  obtain ⟨hu, hc, hT, hP, hM⟩ := hz
  have hact : bifundamentalDoubletSecondRep.groupAction z.2.2 = bifundamentalDoubletFirstRep.groupAction z.2.2 := by
    show QuaternionInnerProductSpace.rightMatrixAction (blockDiagonal (bifundamentalMatrix (z.2.2.1 0) (z.2.2.1 1) (z.2.2.2 0)) (doubletMatrix (z.2.2.1 1) (z.2.2.2 1))) =
      QuaternionInnerProductSpace.rightMatrixAction (blockDiagonal (bifundamentalMatrix (z.2.2.1 0) (z.2.2.1 1) (z.2.2.2 0)) (doubletMatrix (z.2.2.1 0) (z.2.2.2 1)))
    rw [h]
  refine ⟨hu, hc, hT, ?_, ?_⟩
  · show bifundamentalDoubletSecondRep.quaternionMul z.1 * bifundamentalDoubletSecondRep.groupAction z.2.2 = 1
    rw [hact]; exact hP
  · show bifundamentalDoubletSecondRep.quaternionMul z.2.1 * bifundamentalDoubletSecondRep.groupAction z.2.2 = 1
    rw [hact]; exact hM

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}

def toSecondRepBundle (B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜) (hT : B.HasCocycleDefectIn {1, diagonalGaugeElement (-1) (-1)}) : LiftedPrincipalBundle bifundamentalDoubletSecondRep 𝒜 where
  liftedTransition := B.liftedTransition
  contDiffOn_liftedTransition := B.contDiffOn_liftedTransition
  liftedTransition_mem_unitary := B.liftedTransition_mem_unitary
  exists_isIneffectiveCentral_mul_eq a b c x hx := by
    obtain ⟨z, hz, hev⟩ := B.exists_isIneffectiveCentral_mul_eq a b c x hx
    obtain ⟨z', hz', heq⟩ := hT a b c x hx
    have hx' : B.liftedTransition a b x * B.liftedTransition b c (𝒜.transition a b x) = z * B.liftedTransition a c x := hev.self_of_nhds
    have hzz : z = z' := by
      have hu := B.liftedTransition_mem_unitary a c x hx.2
      have h2 := congrArg (· * star (B.liftedTransition a c x)) (hx'.symm.trans heq)
      simpa [mul_assoc, Unitary.mul_star_self_of_mem hu] using h2
    subst hzz
    refine ⟨z, isIneffectiveCentral_secondRep_of_firstRep z hz ?_, hev⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz'
    rcases hz' with h | h
    · subst h; rfl
    · subst h; rfl

def toSecondRepMetric {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜} (hT : B.HasCocycleDefectIn {1, diagonalGaugeElement (-1) (-1)}) (M : CompatibleMetric B) : CompatibleMetric (toSecondRepBundle B hT) where
  frame := M.frame
  frame_isSmoothOn := M.frame_isSmoothOn
  isTransition := M.isTransition

theorem toSecondRepMetric_isConnection {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜} (hT : B.HasCocycleDefectIn {1, diagonalGaugeElement (-1) (-1)}) (M : CompatibleMetric B)
    {A : Fin 𝒜.numCharts → GaugePotential 2 2} (h : M.IsConnection A) : (toSecondRepMetric hT M).IsConnection A := ⟨h.1, h.2⟩

theorem toSecondRepMetric_topologicalCharge [MeasurableSpace X] {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜} (hT : B.HasCocycleDefectIn {1, diagonalGaugeElement (-1) (-1)}) (M : CompatibleMetric B)
    (f : GaugeFactor 2 2) (A : Fin 𝒜.numCharts → GaugePotential 2 2) : (toSecondRepMetric hT M).topologicalCharge f A = M.topologicalCharge f A := rfl

theorem isSmoothFamily_const {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜} (M : CompatibleMetric B) : CompatibleMetric.IsSmoothFamily (fun _ : ℝ => M) := by
  intro a
  exact (M.frame_isSmoothOn a).contDiffOn.comp contDiff_snd.contDiffOn (fun z hz => hz.2)
end

end SecondRepresentationComparison
end MonopoleEquations
