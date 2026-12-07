import MonopoleEquations.APrioriEstimates.CutoffRightHandSideBounds
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
open UniformDerivativeBounds

theorem cutoffPerturbedSolutionBounds_of_closure_of_comp [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp] : CutoffPerturbedSolutionBounds := by
  intro δ₀ n hT K₀ d K
  obtain ⟨hF, hD⟩ := uniformContDiffBound_cutoffRhs n K₀ d K hT.contDiff
  choose CF hCF using fun a => exists_norm_iteratedFDeriv_le_of_uniformContDiffBound (hF a)
  obtain ⟨CD, hCD⟩ := exists_norm_iteratedFDeriv_le_of_uniformContDiffBound hD
  set K' := max (max K (2 * |K₀|)) (max (∑ a, |CF a|) |CD|) with hK'
  have h1 : K ≤ K' := le_max_of_le_left (le_max_left _ _)
  have h2 : 2 * |K₀| ≤ K' := le_max_of_le_left (le_max_right _ _)
  have h3 : ∀ a, CF a ≤ K' := fun a => (le_abs_self _).trans
    ((Finset.single_le_sum (f := fun a => |CF a|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)).trans
      (le_max_of_le_right (le_max_left _ _)))
  have h4 : CD ≤ K' := (le_abs_self _).trans (le_max_of_le_right (le_max_right _ _))
  refine ⟨K', h1, by linarith [le_abs_self K₀], fun K'' hK'' D f ρ lam hP hFr hf hρ hl hΦ => ?_⟩
  have hg : IsAdmissible n K₀ d K (D, f, ρ, lam) := ⟨hP, hFr, hf, hρ, hl, hΦ⟩
  let q : {p // IsAdmissible n K₀ d K p} := ⟨_, hg⟩
  have hsF := fun a => Filter.eventually_top.1 (contDiffOn_of_uniformContDiffBound (hF a)) q
  have hsD := Filter.eventually_top.1 (contDiffOn_of_uniformContDiffBound hD) q
  have hbF := fun a => Filter.eventually_top.1 (hCF a) q
  have hbD := Filter.eventually_top.1 hCD q
  have hc : ∀ (g : GaugeAmbientAlgebra 2 2) (a : ℍ) (w : RepresentationSpace), bifundamentalDoubletFirstRep.quaternionMul a (bifundamentalDoubletFirstRep.groupAction g w) = bifundamentalDoubletFirstRep.groupAction g (bifundamentalDoubletFirstRep.quaternionMul a w) :=
    fun g a w => (congrArg (fun L => L w) (QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary.groupAction_commute_quaternionMul g a)).symm
  refine
    { isSmooth := hP.isSmooth
      frameBoundedOn := fun x hx => ⟨(hFr x hx).1.trans (h1.trans hK''),
        fun j hj => ((hFr x hx).2 j (by omega)).trans (h1.trans hK'')⟩
      curvatureNonlinearity_bounded := fun a => ⟨hsF a, fun j hj x hx v _ =>
        (hbF a j hj (x, v) ⟨hx, mem_univ _⟩).trans ((h3 a).trans hK'')⟩
      spinorNonlinearity_bounded := ⟨hsD, fun j hj x hx v _ => (hbD j hj (x, v) ⟨hx, mem_univ _⟩).trans (h4.trans hK'')⟩
      curvatureNonlinearity_equivariant := fun a x _ g hg v => ?_
      spinorNonlinearity_equivariant := fun x _ g hg v => ?_
      norm_spinor_le := fun x hx => (hΦ x hx).trans (by linarith [le_abs_self K₀, abs_nonneg K₀])
      curvatureResidual_eq := fun a x hx => by
        simp only [normCutoff_eq_one_of_norm_le (hΦ x hx), one_smul]; exact hP.curvatureResidual_eq a x hx
      chiralOperator_eq := fun x hx => by
        simp only [normCutoff_eq_one_of_norm_le (hΦ x hx), one_smul]; exact hP.chiralOperator_eq x hx }
  · simp only [curvatureEquationRhs, normCutoff_groupAction hg, scaledMomentMap_act_eq_ad_of_mem_unitary hg, hT.apply_groupAction g hg v, map_add, map_smul]
  · simp only [chiralEquationRhs, normCutoff_groupAction hg, QuaternionicRepresentation.symbol, hc, map_add, map_smul, map_sum]

instance instFactCutoffPerturbedSolutionBounds [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp] : Fact CutoffPerturbedSolutionBounds := ⟨cutoffPerturbedSolutionBounds_of_closure_of_comp⟩

end MonopoleEquations
