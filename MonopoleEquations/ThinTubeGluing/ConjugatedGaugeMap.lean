import MonopoleEquations.ThinTubeGluing.LiftAtPreimageExistence
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Filter Set Metric
noncomputable section
namespace MonopoleEquations.CoveringPushforward
open MonopoleEquations PlanarFieldEquations DeckPeriodicTubeSolutions QuasiChartPullback

theorem star_mul_conj_mul_eq_of_central {R : Type*} [Ring R] [StarRing R] (z b c u : R) (hz : ∀ v, z * v = v * z)
    (hzz : star z * z = 1) (hb : star b * b = 1) :
    star (z * (b * c)) * (b * u * star b) * (z * (b * c)) = star c * u * c := by
  have e2 : star z * (b * u * star b) * z = b * u * star b := by
    rw [mul_assoc, ← hz, ← mul_assoc, hzz, one_mul]
  have e3 : star b * (b * u * star b) * b = u := by
    rw [← mul_assoc, ← mul_assoc, hb, one_mul, mul_assoc, hb, mul_one]
  calc star (z * (b * c)) * (b * u * star b) * (z * (b * c))
      = star c * (star b * (star z * (b * u * star b) * z) * b) * c := by
        simp only [star_mul, mul_assoc]
    _ = star c * u * c := by rw [e2, e3]

theorem gauge_diagonalGaugeElement_mul_comm (ε : ℝ) (u : GaugeAmbientAlgebra 2 2) :
    (diagonalGaugeElement (ε : ℍ) (ε : ℍ)).2.2 * u = u * (diagonalGaugeElement (ε : ℍ) (ε : ℍ)).2.2 := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · fin_cases i <;> simp [diagonalGaugeElement, Quaternion.coe_mul_eq_smul, Quaternion.mul_coe_eq_smul]
  · simp [diagonalGaugeElement]

theorem star_gauge_diagonalGaugeElement_mul_self {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    star (diagonalGaugeElement (ε : ℍ) (ε : ℍ)).2.2 * (diagonalGaugeElement (ε : ℍ) (ε : ℍ)).2.2 = 1 := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · fin_cases i <;> rcases hε with rfl | rfl <;> simp [diagonalGaugeElement]
  · simp [diagonalGaugeElement]

theorem star_gauge_mul_self_and_mul_star_of_mem_unitary {k : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) :
    star k.2.2 * k.2.2 = 1 ∧ k.2.2 * star k.2.2 = 1 := by
  obtain ⟨h1, h2⟩ := Unitary.mem_iff.1 hk
  exact ⟨by simpa using congrArg (fun z : SpinGaugeMonoid 2 2 => z.2.2) h1, by simpa using congrArg (fun z : SpinGaugeMonoid 2 2 => z.2.2) h2⟩

theorem gauge_screwMotionDiagonalLift_add (m m' : ℤ) : (screwMotionDiagonalLift (m + m')).2.2 = (screwMotionDiagonalLift m).2.2 * (screwMotionDiagonalLift m').2.2 := by
  rw [← screwMotionDiagonalLift_mul]; rfl

theorem gauge_screwMotionDiagonalLift_one : (screwMotionDiagonalLift 1).2.2 = screwMotionLift := by rw [← rotationLift_screwMotionLift]; rfl

theorem contDiff_star_gaugeAmbientAlgebra : ContDiff ℝ ∞ (star : GaugeAmbientAlgebra 2 2 → GaugeAmbientAlgebra 2 2) := by
  have e : (star : GaugeAmbientAlgebra 2 2 → GaugeAmbientAlgebra 2 2) = fun g => ((fun i => star (g.1 i)), fun j => Complex.conjCLE (g.2 j)) := by
    funext g; rfl
  rw [e]
  exact ContDiff.prodMk (contDiff_pi.2 fun i => contDiff_star_quaternion.comp ((contDiff_apply ℝ ℍ i).comp contDiff_fst))
    (contDiff_pi.2 fun j => Complex.conjCLE.contDiff.comp ((contDiff_apply ℝ ℂ j).comp contDiff_snd))

def conjugatedGaugeMap (g' : RealFourSpace → GaugeAmbientAlgebra 2 2) (k : SpinGaugeMonoid 2 2) (x : RealFourSpace) : GaugeAmbientAlgebra 2 2 := star k.2.2 * g' x * k.2.2

theorem isDeckInvariant_conjugatedGaugeMap [Fact CoverCoordinateDeckProperties] {L : DeckLattice} {ρ ρ' : ℝ} {g' : RealFourSpace → GaugeAmbientAlgebra 2 2} (hu : screwMotionLift ∈ unitary (GaugeAmbientAlgebra 2 2))
    (hg : IsEquivariantGaugeTrivialFar L ρ screwMotionLift ρ' g') : IsDeckInvariant (L := L) (ρ := ρ) (conjugatedGaugeMap g') := by
  have hh := Unitary.mem_iff.1 hu
  have ind := eq_apply_deckTransform_of_equivariant (L := L) (ρ := ρ) g' (fun m u => (screwMotionDiagonalLift m).2.2 * u * star (screwMotionDiagonalLift m).2.2)
    (fun u => by simp [screwMotionDiagonalLift_zero])
    (fun m u => by simp only [gauge_screwMotionDiagonalLift_add, star_mul, mul_assoc])
    (fun m u => by rw [sub_eq_add_neg, gauge_screwMotionDiagonalLift_add]; simp only [star_mul, mul_assoc])
    (fun u => by
      have e : (screwMotionDiagonalLift (-1)).2.2 * (screwMotionDiagonalLift 1).2.2 = 1 := by rw [← gauge_screwMotionDiagonalLift_add]; simp [screwMotionDiagonalLift_zero]
      calc (screwMotionDiagonalLift (-1)).2.2 * ((screwMotionDiagonalLift 1).2.2 * u * star (screwMotionDiagonalLift 1).2.2) * star (screwMotionDiagonalLift (-1)).2.2
          = ((screwMotionDiagonalLift (-1)).2.2 * (screwMotionDiagonalLift 1).2.2) * u * star ((screwMotionDiagonalLift (-1)).2.2 * (screwMotionDiagonalLift 1).2.2) := by
            simp only [star_mul, mul_assoc]
        _ = u := by rw [e]; simp)
    (fun x hx => by
      rw [gauge_screwMotionDiagonalLift_one, ← (hg.equivariant x hx).1, mul_assoc, hh.2, mul_one])
    (fun x hx => (hg.equivariant x hx).2)
  intro m n ε hε x hx k hk
  simp only [conjugatedGaugeMap, Prod.snd_mul]
  rw [ind m n x hx]
  exact star_mul_conj_mul_eq_of_central _ _ _ _ (gauge_diagonalGaugeElement_mul_comm ε) (star_gauge_diagonalGaugeElement_mul_self hε) (star_gauge_mul_self_and_mul_star_of_mem_unitary (screwMotionDiagonalLift_mem_unitary m)).1

end MonopoleEquations.CoveringPushforward
