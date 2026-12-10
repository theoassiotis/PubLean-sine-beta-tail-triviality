module

public import SineBetaDLR.CircularRotation
public import SineBetaDLR.Intensity
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.Data.Int.Interval

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal BigOperators Topology

namespace SineBetaDLR
noncomputable section

private theorem lattice_preimage_finite (p : ℝ) (hp : 0 < p) (x : ℝ)
    {s : Set ℝ} (hb : Bornology.IsBounded s) :
    ((fun k : ℤ => x + (k : ℝ) * p) ⁻¹' s).Finite := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hb
  obtain ⟨M, hM⟩ := exists_nat_gt ((R + |x|) / p)
  apply (Set.finite_Icc (-(M : ℤ)) (M : ℤ)).subset
  intro k hk
  have hkp : |(k : ℝ) * p| ≤ R + |x| := by
    calc
      |(k : ℝ) * p| = |(x + (k : ℝ) * p) - x| := by congr 1; ring
      _ ≤ |x + (k : ℝ) * p| + |x| := abs_sub _ _
      _ ≤ R + |x| := add_le_add (by simpa only [Real.norm_eq_abs] using hR _ hk) le_rfl
  rw [abs_mul, abs_of_pos hp] at hkp
  have hkabs : |(k : ℝ)| ≤ (M : ℝ) :=
    ((le_div_iff₀ hp).mpr hkp).trans hM.le
  have hkbound := abs_le.mp hkabs
  exact_mod_cast hkbound

/-- A particle and all of its translates by integral multiples of `p`. -/
def latticeConfiguration (p : ℝ) (hp : 0 < p) (x : ℝ) : Configuration where
  measure := (Measure.count : Measure ℤ).map (fun k : ℤ => x + (k : ℝ) * p)
  naturalMass s hs hb := by
    rw [Measure.map_apply (measurable_of_countable _) hs]
    exact ⟨_, Measure.count_apply_finite _ (lattice_preimage_finite p hp x hb)⟩

theorem measurable_latticeConfiguration (p : ℝ) (hp : 0 < p) :
    Measurable (latticeConfiguration p hp) := by
  apply Configuration.measurable_of_measure
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp only [latticeConfiguration, Measure.map_apply (measurable_of_countable _) hs]
  have hf : Measurable (fun z : ℝ × ℤ => z.1 + (z.2 : ℝ) * p) := by fun_prop
  exact measurable_measure_prodMk_left (ν := (Measure.count : Measure ℤ)) (hf hs)

theorem latticeConfiguration_add_period (p : ℝ) (hp : 0 < p) (x : ℝ) (m : ℤ) :
    latticeConfiguration p hp (x + (m : ℝ) * p) = latticeConfiguration p hp x := by
  apply Configuration.ext_measure
  have heq := congrArg (fun μ : Measure ℤ => μ.map (fun k : ℤ => x + (k : ℝ) * p))
    (map_add_left_eq_self (Measure.count : Measure ℤ) m)
  rw [Measure.map_map (f := fun k : ℤ => m + k) (g := fun k : ℤ => x + (k : ℝ) * p)
    (measurable_of_countable _) (measurable_const.add measurable_id)] at heq
  change (Measure.count : Measure ℤ).map (fun k : ℤ => (x + (m : ℝ) * p) + (k : ℝ) * p) = _
  calc
    _ = (Measure.count : Measure ℤ).map
        ((fun k : ℤ => x + (k : ℝ) * p) ∘ (fun k : ℤ => m + k)) := by
      congr 1
      funext k
      simp only [Function.comp_apply, Int.cast_add]
      ring
    _ = _ := heq

theorem latticeConfiguration_eq_of_quotient_eq (p : ℝ) (hp : 0 < p) {x y : ℝ}
    (hxy : (x : AddCircle p) = (y : AddCircle p)) :
    latticeConfiguration p hp x = latticeConfiguration p hp y := by
  have hzero : ((x - y : ℝ) : AddCircle p) = 0 := by
    rw [AddCircle.coe_sub, hxy, sub_self]
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff p).mp hzero
  rw [zsmul_eq_mul] at hm
  have hx : x = y + (m : ℝ) * p := by linarith
  rw [hx]
  exact latticeConfiguration_add_period p hp y m

theorem latticeConfiguration_translate (p : ℝ) (hp : 0 < p) (x t : ℝ) :
    (latticeConfiguration p hp x).translate t = latticeConfiguration p hp (x - t) := by
  apply Configuration.ext_measure
  change ((Measure.count : Measure ℤ).map _).map (fun y : ℝ => y - t) = _
  rw [Measure.map_map (g := fun y : ℝ => y - t)
    (measurable_id.sub_const t) (measurable_of_countable _)]
  congr 1
  funext k
  dsimp
  ring

                                                                             
                                                                
def periodicOfTuple {N : ℕ} (p : ℝ) (hp : 0 < p) (x : Fin N → ℝ) : Configuration where
  measure := ∑ i, (latticeConfiguration p hp (x i)).measure
  naturalMass s hs hb := by
    classical
    choose m hm using (fun i => (latticeConfiguration p hp (x i)).naturalMass s hs hb)
    refine ⟨∑ i, m i, ?_⟩
    rw [Measure.finsetSum_apply]
    simp only [hm, Nat.cast_sum]

theorem measurable_periodicOfTuple (N : ℕ) (p : ℝ) (hp : 0 < p) :
    Measurable (@periodicOfTuple N p hp) := by
  apply Configuration.measurable_of_measure
  change Measurable (fun x : Fin N → ℝ => ∑ i, (latticeConfiguration p hp (x i)).measure)
  exact Finset.measurable_fun_sum _ (fun i _ => Configuration.measurable_measure.comp
    ((measurable_latticeConfiguration p hp).comp (measurable_pi_apply i)))

theorem periodicOfTuple_translate {N : ℕ} (p : ℝ) (hp : 0 < p) (x : Fin N → ℝ) (t : ℝ) :
    (periodicOfTuple p hp x).translate t = periodicOfTuple p hp (fun i => x i - t) := by
  apply Configuration.ext_measure
  change (∑ i, (latticeConfiguration p hp (x i)).measure).map (fun y : ℝ => y - t) = _
  rw [Measure.map_finset_sum (f := fun y : ℝ => y - t) (measurable_id.sub_const t).aemeasurable]
  change (∑ i, ((latticeConfiguration p hp (x i)).translate t).measure) =
    ∑ i, (latticeConfiguration p hp (x i - t)).measure
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg Configuration.measure (latticeConfiguration_translate p hp (x i) t)

def centeredCircleRepresentative (p : ℝ) (hp : 0 < p) (θ : AddCircle p) : ℝ :=
  letI : Fact (0 < p) := ⟨hp⟩
  (AddCircle.equivIco p (-p / 2) θ : ℝ)

theorem measurable_centeredCircleRepresentative (p : ℝ) (hp : 0 < p) :
    Measurable (centeredCircleRepresentative p hp) := by
  have : Fact (0 < p) := ⟨hp⟩
  exact measurable_subtype_coe.comp (AddCircle.measurableEquivIco p (-p / 2)).measurable

@[simp] theorem coe_centeredCircleRepresentative (p : ℝ) (hp : 0 < p) (θ : AddCircle p) :
    (centeredCircleRepresentative p hp θ : AddCircle p) = θ := by
  have : Fact (0 < p) := ⟨hp⟩
  exact AddCircle.coe_equivIco

/-- The periodic counting configuration associated to labelled points modulo
`p`, using centered half-open representatives. -/
def periodicTorusLift (N : ℕ) (p : ℝ) (hp : 0 < p) (θ : Fin N → AddCircle p) : Configuration :=
  periodicOfTuple p hp (fun i => centeredCircleRepresentative p hp (θ i))

theorem measurable_periodicTorusLift (N : ℕ) (p : ℝ) (hp : 0 < p) :
    Measurable (periodicTorusLift N p hp) :=
  (measurable_periodicOfTuple N p hp).comp
    (measurable_pi_iff.mpr (fun i => (measurable_centeredCircleRepresentative p hp).comp
      (measurable_pi_apply i)))

theorem periodicTorusLift_translate (N : ℕ) (p : ℝ) (hp : 0 < p)
    (θ : Fin N → AddCircle p) (t : ℝ) :
    (periodicTorusLift N p hp θ).translate t =
      periodicTorusLift N p hp (fun i => θ i - (t : AddCircle p)) := by
  rw [periodicTorusLift, periodicOfTuple_translate]
  apply Configuration.ext_measure
  change (∑ i : Fin N, (latticeConfiguration p hp _).measure) =
    ∑ i : Fin N, (latticeConfiguration p hp _).measure
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg Configuration.measure
  apply latticeConfiguration_eq_of_quotient_eq
  simp only [AddCircle.coe_sub, coe_centeredCircleRepresentative]

/-- Rescaling from the radian circle of circumference `2π` to circumference
`N`, preserving the exact unfolding factor `N/(2π)`. -/
def rescaleCircularAngle (N : ℕ) (hN : 0 < N) : CircularAngle ≃+ AddCircle (N : ℝ) :=
  AddCircle.equivAddCircle (2 * Real.pi) (N : ℝ) Real.two_pi_pos.ne'
    (Nat.cast_pos.mpr hN).ne'

theorem measurable_rescaleCircularAngle (N : ℕ) (hN : 0 < N) :
    Measurable (rescaleCircularAngle N hN) :=
  (AddCircle.continuous_equivAddCircle _ _ _ _).measurable

def periodicCircularLift (N : ℕ) (hN : 0 < N) (θ : Fin N → CircularAngle) : Configuration :=
  periodicTorusLift N (N : ℝ) (Nat.cast_pos.mpr hN) (fun i => rescaleCircularAngle N hN (θ i))

theorem measurable_periodicCircularLift (N : ℕ) (hN : 0 < N) :
    Measurable (periodicCircularLift N hN) :=
  (measurable_periodicTorusLift N (N : ℝ) (Nat.cast_pos.mpr hN)).comp
    (measurable_pi_iff.mpr (fun i => (measurable_rescaleCircularAngle N hN).comp
      (measurable_pi_apply i)))

def periodicCircularLaw (β : ℝ) (N : ℕ) (hN : 0 < N) : Measure Configuration :=
  (circularAngleLaw β N).map (periodicCircularLift N hN)

theorem periodicCircularLaw_probability {β : ℝ} (hβ : 0 < β) (N : ℕ) (hN : 0 < N) :
    IsProbabilityMeasure (periodicCircularLaw β N hN) := by
  have := circularAngleLaw_probability hβ N
  unfold periodicCircularLaw
  infer_instance

theorem periodicCircularLift_translate (N : ℕ) (hN : 0 < N)
    (θ : Fin N → CircularAngle) (t : ℝ) :
    (periodicCircularLift N hN θ).translate t =
      periodicCircularLift N hN (rotateCircularAngles
        ((rescaleCircularAngle N hN).symm (-(t : AddCircle (N : ℝ)))) θ) := by
  rw [periodicCircularLift, periodicTorusLift_translate]
  congr 1
  funext i
  simp only [rotateCircularAngles, map_add, AddEquiv.apply_symm_apply, sub_eq_add_neg, add_comm]

theorem periodicCircularLaw_translate (β : ℝ) (N : ℕ) (hN : 0 < N) (t : ℝ) :
    (periodicCircularLaw β N hN).map (Configuration.translate t) = periodicCircularLaw β N hN := by
  rw [periodicCircularLaw, Measure.map_map (Configuration.measurable_translate t)
    (measurable_periodicCircularLift N hN)]
  have heq : Configuration.translate t ∘ periodicCircularLift N hN =
      periodicCircularLift N hN ∘ rotateCircularAngles
        ((rescaleCircularAngle N hN).symm (-(t : AddCircle (N : ℝ)))) := by
    funext θ
    exact periodicCircularLift_translate N hN θ t
  rw [heq, ← Measure.map_map (measurable_periodicCircularLift N hN)
    (measurePreserving_rotateCircularAngles N _).measurable,
    circularAngleLaw_rotation_invariant]

def periodicCircularProcess (β : ℝ) (hβ : 0 < β) (N : ℕ) (hN : 0 < N) : PointProcess :=
  ⟨periodicCircularLaw β N hN, periodicCircularLaw_probability hβ N hN⟩

theorem periodicCircularProcess_stationary (β : ℝ) (hβ : 0 < β) (N : ℕ) (hN : 0 < N) :
    IsStationary (periodicCircularProcess β hβ N hN) :=
  periodicCircularLaw_translate β N hN

def periodicCell (p : ℝ) : Set ℝ := Ico (-p / 2) (p / 2)

theorem centeredCircleRepresentative_mem (p : ℝ) (hp : 0 < p) (θ : AddCircle p) :
    centeredCircleRepresentative p hp θ ∈ periodicCell p := by
  have : Fact (0 < p) := ⟨hp⟩
  have h := (AddCircle.equivIco p (-p / 2) θ).property
  change (AddCircle.equivIco p (-p / 2) θ : ℝ) ∈ Ico (-p / 2) (p / 2)
  simpa only [show -p / 2 + p = p / 2 by ring] using h

theorem centeredCircleRepresentative_coe (p : ℝ) (hp : 0 < p) {x : ℝ}
    (hx : x ∈ periodicCell p) : centeredCircleRepresentative p hp (x : AddCircle p) = x := by
  have : Fact (0 < p) := ⟨hp⟩
  have hx' : x ∈ Ico (-p / 2) (-p / 2 + p) := by
    rw [show -p / 2 + p = p / 2 by ring]
    exact hx
  change (AddCircle.equivIco p (-p / 2) (x : AddCircle p) : ℝ) = x
  rw [AddCircle.equivIco_coe_eq hx']

private theorem lattice_mem_periodicCell_iff (p : ℝ) (hp : 0 < p) {x : ℝ}
    (hx : x ∈ periodicCell p) (k : ℤ) :
    x + (k : ℝ) * p ∈ periodicCell p ↔ k = 0 := by
  constructor
  · intro hy
    have hkp : -p < (k : ℝ) * p ∧ (k : ℝ) * p < p := by
      constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
    have hlo : (-1 : ℝ) < (k : ℝ) :=
      (mul_lt_mul_iff_left₀ hp).mp (by linarith [hkp.1])
    have hhi : (k : ℝ) < 1 :=
      (mul_lt_mul_iff_left₀ hp).mp (by simpa using hkp.2)
    have hint : (-1 : ℤ) < k ∧ k < 1 := by exact_mod_cast (And.intro hlo hhi)
    omega
  · rintro rfl
    simpa using hx

theorem latticeConfiguration_restrict_cell (p : ℝ) (hp : 0 < p) {x : ℝ}
    (hx : x ∈ periodicCell p) :
    (latticeConfiguration p hp x).measure.restrict (periodicCell p) = Measure.dirac x := by
  ext s hs
  rw [Measure.restrict_apply hs]
  change (Measure.count : Measure ℤ).map (fun k : ℤ => x + (k : ℝ) * p) (s ∩ periodicCell p) = _
  have hcell : MeasurableSet (periodicCell p) := measurableSet_Ico
  rw [Measure.map_apply (measurable_of_countable _) (hs.inter hcell)]
  by_cases hxs : x ∈ s
  · have hpre : (fun k : ℤ => x + (k : ℝ) * p) ⁻¹' (s ∩ periodicCell p) = {0} := by
      ext k
      simp only [mem_preimage, mem_inter_iff, lattice_mem_periodicCell_iff p hp hx,
        mem_singleton_iff]
      constructor
      · exact And.right
      · rintro rfl
        simpa using hxs
    rw [hpre]
    simp [hxs]
  · have hpre : (fun k : ℤ => x + (k : ℝ) * p) ⁻¹' (s ∩ periodicCell p) = ∅ := by
      ext k
      simp only [mem_preimage, mem_inter_iff, lattice_mem_periodicCell_iff p hp hx,
        mem_empty_iff_false, iff_false, not_and]
      intro hk hk0
      subst k
      exact hxs (by simpa using hk)
    rw [hpre]
    simp [hxs]

theorem periodicOfTuple_restrict_cell {N : ℕ} (p : ℝ) (hp : 0 < p) (x : Fin N → ℝ)
    (hx : ∀ i, x i ∈ periodicCell p) :
    (periodicOfTuple p hp x).restrict (periodicCell p) measurableSet_Ico = Configuration.ofTuple x := by
  apply Configuration.ext_measure
  ext s hs
  change (∑ i, (latticeConfiguration p hp (x i)).measure).restrict (periodicCell p) s =
    (∑ i, Measure.dirac (x i)) s
  rw [Measure.restrict_apply hs, Measure.finsetSum_apply, Measure.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Measure.restrict_apply hs, latticeConfiguration_restrict_cell p hp (hx i)]

theorem periodicTorusLift_cell_mass (N : ℕ) (p : ℝ) (hp : 0 < p) (θ : Fin N → AddCircle p) :
    (periodicTorusLift N p hp θ).measure (periodicCell p) = N := by
  have heq := periodicOfTuple_restrict_cell p hp
    (fun i => centeredCircleRepresentative p hp (θ i))
    (fun i => centeredCircleRepresentative_mem p hp (θ i))
  have hm := congrArg (fun γ : Configuration => γ.measure (periodicCell p)) heq
  change (periodicTorusLift N p hp θ).measure.restrict (periodicCell p) (periodicCell p) = _ at hm
  rw [Measure.restrict_apply_self] at hm
  rw [hm]
  exact (ofTuple_mem_fibre _ (fun i => centeredCircleRepresentative_mem p hp (θ i))).2

theorem periodicCircularLift_cell_mass (N : ℕ) (hN : 0 < N) (θ : Fin N → CircularAngle) :
    (periodicCircularLift N hN θ).measure (circularCell N) = N :=
  periodicTorusLift_cell_mass N (N : ℝ) (Nat.cast_pos.mpr hN) _

theorem periodicCircularLift_quotient (N : ℕ) (hN : 0 < N) (θ : Fin N → ℝ)
    (hθ : ∀ i, θ i ∈ Ico (-Real.pi) Real.pi) :
    periodicCircularLift N hN (circularQuotientTuple N θ) =
      periodicOfTuple (N : ℝ) (Nat.cast_pos.mpr hN)
        (fun i => (N : ℝ) / (2 * Real.pi) * θ i) := by
  unfold periodicCircularLift periodicTorusLift
  congr 1
  funext i
  have heq : rescaleCircularAngle N hN (circularQuotientTuple N θ i) =
      (((N : ℝ) / (2 * Real.pi) * θ i : ℝ) : AddCircle (N : ℝ)) := by
    change (AddCircle.equivAddCircle _ _ _ _ (θ i : CircularAngle)) = _
    rw [AddCircle.equivAddCircle_apply_mk]
    congr 1
    ring
  change centeredCircleRepresentative (N : ℝ) (Nat.cast_pos.mpr hN)
    (rescaleCircularAngle N hN (circularQuotientTuple N θ i)) = _
  rw [heq]
  exact centeredCircleRepresentative_coe _ _ (circular_scaled_tuple_mem_cell θ hθ i)

                                                                          
                                                           
theorem periodicCircularLaw_eq_labelled_map (β : ℝ) (N : ℕ) (hN : 0 < N) :
    periodicCircularLaw β N hN = (labelledCircularLaw β N).map (fun θ =>
      periodicOfTuple (N : ℝ) (Nat.cast_pos.mpr hN)
        (fun i => (N : ℝ) / (2 * Real.pi) * θ i)) := by
  rw [periodicCircularLaw, circularAngleLaw,
    Measure.map_map (measurable_periodicCircularLift N hN) (measurable_circularQuotientTuple N)]
  exact Measure.map_congr ((ae_labelledCircularLaw_mem β N).mono
    (fun θ hθ => periodicCircularLift_quotient N hN θ hθ))

                                                                          
                                     
theorem periodicCircularLaw_restrict_cell (β : ℝ) (N : ℕ) (hN : 0 < N) :
    (periodicCircularLaw β N hN).map
      (fun γ => γ.restrict (circularCell N) measurableSet_Ico) = circularConfigurationLaw β N := by
  have hf : Measurable (fun θ : Fin N → ℝ => periodicOfTuple (N : ℝ) (Nat.cast_pos.mpr hN)
      (fun i => (N : ℝ) / (2 * Real.pi) * θ i)) :=
    (measurable_periodicOfTuple N (N : ℝ) (Nat.cast_pos.mpr hN)).comp
      (measurable_pi_iff.mpr (fun i =>
        (measurable_pi_apply i : Measurable (fun θ : Fin N → ℝ => θ i)).const_mul _))
  rw [periodicCircularLaw_eq_labelled_map,
    Measure.map_map (f := fun θ : Fin N → ℝ => periodicOfTuple (N : ℝ) (Nat.cast_pos.mpr hN)
      (fun i => (N : ℝ) / (2 * Real.pi) * θ i))
      (Configuration.measurable_restrict (s := circularCell N) measurableSet_Ico) hf,
    circularConfigurationLaw]
  apply Measure.map_congr
  filter_upwards [ae_labelledCircularLaw_mem β N] with θ hθ
  exact periodicOfTuple_restrict_cell _ _ _ (circular_scaled_tuple_mem_cell θ hθ)

theorem periodicTorusLift_uniform_bound (N : ℕ) (p : ℝ) (hp : 0 < p)
    {s : Set ℝ} (hs : MeasurableSet s) (hb : Bornology.IsBounded s) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ θ : Fin N → AddCircle p,
      (periodicTorusLift N p hp θ).measure s ≤ C := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hb
  obtain ⟨M, hM⟩ := exists_nat_gt ((R + p / 2) / p)
  let J : Set ℤ := Icc (-(M : ℤ)) (M : ℤ)
  have hJ : (Measure.count : Measure ℤ) J < ⊤ :=
    Measure.count_apply_lt_top.mpr (Set.finite_Icc _ _)
  refine ⟨(N : ℝ≥0∞) * (Measure.count : Measure ℤ) J, by finiteness, ?_⟩
  intro θ
  change (∑ i, (latticeConfiguration p hp (centeredCircleRepresentative p hp (θ i))).measure) s ≤ _
  rw [Measure.finsetSum_apply]
  calc
    _ ≤ ∑ _i : Fin N, (Measure.count : Measure ℤ) J := by
      apply Finset.sum_le_sum
      intro i _
      rw [latticeConfiguration, Measure.map_apply (measurable_of_countable _) hs]
      apply measure_mono
      intro k hk
      let x := centeredCircleRepresentative p hp (θ i)
      have hx := centeredCircleRepresentative_mem p hp (θ i)
      have hxabs : |x| ≤ p / 2 := abs_le.mpr ⟨by dsimp [x]; linarith [hx.1], hx.2.le⟩
      have hkp : |(k : ℝ) * p| ≤ R + p / 2 := by
        calc
          |(k : ℝ) * p| = |(x + (k : ℝ) * p) - x| := by congr 1; ring
          _ ≤ |x + (k : ℝ) * p| + |x| := abs_sub _ _
          _ ≤ R + p / 2 := add_le_add (by simpa only [Real.norm_eq_abs] using hR _ hk) hxabs
      rw [abs_mul, abs_of_pos hp] at hkp
      have hkabs : |(k : ℝ)| ≤ (M : ℝ) := ((le_div_iff₀ hp).mpr hkp).trans hM.le
      exact_mod_cast abs_le.mp hkabs
    _ = _ := by simp [nsmul_eq_mul]

theorem periodicCircularProcess_intensity_finiteOnCompacts (β : ℝ) (hβ : 0 < β)
    (N : ℕ) (hN : 0 < N) :
    IsFiniteMeasureOnCompacts (intensityMeasure (periodicCircularProcess β hβ N hN)) := by
  constructor
  intro K hK
  obtain ⟨C, hC, hbound⟩ := periodicTorusLift_uniform_bound N (N : ℝ) (Nat.cast_pos.mpr hN)
    hK.measurableSet hK.isBounded
  have hbound' : ∀ θ : Fin N → CircularAngle, (periodicCircularLift N hN θ).measure K ≤ C :=
    fun θ => hbound (fun i => rescaleCircularAngle N hN (θ i))
  have := circularAngleLaw_probability hβ N
  have hlin : (∫⁻ θ, (periodicCircularLift N hN θ).measure K ∂circularAngleLaw β N) ≤ C := by
    calc
      _ ≤ ∫⁻ _θ : Fin N → CircularAngle, C ∂circularAngleLaw β N := lintegral_mono hbound'
      _ = C := by simp
  rw [intensityMeasure_apply _ hK.measurableSet]
  change (∫⁻ γ, γ.measure K ∂(circularAngleLaw β N).map (periodicCircularLift N hN)) < ⊤
  rw [lintegral_map (Configuration.measurable_apply hK.measurableSet)
    (measurable_periodicCircularLift N hN)]
  exact hlin.trans_lt hC

theorem periodicCircularProcess_intensity_cell (β : ℝ) (hβ : 0 < β)
    (N : ℕ) (hN : 0 < N) :
    intensityMeasure (periodicCircularProcess β hβ N hN) (circularCell N) = N := by
  rw [intensityMeasure_apply _ (show MeasurableSet (circularCell N) from measurableSet_Ico)]
  change (∫⁻ γ, γ.measure (circularCell N)
    ∂(circularAngleLaw β N).map (periodicCircularLift N hN)) = _
  rw [lintegral_map (Configuration.measurable_apply
    (show MeasurableSet (circularCell N) from measurableSet_Ico))
      (measurable_periodicCircularLift N hN)]
  simp only [periodicCircularLift_cell_mass]
  have := circularAngleLaw_probability hβ N
  simp

theorem periodicCircularProcess_intensity_eq_volume (β : ℝ) (hβ : 0 < β)
    (N : ℕ) (hN : 0 < N) :
    intensityMeasure (periodicCircularProcess β hβ N hN) = (volume : Measure ℝ) := by
  have := periodicCircularProcess_intensity_finiteOnCompacts β hβ N hN
  have := intensityMeasure_isAddLeftInvariant (periodicCircularProcess_stationary β hβ N hN)
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0,
      intensityMeasure (periodicCircularProcess β hβ N hN) = c • (volume : Measure ℝ) :=
    ⟨_, Measure.isAddLeftInvariant_eq_smul _ volume⟩
  have hcell := periodicCircularProcess_intensity_cell β hβ N hN
  have hvol : volume (circularCell N) = (N : ℝ≥0∞) := by
    rw [circularCell, Real.volume_Ico,
      show (N : ℝ) / 2 - (-(N : ℝ) / 2) = N by ring, ENNReal.ofReal_natCast]
  rw [hc, Measure.smul_apply, hvol] at hcell
  have hreal := congrArg ENNReal.toReal hcell
  simp only [ENNReal.smul_def, ENNReal.toReal_natCast] at hreal
  have hc1 : (c : ℝ) = 1 := mul_right_cancel₀ (Nat.cast_pos.mpr hN).ne' (by simpa using hreal)
  have hc1' : c = 1 := NNReal.coe_injective hc1
  simpa only [hc1', one_smul] using hc

/-- The stationary periodic extension has one expected particle per unit length. -/
theorem periodicCircularProcess_unitIntensity (β : ℝ) (hβ : 0 < β)
    (N : ℕ) (hN : 0 < N) : UnitIntensity (periodicCircularProcess β hβ N hN) := by
  intro B hB _hb
  rw [← intensityMeasure_apply _ hB, periodicCircularProcess_intensity_eq_volume β hβ N hN]

theorem periodicTorusLift_restrict_cell (N : ℕ) (p : ℝ) (hp : 0 < p)
    (θ : Fin N → AddCircle p) :
    (periodicTorusLift N p hp θ).restrict (periodicCell p) measurableSet_Ico =
      Configuration.ofTuple (fun i => centeredCircleRepresentative p hp (θ i)) :=
  periodicOfTuple_restrict_cell p hp _ (fun i => centeredCircleRepresentative_mem p hp (θ i))

theorem periodicTorusLift_simple_of_injective (N : ℕ) (p : ℝ) (hp : 0 < p)
    (θ : Fin N → AddCircle p) (hθ : Function.Injective θ) :
    (periodicTorusLift N p hp θ).Simple := by
  intro x
  have hinj : Function.Injective (fun i => centeredCircleRepresentative p hp (θ i - (x : AddCircle p))) := by
    intro i j hij
    apply hθ
    have h := congrArg (fun y : ℝ => (y : AddCircle p) + (x : AddCircle p)) hij
    simpa only [coe_centeredCircleRepresentative, sub_add_cancel] using h
  have hsimp := ofTuple_simple_of_injective _ hinj
  rw [← periodicTorusLift_restrict_cell,
    ← periodicTorusLift_translate N p hp θ x] at hsimp
  have h := hsimp 0
  change ((periodicTorusLift N p hp θ).measure.map (fun y : ℝ => y - x)).restrict
    (periodicCell p) {0} ≤ 1 at h
  have h0 : (0 : ℝ) ∈ periodicCell p := by constructor <;> linarith
  rw [Measure.restrict_apply (measurableSet_singleton 0), singleton_inter_of_mem h0,
    Measure.map_apply (f := fun y : ℝ => y - x) (measurable_id.sub_const x)
      (measurableSet_singleton 0)] at h
  have hpre : (fun y : ℝ => y - x) ⁻¹' {0} = {x} := by
    ext y
    simp only [mem_preimage, mem_singleton_iff, sub_eq_zero]
  rwa [hpre] at h

theorem ae_periodicCircularLaw_simple (β : ℝ) (N : ℕ) (hN : 0 < N) :
    ∀ᵐ γ ∂periodicCircularLaw β N hN, γ.Simple := by
  rw [periodicCircularLaw, circularAngleLaw,
    Measure.map_map (measurable_periodicCircularLift N hN) (measurable_circularQuotientTuple N)]
  apply (ae_map_iff ((measurable_periodicCircularLift N hN).comp
    (measurable_circularQuotientTuple N)).aemeasurable Configuration.measurableSet_simple).mpr
  filter_upwards [ae_labelledCircularLaw_mem β N, ae_labelledCircularLaw_injective β N] with θ hmem hinj
  apply periodicTorusLift_simple_of_injective
  intro i j hij
  apply hinj
  have hq := (rescaleCircularAngle N hN).injective hij
  have hi : θ i ∈ Ico (-Real.pi) (-Real.pi + 2 * Real.pi) := by
    rw [show -Real.pi + 2 * Real.pi = Real.pi by ring]
    exact hmem i
  have hj : θ j ∈ Ico (-Real.pi) (-Real.pi + 2 * Real.pi) := by
    rw [show -Real.pi + 2 * Real.pi = Real.pi by ring]
    exact hmem j
  exact (AddCircle.coe_eq_coe_iff_of_mem_Ico hi hj).mp hq

theorem periodicCircularProcess_ae_simple (β : ℝ) (hβ : 0 < β) (N : ℕ) (hN : 0 < N) :
    ∀ᵐ γ ∂(periodicCircularProcess β hβ N hN : Measure Configuration), γ.Simple :=
  ae_periodicCircularLaw_simple β N hN

theorem periodicCircularProcess_ae_no_fixed_atom (β : ℝ) (hβ : 0 < β)
    (N : ℕ) (hN : 0 < N) (x : ℝ) :
    ∀ᵐ γ ∂(periodicCircularProcess β hβ N hN : Measure Configuration), γ.measure {x} = 0 := by
  apply (lintegral_eq_zero_iff (Configuration.measurable_apply (measurableSet_singleton x))).mp
  rw [← intensityMeasure_apply _ (measurableSet_singleton x),
    periodicCircularProcess_intensity_eq_volume β hβ N hN, measure_singleton]

/-- All seams of the centered periodic cells are almost surely unoccupied. -/
theorem periodicCircularProcess_ae_no_seams (β : ℝ) (hβ : 0 < β)
    (N : ℕ) (hN : 0 < N) :
    ∀ᵐ γ ∂(periodicCircularProcess β hβ N hN : Measure Configuration),
      ∀ k : ℤ, γ.measure {(N : ℝ) / 2 + (k : ℝ) * N} = 0 :=
  ae_all_iff.mpr (fun _k => periodicCircularProcess_ae_no_fixed_atom β hβ N hN _)

end
end SineBetaDLR

end
