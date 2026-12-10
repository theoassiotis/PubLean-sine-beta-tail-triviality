module

public import SineBetaMom.ReversedCanonicalObservedMeasurable
public import SineBetaMom.ReversedCanonicalMeasurabilityPhaseUnique
public import SineBetaMom.ReversedCanonicalPhase
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

@[expose] public section

noncomputable section

open Filter MeasureTheory Set unitInterval
open scoped Matrix Topology

namespace SineBetaMom

/-- The common power envelope for the upward geometry and its normalized
prefixes. The powers refer to physical time, measured from the entrance. -/
def ReversedCanonicalPowerBounds (P : DiracPath) (a η : ℝ) : Prop :=
  ∃ C ≥ (1 : ℝ), ∀ u ∈ Ioc (0 : ℝ) 1,
    C⁻¹ * u^(-a+η) ≤ P.y u ∧ P.y u ≤ C * u^(-a-η) ∧ |P.x u| ≤ C * u^(-a-η)

private def hasReversedCanonicalPowerBound (P : DiracPath) (a η C u : ℝ) : Prop :=
  C⁻¹ * u^(-a+η) ≤ P.y u ∧ P.y u ≤ C * u^(-a-η) ∧ |P.x u| ≤ C * u^(-a-η)

private theorem hasReversedCanonicalPowerBound_mono {P : DiracPath} {a η C D u : ℝ}
    (hu : 0 < u) (hC : 0 < C) (hCD : C ≤ D)
    (h : hasReversedCanonicalPowerBound P a η C u) :
    hasReversedCanonicalPowerBound P a η D u :=
  ⟨(mul_le_mul_of_nonneg_right (inv_anti₀ hC hCD) (Real.rpow_nonneg hu.le _)).trans h.1,
    h.2.1.trans (mul_le_mul_of_nonneg_right hCD (Real.rpow_nonneg hu.le _)),
    h.2.2.trans (mul_le_mul_of_nonneg_right hCD (Real.rpow_nonneg hu.le _))⟩

private theorem hasReversedCanonicalPowerBound_of_rational {P : DiracPath} {a η C : ℝ}
    (hx : ContinuousOn P.x (Ioc (0 : ℝ) 1)) (hy : ContinuousOn P.y (Ioc (0 : ℝ) 1))
    (h : ∀ q : ℚ, (q : ℝ) ∈ Ioc (0 : ℝ) 1 → hasReversedCanonicalPowerBound P a η C q)
    {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) : hasReversedCanonicalPowerBound P a η C u := by
  obtain ⟨q, _, hqu, hq⟩ := Real.exists_seq_rat_strictMono_tendsto u
  have hpos : ∀ᶠ n in atTop, 0 < (q n : ℝ) := hq (Ioi_mem_nhds hu.1)
  have hmem : ∀ᶠ n in atTop, (q n : ℝ) ∈ Ioc (0 : ℝ) 1 :=
    hpos.mono fun n hn => ⟨hn, (hqu n).le.trans hu.2⟩
  have hq' : Tendsto (fun n => (q n : ℝ)) atTop (𝓝[Ioc (0 : ℝ) 1] u) :=
    tendsto_nhdsWithin_iff.mpr ⟨hq, hmem⟩
  have hqH := hmem.mono fun n hn => h (q n) hn
  have hYX := (hy u hu).tendsto.comp hq'
  have hXX := ((hx u hu).abs.tendsto).comp hq'
  have hPow (s : ℝ) : ContinuousAt (fun u : ℝ => u^s) u :=
    Real.continuousAt_rpow_const _ _ (Or.inl hu.1.ne')
  exact ⟨le_of_tendsto_of_tendsto (((hPow _).const_mul C⁻¹).tendsto.comp hq) hYX
      (hqH.mono fun _ h' => h'.1),
    le_of_tendsto_of_tendsto hYX (((hPow _).const_mul C).tendsto.comp hq)
      (hqH.mono fun _ h' => h'.2.1),
    le_of_tendsto_of_tendsto hXX (((hPow _).const_mul C).tendsto.comp hq)
      (hqH.mono fun _ h' => h'.2.2)⟩

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Rational evaluations suffice to test the existence of the envelope. -/
theorem measurableSet_reversedCanonicalPowerBounds (P : Ω → DiracPath) (a η : ℝ)
    (hxM : Measurable (fun p : Ω × ℝ => (P p.1).x p.2))
    (hyM : Measurable (fun p : Ω × ℝ => (P p.1).y p.2))
    (hx : ∀ ω, ContinuousOn (P ω).x (Ioc (0 : ℝ) 1))
    (hy : ∀ ω, ContinuousOn (P ω).y (Ioc (0 : ℝ) 1)) :
    MeasurableSet {ω | ReversedCanonicalPowerBounds (P ω) a η} := by
  let E (n : ℕ) (q : ℚ) := {ω | (q : ℝ) ∈ Ioc (0 : ℝ) 1 →
    hasReversedCanonicalPowerBound (P ω) a η ((n : ℝ) + 1) q}
  have hE (n : ℕ) (q : ℚ) : MeasurableSet (E n q) := by
    by_cases hq : (q : ℝ) ∈ Ioc (0 : ℝ) 1
    · have hXm : Measurable (fun ω => (P ω).x q) := hxM.comp (measurable_id.prodMk measurable_const)
      have hYm : Measurable (fun ω => (P ω).y q) := hyM.comp (measurable_id.prodMk measurable_const)
      simp only [E, hq, true_implies, hasReversedCanonicalPowerBound]
      exact (measurableSet_le measurable_const hYm).inter
        ((measurableSet_le hYm measurable_const).inter (measurableSet_le (continuous_abs.measurable.comp hXm) measurable_const))
    · have he : E n q = Set.univ := by
        ext ω
        simp only [E, mem_ofPred_eq, hq, false_implies, mem_univ]
      rw [he]
      exact MeasurableSet.univ
  have hEq : {ω | ReversedCanonicalPowerBounds (P ω) a η} = ⋃ n : ℕ, ⋂ q : ℚ, E n q := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, mem_iInter]
    constructor
    · rintro ⟨C, hC, h⟩
      obtain ⟨n, hn⟩ := exists_nat_ge C
      refine ⟨n, fun q hq => ?_⟩
      exact hasReversedCanonicalPowerBound_mono hq.1 (zero_lt_one.trans_le hC)
        (hn.trans (le_add_of_nonneg_right zero_le_one)) (h q hq)
    · rintro ⟨n, hn⟩
      exact ⟨(n : ℝ) + 1, le_add_of_nonneg_left (Nat.cast_nonneg _),
        fun u hu => hasReversedCanonicalPowerBound_of_rational (hx ω) (hy ω) hn hu⟩
  rw [hEq]
  exact MeasurableSet.iUnion fun n => MeasurableSet.iInter (hE n)

theorem ReversedCanonicalPowerBounds.height_pos {P : DiracPath} {a η : ℝ}
    (h : ReversedCanonicalPowerBounds P a η) {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) : 0 < P.y u :=
  (mul_pos (inv_pos.mpr (zero_lt_one.trans_le h.choose_spec.1))
    (Real.rpow_pos_of_pos hu.1 _)).trans_le (h.choose_spec.2 u hu).1

theorem ReversedCanonicalPowerBounds.intervalIntegrable {P : DiracPath} {a η : ℝ}
    (h : ReversedCanonicalPowerBounds P a η) (hη₃ : 3 * η < 1)
    (hxM : Measurable P.x) (hyM : Measurable P.y) :
    IntervalIntegrable (reversedDiracWeightedCoefficient P a) volume 0 1 :=
  intervalIntegrable_reversedDiracWeightedCoefficient_of_powerBounds zero_le_one
    (zero_lt_one.trans_le h.choose_spec.1) hη₃ hxM hyM
    (fun u hu => (h.choose_spec.2 u hu).1) (fun u hu => (h.choose_spec.2 u hu).2.1)
    (fun u hu => (h.choose_spec.2 u hu).2.2)

/-- The normalized global phase on a geometry with the source power bounds. -/
def reversedCanonicalPowerBoundedPhase {P : DiracPath} {a η : ℝ}
    (ha : 0 ≤ a) (hη : 0 ≤ η) (hη₃ : 3*η < 1)
    (hxM : Measurable P.x) (hyM : Measurable P.y)
    (hx : ContinuousOn P.x (Ioc (0 : ℝ) 1)) (hy : ContinuousOn P.y (Ioc (0 : ℝ) 1))
    (h : ReversedCanonicalPowerBounds P a η) : C(ℝ × I, ℝ) :=
  let hC := zero_lt_one.trans_le h.choose_spec.1
  let hA := ReversedCanonicalPowerBounds.intervalIntegrable h hη₃ hxM hyM
  reversedCanonicalGlobalPhase ha hC hη hη₃ hx hy (fun u hu => (h.choose_spec.2 u hu).1)
    (fun u hu => (h.choose_spec.2 u hu).2.1) (fun u hu => (h.choose_spec.2 u hu).2.2) hA

/-- Once the power envelope holds, integration and the lift are the only
operations used in the phase. All admissible envelope constants give the
same phase. -/
theorem reversedCanonicalPowerBoundedPhase_eq_globalPhase {P : DiracPath} {a η C : ℝ}
    (ha : 0 ≤ a) (hη : 0 ≤ η) (hη₃ : 3*η < 1)
    (hxM : Measurable P.x) (hyM : Measurable P.y)
    (hx : ContinuousOn P.x (Ioc (0 : ℝ) 1)) (hy : ContinuousOn P.y (Ioc (0 : ℝ) 1))
    (h : ReversedCanonicalPowerBounds P a η) (hC : 0 < C)
    (hL : ∀ u ∈ Ioc (0 : ℝ) 1, C⁻¹ * u^(-a+η) ≤ P.y u)
    (hU : ∀ u ∈ Ioc (0 : ℝ) 1, P.y u ≤ C * u^(-a-η))
    (hX : ∀ u ∈ Ioc (0 : ℝ) 1, |P.x u| ≤ C * u^(-a-η))
    (hA : IntervalIntegrable (reversedDiracWeightedCoefficient P a) volume 0 1) :
    reversedCanonicalPowerBoundedPhase ha hη hη₃ hxM hyM hx hy h =
      reversedCanonicalGlobalPhase ha hC hη hη₃ hx hy hL hU hX hA := by
  rfl

@[simp] theorem reversedCanonicalPowerBoundedPhase_zero {P : DiracPath} {a η : ℝ}
    (ha : 0 ≤ a) (hη : 0 ≤ η) (hη₃ : 3*η < 1)
    (hxM : Measurable P.x) (hyM : Measurable P.y)
    (hx : ContinuousOn P.x (Ioc (0 : ℝ) 1)) (hy : ContinuousOn P.y (Ioc (0 : ℝ) 1))
    (h : ReversedCanonicalPowerBounds P a η) (z : ℝ) :
    reversedCanonicalPowerBoundedPhase ha hη hη₃ hxM hyM hx hy h (z, 0) = 0 :=
  reversedCanonicalGlobalPhase_zero_time ha (zero_lt_one.trans_le h.choose_spec.1) hη hη₃ hx hy
    (fun u hu => (h.choose_spec.2 u hu).1) (fun u hu => (h.choose_spec.2 u hu).2.1)
    (fun u hu => (h.choose_spec.2 u hu).2.2) (ReversedCanonicalPowerBounds.intervalIntegrable h hη₃ hxM hyM) z

/-- The lifted phase has exactly the branch ambiguity of the complex
moving frame `A−iB`. -/
theorem reversedCanonicalPowerBoundedPhase_lifts {P : DiracPath} {a η : ℝ}
    (ha : 0 ≤ a) (hη : 0 ≤ η) (hη₃ : 3*η < 1)
    (hxM : Measurable P.x) (hyM : Measurable P.y)
    (hx : ContinuousOn P.x (Ioc (0 : ℝ) 1)) (hy : ContinuousOn P.y (Ioc (0 : ℝ) 1))
    (h : ReversedCanonicalPowerBounds P a η)
    (hA : IntervalIntegrable (reversedDiracWeightedCoefficient P a) volume 0 1) (z : ℝ) (u : I) :
    ∃ k : ℤ, reversedCanonicalPowerBoundedPhase ha hη hη₃ hxM hyM hx hy h (z, u) =
      canonicalPhasePrincipalAngle
        (reversedCanonicalFrameVector P (reversedDiracGlobalSolution ha hA z) u) +
        4 * Real.pi * (k : ℝ) :=
  by
    let F : C(ℝ × I, ℝ × ℝ) :=
      ⟨fun w => reversedCanonicalFrameVector P (reversedDiracGlobalSolution ha hA w.1) w.2,
        continuous_reversedCanonicalGlobalFrame ha (zero_lt_one.trans_le h.choose_spec.1)
          hη hη₃ hx hy (fun u hu => (h.choose_spec.2 u hu).1)
          (fun u hu => (h.choose_spec.2 u hu).2.1) (fun u hu => (h.choose_spec.2 u hu).2.2) hA⟩
    have hne (w : ℝ × I) : F w ≠ 0 :=
      reversedCanonicalGlobalFrame_ne_zero ha hx hy (fun _ hu => ReversedCanonicalPowerBounds.height_pos h hu) hA w.1 w.2
    have hre (z : ℝ) : 0 < (F (z, 0)).1 := by
      change 0 < (reversedCanonicalFrameVector P (reversedDiracGlobalSolution ha hA z) 0).1
      rw [reversedCanonicalGlobalFrame_zero]
      norm_num
    have him (z : ℝ) : (F (z, 0)).2 = 0 := by
      change (reversedCanonicalFrameVector P (reversedDiracGlobalSolution ha hA z) 0).2 = 0
      rw [reversedCanonicalGlobalFrame_zero]
    exact canonicalVectorPhaseLift_eq_principal_add_four_pi F hne hre him z u

/-- Measurability of the full coefficient family when the geometry is
jointly measurable in the sample and physical time. -/
theorem measurable_reversedCanonicalRawPastCoefficient (P : Ω → DiracPath) (a : ℝ)
    (hx : Measurable (fun p : Ω × ℝ => (P p.1).x p.2))
    (hy : Measurable (fun p : Ω × ℝ => (P p.1).y p.2)) :
    Measurable (fun p : Ω × ℝ => reversedDiracWeightedCoefficient (P p.1) a p.2) := by
  let A (i j : Fin 2) : ReversedCanonicalCoefficient :=
    (if i = 0 then ContinuousLinearMap.inl ℝ ℝ ℝ else ContinuousLinearMap.inr ℝ ℝ ℝ).comp
      (if j = 0 then ContinuousLinearMap.fst ℝ ℝ ℝ else ContinuousLinearMap.snd ℝ ℝ ℝ)
  let R (i j : Fin 2) (p : Ω × ℝ) := diracHamiltonian (P p.1) p.2 i j
  have hR (i j : Fin 2) : Measurable (R i j) := by
    have hF (i j : Fin 2) : Measurable (fun p : Ω × ℝ => diracFrame (P p.1) p.2 i j) := by
      fin_cases i <;> fin_cases j <;>
        simp only [diracFrame, Matrix.smul_apply, smul_eq_mul] <;> fun_prop
    simp only [R, diracHamiltonian, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    exact ((hF 0 i).mul (hF 0 j)).add ((hF 1 i).mul (hF 1 j))
  have hEq (p : Ω × ℝ) : reversedDiracWeightedCoefficient (P p.1) a p.2 =
      R 1 0 p • A 0 0 + (p.2^a * R 1 1 p) • A 0 1 +
      (-(p.2^(-a) * R 0 0 p)) • A 1 0 + (-R 0 1 p) • A 1 1 := by
    ext <;> simp [reversedDiracWeightedCoefficient_apply, R, A, sub_eq_add_neg]
  simp only [hEq]
  exact ((((hR 1 0).smul measurable_const).add
      ((measurable_snd.pow_const a).mul (hR 1 1) |>.smul measurable_const)).add
      (((measurable_snd.pow_const (-a)).mul (hR 0 0)).neg.smul measurable_const)).add
      ((hR 0 1).neg.smul measurable_const)

/-- A jointly measurable family of bounded geometries yields a measurable
family of the exact normalized jointly continuous phases. -/
theorem measurable_reversedCanonicalPowerBoundedPhase_family (P : Ω → DiracPath) {a η : ℝ}
    (ha : 0 ≤ a) (hη : 0 ≤ η) (hη₃ : 3*η < 1)
    (hxM : Measurable (fun p : Ω × ℝ => (P p.1).x p.2))
    (hyM : Measurable (fun p : Ω × ℝ => (P p.1).y p.2))
    (hx : ∀ ω, ContinuousOn (P ω).x (Ioc (0 : ℝ) 1))
    (hy : ∀ ω, ContinuousOn (P ω).y (Ioc (0 : ℝ) 1))
    (hg : ∀ ω, ReversedCanonicalPowerBounds (P ω) a η) :
    Measurable (fun ω => reversedCanonicalPowerBoundedPhase ha hη hη₃
      (hxM.comp (measurable_const.prodMk measurable_id))
      (hyM.comp (measurable_const.prodMk measurable_id)) (hx ω) (hy ω) (hg ω)) := by
  have hsX (ω : Ω) : Measurable (P ω).x := hxM.comp (measurable_const.prodMk measurable_id)
  have hsY (ω : Ω) : Measurable (P ω).y := hyM.comp (measurable_const.prodMk measurable_id)
  let hA (ω : Ω) := ReversedCanonicalPowerBounds.intervalIntegrable (hg ω) hη₃ (hsX ω) (hsY ω)
  let H (w : (Ω × ℝ) × ℝ) := reversedDiracGlobalSolution ha (hA w.1.1) w.1.2 w.2
  have hHm : Measurable H := measurable_reversedDiracGlobalSolution_spectral ha zero_le_one P
    (measurable_reversedCanonicalRawPastCoefficient P a hxM hyM) hA
  let slice (z : ℝ) : C(I, ℝ × I) :=
    ⟨fun u => (z, u), (continuous_const : Continuous (fun _ : I => z)).prodMk continuous_id⟩
  let frame (ω : Ω) : C(ℝ × I, ℝ × ℝ) :=
    ⟨fun w => reversedCanonicalFrameVector (P ω) (reversedDiracGlobalSolution ha (hA ω) w.1) w.2,
      continuous_reversedCanonicalGlobalFrame ha (zero_lt_one.trans_le (hg ω).choose_spec.1)
        hη hη₃ (hx ω) (hy ω) (fun u hu => ((hg ω).choose_spec.2 u hu).1)
        (fun u hu => ((hg ω).choose_spec.2 u hu).2.1)
        (fun u hu => ((hg ω).choose_spec.2 u hu).2.2) (hA ω)⟩
  let Q (p : Ω × ℝ) : C(I, ℝ × ℝ) := (frame p.1).comp (slice p.2)
  have hQm : Measurable Q := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro u
    have hHu := hHm.comp (measurable_id.prodMk (measurable_const (a := (u : ℝ))))
    have h0 := (measurable_pi_apply 0).comp hHu
    have h1 := (measurable_pi_apply 1).comp hHu
    have hXu : Measurable (fun p : Ω × ℝ => (P p.1).x u) :=
      hxM.comp (measurable_fst.prodMk measurable_const)
    have hYu : Measurable (fun p : Ω × ℝ => (P p.1).y u) :=
      hyM.comp (measurable_fst.prodMk measurable_const)
    exact (h0.sub (hXu.mul h1)).prodMk (hYu.mul h1)
  have hQ0 (p : Ω × ℝ) : Q p 0 = (1,0) := reversedCanonicalGlobalFrame_zero ha (hA p.1) p.2
  let Ph (ω : Ω) := reversedCanonicalPowerBoundedPhase ha hη hη₃ (hsX ω) (hsY ω) (hx ω) (hy ω) (hg ω)
  let ph (p : Ω × ℝ) : C(I, ℝ) :=
    ⟨fun u => Ph p.1 (p.2, u), (Ph p.1).continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hph : Measurable ph := by
    apply measurable_reversedCanonicalPhasePath_of_lift Q hQm
    · exact fun p u => reversedCanonicalGlobalFrame_ne_zero ha (hx p.1) (hy p.1)
        (fun _ hu => ReversedCanonicalPowerBounds.height_pos (hg p.1) hu) (hA p.1) p.2 u
    · intro p
      rw [hQ0 p]
      norm_num
    · intro p
      rw [hQ0 p]
    · exact fun p => reversedCanonicalPowerBoundedPhase_zero ha hη hη₃
        (hsX p.1) (hsY p.1) (hx p.1) (hy p.1) (hg p.1) p.2
    · exact fun p u => reversedCanonicalPowerBoundedPhase_lifts ha hη hη₃
        (hsX p.1) (hsY p.1) (hx p.1) (hy p.1) (hg p.1) (hA p.1) p.2 u
  apply ContinuousMap.measurable_iff_eval.mpr
  intro w
  exact (ContinuousMap.measurable_eval w.2).comp (hph.comp (measurable_id.prodMk measurable_const))

open Classical in
/-- A total Borel map with the exact phase on all geometries with the source
power bounds. The completion on geometries outside this set is zero. -/
def reversedCanonicalPhaseFamily (P : Ω → DiracPath) {a η : ℝ}
    (ha : 0 ≤ a) (hη : 0 ≤ η) (hη₃ : 3*η < 1)
    (hxM : Measurable (fun p : Ω × ℝ => (P p.1).x p.2))
    (hyM : Measurable (fun p : Ω × ℝ => (P p.1).y p.2))
    (hx : ∀ ω, ContinuousOn (P ω).x (Ioc (0 : ℝ) 1))
    (hy : ∀ ω, ContinuousOn (P ω).y (Ioc (0 : ℝ) 1)) (ω : Ω) : C(ℝ × I, ℝ) :=
  if hg : ReversedCanonicalPowerBounds (P ω) a η then
    reversedCanonicalPowerBoundedPhase ha hη hη₃
      (hxM.comp (measurable_const.prodMk measurable_id))
      (hyM.comp (measurable_const.prodMk measurable_id)) (hx ω) (hy ω) hg
  else 0

theorem measurable_reversedCanonicalPhaseFamily (P : Ω → DiracPath) {a η : ℝ}
    (ha : 0 ≤ a) (hη : 0 ≤ η) (hη₃ : 3*η < 1)
    (hxM : Measurable (fun p : Ω × ℝ => (P p.1).x p.2))
    (hyM : Measurable (fun p : Ω × ℝ => (P p.1).y p.2))
    (hx : ∀ ω, ContinuousOn (P ω).x (Ioc (0 : ℝ) 1))
    (hy : ∀ ω, ContinuousOn (P ω).y (Ioc (0 : ℝ) 1)) :
    Measurable (reversedCanonicalPhaseFamily P ha hη hη₃ hxM hyM hx hy) := by
  classical
  let S : Set Ω := {ω | ReversedCanonicalPowerBounds (P ω) a η}
  have hS : MeasurableSet S := measurableSet_reversedCanonicalPowerBounds P a η hxM hyM hx hy
  have hXm : Measurable (fun p : S × ℝ => (P p.1).x p.2) :=
    hxM.comp ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)
  have hYm : Measurable (fun p : S × ℝ => (P p.1).y p.2) :=
    hyM.comp ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)
  exact Measurable.dite (s := S)
    (measurable_reversedCanonicalPowerBoundedPhase_family (fun ω : S => P ω) ha hη hη₃ hXm hYm
      (fun ω => hx ω) (fun ω => hy ω) (fun ω => ω.2)) measurable_const hS

@[simp] theorem reversedCanonicalPhaseFamily_eq (P : Ω → DiracPath) {a η : ℝ}
    (ha : 0 ≤ a) (hη : 0 ≤ η) (hη₃ : 3*η < 1)
    (hxM : Measurable (fun p : Ω × ℝ => (P p.1).x p.2))
    (hyM : Measurable (fun p : Ω × ℝ => (P p.1).y p.2))
    (hx : ∀ ω, ContinuousOn (P ω).x (Ioc (0 : ℝ) 1))
    (hy : ∀ ω, ContinuousOn (P ω).y (Ioc (0 : ℝ) 1)) {ω : Ω}
    (hg : ReversedCanonicalPowerBounds (P ω) a η) :
    reversedCanonicalPhaseFamily P ha hη hη₃ hxM hyM hx hy ω =
      reversedCanonicalPowerBoundedPhase ha hη hη₃
        (hxM.comp (measurable_const.prodMk measurable_id))
        (hyM.comp (measurable_const.prodMk measurable_id)) (hx ω) (hy ω) hg := by
  simp only [reversedCanonicalPhaseFamily, dite_eq_left hg]

end SineBetaMom

end
