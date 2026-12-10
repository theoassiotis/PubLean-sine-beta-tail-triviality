module

public import SineBetaMom.SinePhaseTransport
import SineBetaMom.ZetaPositivity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal Topology

namespace SineBetaMom

/-- Rational evaluations determine a continuous terminal phase. The
terminal angle is part of the same observation. -/
abbrev RationalTerminalPhase := (ℚ → ℝ) × ℝ

@[expose] def rationalTerminalPhase (P : PhaseModel) (ω : P.Sample) : RationalTerminalPhase :=
  (fun q => P.phase (q : ℝ) 0 ω, P.terminal ω)

theorem measurable_rationalTerminalPhase_of_adapted {P : PhaseModel} {β δ : ℝ}
    (hNoise : IsBrownianNoise P) (hSDE : SolvesPhaseSDE P β δ) (hTerminal : Measurable P.terminal) :
    Measurable (rationalTerminalPhase P) := by
  apply Measurable.prodMk _ hTerminal
  exact Measurable.of_eval fun q => ((hSDE (q : ℝ)).1 0).mono (noisePast_le_space hNoise 0) le_rfl

theorem measurable_rationalTerminalPhase {P : PhaseModel} {β δ : ℝ} (hP : IsPhaseModel P β δ) :
    Measurable (rationalTerminalPhase P) := by
  obtain ⟨_, hNoise, hSDE, hTerminal, _, _, _, _⟩ := hP
  exact measurable_rationalTerminalPhase_of_adapted hNoise hSDE hTerminal

private def terminalHits (u : RationalTerminalPhase) (a b : ℚ) : Prop :=
  ∃ k : ℤ, ∀ ε : ℚ, 0 < ε → ∃ q : ℚ, a ≤ q ∧ q ≤ b ∧
    |u.1 q - (u.2 + (2 * Real.pi) * (k : ℝ))| < (ε : ℝ)

private theorem measurableSet_terminalHits (a b : ℚ) :
    MeasurableSet {u : RationalTerminalPhase | terminalHits u a b} := by
  have hSet : {u : RationalTerminalPhase | terminalHits u a b} =
      ⋃ k : ℤ, ⋂ ε : ℚ, ⋂ _ : 0 < ε, ⋃ q : ℚ, ⋃ _ : a ≤ q, ⋃ _ : q ≤ b,
        {u : RationalTerminalPhase |
          |u.1 q - (u.2 + (2 * Real.pi) * (k : ℝ))| < (ε : ℝ)} := by
    ext u
    simp [terminalHits, and_left_comm]
  rw [hSet]
  apply MeasurableSet.iUnion
  intro k
  apply MeasurableSet.iInter
  intro ε
  apply MeasurableSet.iInter
  intro _
  apply MeasurableSet.iUnion
  intro q
  apply MeasurableSet.iUnion
  intro _
  apply MeasurableSet.iUnion
  intro _
  have hEval : Measurable (fun u : RationalTerminalPhase => u.1 q) :=
    (measurable_pi_apply q).comp measurable_fst
  have hLevel : Measurable (fun u : RationalTerminalPhase => u.2 + (2 * Real.pi) * (k : ℝ)) :=
    measurable_snd.add_const _
  exact measurableSet_lt (continuous_abs.measurable.comp (hEval.sub hLevel)) measurable_const

private theorem terminalHits_iff {P : PhaseModel} {ω : P.Sample}
    (hCont : Continuous (fun x => P.phase x 0 ω)) (a b : ℚ) :
    terminalHits (rationalTerminalPhase P ω) a b ↔
      (phasePoints P ω ∩ Icc (a : ℝ) (b : ℝ)).Nonempty := by
  constructor
  · rintro ⟨k, hk⟩
    let f (x : ℝ) := |P.phase x 0 ω - (P.terminal ω + (2 * Real.pi) * (k : ℝ))|
    have hContinuous : Continuous f := (hCont.sub continuous_const).abs
    obtain ⟨q, hqa, hqb, _⟩ := hk 1 (by norm_num)
    have hNe : (Icc (a : ℝ) (b : ℝ)).Nonempty :=
      ⟨q, by exact_mod_cast hqa, by exact_mod_cast hqb⟩
    obtain ⟨x, hx, hMin⟩ := isCompact_Icc.exists_isMinOn hNe hContinuous.continuousOn
    have hZero : f x = 0 := by
      by_contra h
      have hPos : 0 < f x := lt_of_le_of_ne (abs_nonneg _) (Ne.symm h)
      obtain ⟨ε, hε₁, hε₂⟩ := exists_rat_btwn hPos
      have hε : (0 : ℚ) < ε := by exact_mod_cast hε₁
      obtain ⟨t, hta, htb, ht⟩ := hk ε hε
      have htIcc : (t : ℝ) ∈ Icc (a : ℝ) (b : ℝ) :=
        ⟨by exact_mod_cast hta, by exact_mod_cast htb⟩
      exact ((hMin htIcc).trans_lt ht).not_gt hε₂
    exact ⟨x, ⟨k, sub_eq_zero.mp (abs_eq_zero.mp hZero)⟩, hx⟩
  · rintro ⟨x, ⟨k, hk⟩, hx⟩
    refine ⟨k, ?_⟩
    intro ε hε
    have hεR : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
    let f (y : ℝ) := |P.phase y 0 ω - (P.terminal ω + (2 * Real.pi) * (k : ℝ))|
    have hFx : f x = 0 := by simp [f, hk]
    have hContinuous : Continuous f := (hCont.sub continuous_const).abs
    by_cases hxb : x = (b : ℝ)
    · refine ⟨b, by exact_mod_cast (hx.1.trans_eq hxb), le_rfl, ?_⟩
      change f (b : ℝ) < (ε : ℝ)
      simpa only [← hxb, hFx] using hεR
    · have hIn : f ⁻¹' Iio (ε : ℝ) ∈ 𝓝 x :=
        hContinuous.continuousAt (Iio_mem_nhds (hFx.symm ▸ hεR))
      obtain ⟨η, hη, hBall⟩ := Metric.mem_nhds_iff.mp hIn
      obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn
        (lt_min (lt_of_le_of_ne hx.2 hxb) (lt_add_of_pos_right x hη))
      refine ⟨q, by exact_mod_cast (hx.1.trans hq₁.le),
        by exact_mod_cast (hq₂.trans_le (min_le_left _ _)).le, ?_⟩
      apply hBall
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hq₁)]
      have hUpper : (q : ℝ) < x + η := hq₂.trans_le (min_le_right _ _)
      linarith

private noncomputable def terminalMin (u : RationalTerminalPhase) (ab : ℚ × ℚ) : ℝ :=
  (⨅ q : ℚ, if terminalHits u ab.1 (min ab.2 q) then ((q : ℝ) : EReal) else ⊤).toReal

private theorem measurable_terminalMin (ab : ℚ × ℚ) : Measurable (fun u => terminalMin u ab) := by
  apply Measurable.ereal_toReal
  apply Measurable.iInf
  intro q
  exact Measurable.ite (measurableSet_terminalHits ab.1 (min ab.2 q)) measurable_const measurable_const

/-- The real spectral level set at a fixed angle is closed for a continuous
terminal phase. -/
theorem isClosed_phasePoints_of_continuous {P : PhaseModel} {ω : P.Sample}
    (hCont : Continuous (fun x => P.phase x 0 ω)) : IsClosed (phasePoints P ω) := by
  let f (x : ℝ) := (P.phase x 0 ω - P.terminal ω) / (2 * Real.pi)
  have hc : Continuous f := (hCont.sub continuous_const).div_const _
  have hEq : phasePoints P ω = f ⁻¹' Set.range ((↑) : ℤ → ℝ) := by
    ext x
    change (∃ j : ℤ, P.phase x 0 ω = P.terminal ω + 2 * Real.pi * (j : ℝ)) ↔ ∃ j : ℤ, (j : ℝ) = f x
    have hπ : 2 * Real.pi ≠ 0 := ne_of_gt (by positivity)
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨j, ((div_eq_iff hπ).mpr (by rw [hj]; ring)).symm⟩
    · rintro ⟨j, hj⟩
      have he := (div_eq_iff hπ).mp hj.symm
      exact ⟨j, by linarith⟩
  rw [hEq]
  exact Real.isClosed_range_intCast.preimage hc

private theorem terminalMin_isLeast {P : PhaseModel} {ω : P.Sample}
    (hCont : Continuous (fun x => P.phase x 0 ω))
    {ab : ℚ × ℚ} (hHit : terminalHits (rationalTerminalPhase P ω) ab.1 ab.2) :
    IsLeast (phasePoints P ω ∩ Icc (ab.1 : ℝ) (ab.2 : ℝ))
      (terminalMin (rationalTerminalPhase P ω) ab) := by
  let A := phasePoints P ω ∩ Icc (ab.1 : ℝ) (ab.2 : ℝ)
  have hA : IsCompact A := isCompact_Icc.inter_left (isClosed_phasePoints_of_continuous hCont)
  obtain ⟨x, hMem, hLe⟩ := hA.exists_isLeast ((terminalHits_iff hCont ab.1 ab.2).mp hHit)
  have hCut (q : ℚ) : terminalHits (rationalTerminalPhase P ω) ab.1 (min ab.2 q) ↔ x ≤ (q : ℝ) := by
    rw [terminalHits_iff hCont]
    constructor
    · rintro ⟨y, hy, hlo, hhi⟩
      have hBoth : y ≤ min (ab.2 : ℝ) (q : ℝ) := by exact_mod_cast hhi
      exact (hLe ⟨hy, hlo, hBoth.trans (min_le_left _ _)⟩).trans (hBoth.trans (min_le_right _ _))
    · intro h
      have hBoth : x ≤ min (ab.2 : ℝ) (q : ℝ) := le_min hMem.2.2 h
      exact ⟨x, hMem.1, hMem.2.1, by exact_mod_cast hBoth⟩
  let c (q : ℚ) : EReal :=
    if terminalHits (rationalTerminalPhase P ω) ab.1 (min ab.2 q) then ((q : ℝ) : EReal) else ⊤
  have hInf : (⨅ q, c q) = (x : EReal) := by
    apply le_antisymm
    · by_contra! h
      obtain ⟨q, hq₁, hq₂⟩ := EReal.exists_rat_btwn_of_lt h
      have hActive := (hCut q).mpr (EReal.coe_lt_coe_iff.mp hq₁).le
      have hC : c q = ((q : ℝ) : EReal) := ite_eq_left hActive
      exact hq₂.not_ge (iInf_le_of_le q hC.le)
    · apply le_iInf
      intro q
      by_cases hActive : terminalHits (rationalTerminalPhase P ω) ab.1 (min ab.2 q)
      · rw [show c q = ((q : ℝ) : EReal) from ite_eq_left hActive]
        exact EReal.coe_le_coe ((hCut q).mp hActive)
      · rw [show c q = ⊤ from ite_eq_right hActive]
        exact le_top
  have hEq : terminalMin (rationalTerminalPhase P ω) ab = x := by
    change (⨅ q, c q).toReal = x
    rw [hInf, EReal.toReal_coe]
  rw [hEq]
  exact ⟨hMem, hLe⟩

private def terminalSelects (u : RationalTerminalPhase) (ab : ℚ × ℚ) : Prop :=
  terminalHits u ab.1 ab.2 ∧ ∀ cd : ℚ × ℚ, Encodable.encode cd < Encodable.encode ab →
    ¬ (terminalHits u cd.1 cd.2 ∧ terminalMin u cd = terminalMin u ab)

private theorem measurableSet_terminalSelects (ab : ℚ × ℚ) :
    MeasurableSet {u : RationalTerminalPhase | terminalSelects u ab} := by
  have hEq : {u : RationalTerminalPhase | terminalSelects u ab} =
      {u | terminalHits u ab.1 ab.2} ∩
      (⋂ cd : ℚ × ℚ, ⋂ _ : Encodable.encode cd < Encodable.encode ab,
        ({u | terminalHits u cd.1 cd.2} ∩ {u | terminalMin u cd = terminalMin u ab})ᶜ) := by
    ext u
    simp [terminalSelects]
  rw [hEq]
  exact (measurableSet_terminalHits _ _).inter (MeasurableSet.iInter fun cd =>
    MeasurableSet.iInter fun _ => ((measurableSet_terminalHits _ _).inter
      (measurableSet_eq_fun (measurable_terminalMin cd) (measurable_terminalMin ab))).compl)

private theorem terminalMin_injOn_selected (u : RationalTerminalPhase) :
    Set.InjOn (terminalMin u) {ab | terminalSelects u ab} := by
  intro ab hab cd hcd hEq
  apply Encodable.encode_injective
  apply le_antisymm
  · exact le_of_not_gt fun h => hab.2 cd h ⟨hcd.1, hEq.symm⟩
  · exact le_of_not_gt fun h => hcd.2 ab h ⟨hab.1, hEq⟩

private theorem terminalMin_mem_selected_image (u : RationalTerminalPhase) {ab : ℚ × ℚ}
    (hHit : terminalHits u ab.1 ab.2) :
    terminalMin u ab ∈ terminalMin u '' {cd | terminalSelects u cd} := by
  let x := terminalMin u ab
  let Good (n : ℕ) := ∃ cd : ℚ × ℚ, Encodable.encode cd = n ∧
    terminalHits u cd.1 cd.2 ∧ terminalMin u cd = x
  have hExists : ∃ n, Good n := ⟨_, ab, rfl, hHit, rfl⟩
  obtain ⟨cd, hCode, hCD, hxCD⟩ := Nat.find_spec hExists
  refine ⟨cd, ⟨hCD, ?_⟩, hxCD⟩
  intro ef hLess hEF
  have hGood : Good (Encodable.encode ef) := ⟨ef, rfl, hEF.1, hEF.2.trans hxCD⟩
  exact (Nat.find_min' hExists hGood).not_gt (hLess.trans_eq hCode)

private theorem terminalMin_image_selected {P : PhaseModel} {ω : P.Sample}
    (hCont : Continuous (fun x => P.phase x 0 ω))
    (hLocal : ∀ R : ℝ, (phasePoints P ω ∩ Icc (-R) R).Finite) :
    terminalMin (rationalTerminalPhase P ω) '' {ab | terminalSelects (rationalTerminalPhase P ω) ab} =
      phasePoints P ω := by
  let u := rationalTerminalPhase P ω
  ext x
  constructor
  · rintro ⟨ab, hab, rfl⟩
    exact (terminalMin_isLeast hCont hab.1).1.1
  · intro hx
    let B := phasePoints P ω \ {x}
    have hB (R : ℝ) : (B ∩ Icc (-R) R).Finite :=
      (hLocal R).subset (fun y hy => ⟨hy.1.1, hy.2⟩)
    have hNot : x ∉ B := fun h => h.2 rfl
    obtain ⟨a, b, hIn, hAvoid⟩ := exists_rationalInterval_avoiding hB hNot
    obtain ⟨a', ha₁, ha₂⟩ := exists_rat_btwn hIn.1
    obtain ⟨b', hb₁, hb₂⟩ := exists_rat_btwn hIn.2
    have hHere (y : ℝ) (hy : y ∈ phasePoints P ω ∩ Icc (a' : ℝ) (b' : ℝ)) : y = x := by
      by_contra h
      have hyB : y ∈ B := ⟨hy.1, by simpa using h⟩
      exact (Set.disjoint_left.mp hAvoid hyB) ⟨ha₁.trans_le hy.2.1, hy.2.2.trans_lt hb₂⟩
    have hHit := (terminalHits_iff hCont a' b').mpr ⟨x, hx, ha₂.le, hb₁.le⟩
    have hRoot := hHere _ (terminalMin_isLeast hCont (ab := (a', b')) hHit).1
    exact hRoot ▸ terminalMin_mem_selected_image u hHit

/-- The real point measure reconstructed measurably from terminal data on
the rational spectral coordinates. On locally finite continuous samples,
each point is listed once, using its first rational interval. -/
noncomputable def pointMeasureFromTerminal (u : RationalTerminalPhase) : Measure ℝ :=
  Measure.sum (fun ab : ℚ × ℚ =>
    if terminalSelects u ab then Measure.dirac (terminalMin u ab) else 0)

theorem measurable_pointMeasureFromTerminal : Measurable pointMeasureFromTerminal := by
  apply Measure.measurable_of_measurable_coe
  intro A hA
  simp_rw [pointMeasureFromTerminal, Measure.sum_apply _ hA]
  apply Measurable.tsum
  intro ab
  have hFun : (fun u : RationalTerminalPhase =>
      (if terminalSelects u ab then Measure.dirac (terminalMin u ab) else 0) A) =
      fun u => if terminalSelects u ab then A.indicator (1 : ℝ → ℝ≥0∞) (terminalMin u ab) else 0 := by
    funext u
    by_cases h : terminalSelects u ab <;> simp [h, Measure.dirac_apply' _ hA]
  rw [hFun]
  have hOne : Measurable (1 : ℝ → ℝ≥0∞) := measurable_const
  exact Measurable.ite (measurableSet_terminalSelects ab)
    ((hOne.indicator hA).comp (measurable_terminalMin ab)) measurable_const

private theorem pointMeasureFromTerminal_apply_selected (u : RationalTerminalPhase) {A : Set ℝ}
    (hA : MeasurableSet A) : pointMeasureFromTerminal u A =
      ((terminalMin u '' {ab | terminalSelects u ab}) ∩ A).encard.toENNReal := by
  let E : Set (ℚ × ℚ) := {ab | terminalSelects u ab ∧ terminalMin u ab ∈ A}
  have hE : MeasurableSet E := E.to_countable.measurableSet
  have hRule (ab : ℚ × ℚ) :
      (if terminalSelects u ab then Measure.dirac (terminalMin u ab) else 0) A =
      E.indicator (1 : (ℚ × ℚ) → ℝ≥0∞) ab := by
    by_cases h : terminalSelects u ab <;> by_cases hb : terminalMin u ab ∈ A <;>
      simp [h, hb, E, Measure.dirac_apply' _ hA]
  have hImage : terminalMin u '' E = (terminalMin u '' {ab | terminalSelects u ab}) ∩ A := by
    rw [show E = {ab | terminalSelects u ab} ∩ terminalMin u ⁻¹' A from rfl,
      Set.image_inter_preimage]
  have hInjective : Set.InjOn (terminalMin u) E := (terminalMin_injOn_selected u).mono
    (fun _ hn => hn.1)
  simp_rw [pointMeasureFromTerminal, Measure.sum_apply _ hA, hRule]
  rw [← lintegral_count, lintegral_indicator hE]
  simp_rw [Pi.one_apply]
  rw [lintegral_one, Measure.restrict_apply_univ, measure_count_eq_encard, ← hInjective.encard_image, hImage]

/-- Finiteness of the measure reconstructed from rational data on growing
compact intervals implies local finiteness of the entire continuous level set. -/
theorem phasePoints_locallyFinite_of_pointMeasureFromTerminal {P : PhaseModel} {ω : P.Sample}
    (hCont : Continuous (fun x => P.phase x 0 ω))
    (hFin : ∀ n : ℕ, pointMeasureFromTerminal (rationalTerminalPhase P ω) (Icc (-(n : ℝ)) n) < ∞) :
    ∀ R : ℝ, (phasePoints P ω ∩ Icc (-R) R).Finite := by
  let u := rationalTerminalPhase P ω
  intro R
  obtain ⟨n, hn⟩ := exists_nat_gt |R|
  let S := (terminalMin u '' {ab | terminalSelects u ab}) ∩ Icc (-(n : ℝ)) n
  have hS : S.Finite := by
    have hN : pointMeasureFromTerminal u (Icc (-(n : ℝ)) n) < ∞ := hFin n
    rw [pointMeasureFromTerminal_apply_selected u measurableSet_Icc, ENat.toENNReal_lt_top,
      Set.encard_lt_top_iff] at hN
    exact hN
  apply hS.subset
  intro x hx
  rw [← hS.isClosed.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  let r := min ε ((n : ℝ) - |R|)
  have hr : 0 < r := lt_min hε (sub_pos.mpr hn)
  obtain ⟨a, ha₁, ha₂⟩ := exists_rat_btwn (sub_lt_self x hr)
  obtain ⟨b, hb₁, hb₂⟩ := exists_rat_btwn (lt_add_of_pos_right x hr)
  have hHit := (terminalHits_iff hCont a b).mpr ⟨x, hx.1, ha₂.le, hb₁.le⟩
  let y := terminalMin u (a,b)
  obtain ⟨_, hylo, hyhi⟩ := (terminalMin_isLeast hCont (ab := (a,b)) hHit).1
  have habs : |y-x| < r := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hxabs : |x| ≤ |R| := (abs_le.mpr hx.2).trans (le_abs_self _)
  have hyabs : |y| ≤ n := calc
    |y| = |(y-x)+x| := by ring_nf
    _ ≤ |y-x| + |x| := abs_add_le _ _
    _ ≤ n := by linarith [habs.le, min_le_right ε ((n : ℝ)-|R|)]
  have hyS : y ∈ S := ⟨terminalMin_mem_selected_image u hHit, abs_le.mp hyabs⟩
  exact ⟨y, hyS, by rw [Real.dist_eq, abs_sub_comm]; exact habs.trans_le (min_le_left _ _)⟩

theorem pointMeasureFromTerminal_eq_of_continuous_localFinite {P : PhaseModel} {ω : P.Sample}
    (hCont : Continuous (fun x => P.phase x 0 ω))
    (hLocal : ∀ R : ℝ, (phasePoints P ω ∩ Icc (-R) R).Finite) :
    pointMeasureFromTerminal (rationalTerminalPhase P ω) = phasePointObservation P ω := by
  apply Measure.ext
  intro A hA
  rw [pointMeasureFromTerminal_apply_selected _ hA, terminalMin_image_selected hCont hLocal,
    phasePointObservation_apply P ω hA]
  rfl

/-- Equality in law of the rational coordinates of the terminal continuous
phase and angle implies equality in law of the full point measure. -/
theorem phasePointObservation_law_eq_of_terminalPhase_law {β δ : ℝ} {P S : PhaseModel}
    (hP : IsPhaseModel P β δ) (hS : IsPhaseModel S β δ)
    (hLaw : P.law.map (rationalTerminalPhase P) = S.law.map (rationalTerminalPhase S)) :
    P.law.map (phasePointObservation P) = S.law.map (phasePointObservation S) := by
  have hP' : pointMeasureFromTerminal ∘ rationalTerminalPhase P =ᵐ[P.law] phasePointObservation P := by
    filter_upwards [hP.2.2.2.2.2.2.2] with ω hω
    exact pointMeasureFromTerminal_eq_of_continuous_localFinite hω.1 hω.2
  have hS' : pointMeasureFromTerminal ∘ rationalTerminalPhase S =ᵐ[S.law] phasePointObservation S := by
    filter_upwards [hS.2.2.2.2.2.2.2] with ω hω
    exact pointMeasureFromTerminal_eq_of_continuous_localFinite hω.1 hω.2
  rw [← Measure.map_congr hP', ← Measure.map_congr hS',
    ← Measure.map_map measurable_pointMeasureFromTerminal (measurable_rationalTerminalPhase hP),
    ← Measure.map_map measurable_pointMeasureFromTerminal (measurable_rationalTerminalPhase hS), hLaw]

/-- Uniqueness in law of the rational terminal phase observations, jointly
with the terminal angle, suffices for the joint count-law obligation. -/
def rationalTerminalPhaseLawUnique : Prop :=
  ∀ (β δ : ℝ), 0 < β → 0 ≤ δ → ∀ (P S : PhaseModel),
    IsPhaseModel P β δ → IsPhaseModel S β δ →
    P.law.map (rationalTerminalPhase P) = S.law.map (rationalTerminalPhase S)

theorem phaseCountLawUnique_of_rationalTerminalPhaseLawUnique (hUnique : rationalTerminalPhaseLawUnique) :
    phaseCountLawUnique := by
  intro β δ hβ hδ P S hP hS m A hA
  let E (μ : Measure ℝ) (i : Fin m) := μ (A i)
  have hE : Measurable E := Measurable.of_eval fun i => Measure.measurable_coe (hA i)
  have h := phasePointObservation_law_eq_of_terminalPhase_law hP hS
    (hUnique β δ hβ hδ P S hP hS)
  have hMap := congrArg (Measure.map E) h
  rw [Measure.map_map hE (measurable_phasePointObservation hP),
    Measure.map_map hE (measurable_phasePointObservation hS)] at hMap
  simpa only [Function.comp_def, E, phasePointObservation_apply _ _ (hA _)] using hMap

/-- The terminal angle contributes the same independent factor to the
rational phase array in every realization at a fixed tilt. -/
theorem map_rationalTerminalPhase_eq_prod {P : PhaseModel} {β δ : ℝ} (hP : IsPhaseModel P β δ) :
    P.law.map (rationalTerminalPhase P) =
      (P.law.map (fun ω (q : ℚ) => P.phase (q : ℝ) 0 ω)).prod (terminalLaw δ) := by
  obtain ⟨_, hNoise, hSDE, hTerminal, hTermLaw, hIndep, _, _⟩ := hP
  let X (ω : P.Sample) (q : ℚ) := P.phase (q : ℝ) 0 ω
  have hX : Measurable X := Measurable.of_eval fun q =>
    ((hSDE (q : ℝ)).1 0).mono (noisePast_le_space hNoise 0) le_rfl
  have hXNoise : @Measurable P.Sample (ℚ → ℝ) (allNoise P) inferInstance X :=
    @Measurable.of_eval P.Sample ℚ (fun _ => ℝ) (allNoise P) _ X fun q => ((hSDE (q : ℝ)).1 0).mono
      (le_iSup (fun t => noisePast P t) (0 : ℝ)) le_rfl
  have hIndepFun : IndepFun X P.terminal P.law := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_left hIndep.symm hXNoise.comap_le
  have hProduct := hIndepFun.map_prod_eq_prod_map_map hX.aemeasurable hTerminal.aemeasurable
  rw [hTermLaw] at hProduct
  exact hProduct

theorem phasePointObservation_law_eq_of_phaseArray_law {β δ : ℝ} {P S : PhaseModel}
    (hP : IsPhaseModel P β δ) (hS : IsPhaseModel S β δ)
    (hLaw : P.law.map (fun ω (q : ℚ) => P.phase (q : ℝ) 0 ω) =
      S.law.map (fun ω (q : ℚ) => S.phase (q : ℝ) 0 ω)) :
    P.law.map (phasePointObservation P) = S.law.map (phasePointObservation S) := by
  apply phasePointObservation_law_eq_of_terminalPhase_law hP hS
  rw [map_rationalTerminalPhase_eq_prod hP, map_rationalTerminalPhase_eq_prod hS, hLaw]

theorem phaseCountLawUnique_of_terminalPhaseArrayLawUnique
    (hUnique : ∀ (β δ : ℝ), 0 < β → 0 ≤ δ → ∀ (P S : PhaseModel),
      IsPhaseModel P β δ → IsPhaseModel S β δ →
      P.law.map (fun ω (q : ℚ) => P.phase (q : ℝ) 0 ω) =
        S.law.map (fun ω (q : ℚ) => S.phase (q : ℝ) 0 ω)) : phaseCountLawUnique := by
  apply phaseCountLawUnique_of_rationalTerminalPhaseLawUnique
  intro β δ hβ hδ P S hP hS
  rw [map_rationalTerminalPhase_eq_prod hP, map_rationalTerminalPhase_eq_prod hS,
    hUnique β δ hβ hδ P S hP hS]

end SineBetaMom

end
