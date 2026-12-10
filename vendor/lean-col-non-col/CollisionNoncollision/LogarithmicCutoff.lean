module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Algebra.Support

/-! The logarithmic cutoff of Assiotis–Suzuki, arXiv:2607.22333v1,
Lemma 2.1, (2.1)–(2.2). The fixed transition is `χ = 1 - smoothTransition`.
Its logarithmic argument uses `|log ε| / 2`, and the value at zero is one. -/

@[expose] public section

namespace CollisionNoncollision

open Set Filter Function
open scoped Topology ContDiff

noncomputable section

/-- The cutoff in the proof of Lemma 2.1, with its value at zero specified separately. -/
def logarithmicCutoff (ε t : ℝ) : ℝ :=
  if t = 0 then 1 else
    1 - Real.smoothTransition (Real.log (2 * |t| / ε) / (|Real.log ε| / 2))

private theorem logarithmicCutoff_eq (ε t : ℝ) :
    logarithmicCutoff ε t =
      1 - Real.smoothTransition (Real.log (2 * |t| / ε) / (|Real.log ε| / 2)) := by
  by_cases ht : t = 0 <;> simp [logarithmicCutoff, ht]

@[simp] theorem logarithmicCutoff_zero (ε : ℝ) : logarithmicCutoff ε 0 = 1 := by
  simp [logarithmicCutoff]

theorem logarithmicCutoff_even (ε t : ℝ) :
    logarithmicCutoff ε (-t) = logarithmicCutoff ε t := by
  simp only [logarithmicCutoff_eq, abs_neg]

theorem logarithmicCutoff_mem_Icc (ε t : ℝ) : logarithmicCutoff ε t ∈ Icc (0 : ℝ) 1 := by
  rw [logarithmicCutoff_eq]
  exact ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
    sub_le_self _ (Real.smoothTransition.nonneg _)⟩

private theorem logLength_pos {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    0 < |Real.log ε| / 2 := by
  have : 0 < |Real.log ε| := abs_pos.mpr (Real.log_neg hε hε1).ne
  positivity

theorem logarithmicCutoff_eq_one {ε t : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (ht : |t| ≤ ε / 2) : logarithmicCutoff ε t = 1 := by
  by_cases ht0 : t = 0
  · simp [ht0]
  rw [logarithmicCutoff_eq, Real.smoothTransition.zero_of_nonpos, sub_zero]
  apply div_nonpos_of_nonpos_of_nonneg _ (logLength_pos hε hε1).le
  apply Real.log_nonpos
  · positivity
  · apply (div_le_one hε).mpr
    linarith

private theorem logarithmicCutoff_eventually_one {ε t : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) (ht : |t| < ε / 2) :
    logarithmicCutoff ε =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
  have he : ∀ᶠ s in 𝓝 t, |s| < ε / 2 :=
    (isOpen_lt continuous_abs continuous_const).mem_nhds ht
  filter_upwards [he] with s hs
  exact logarithmicCutoff_eq_one hε hε1 hs.le

theorem logarithmicCutoff_contDiff {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ContDiff ℝ ∞ (logarithmicCutoff ε) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : t = 0
  · subst t
    exact contDiffAt_const.congr_of_eventuallyEq
      (logarithmicCutoff_eventually_one hε hε1 (by simpa using half_pos hε))
  · have hg : ContDiffAt ℝ ∞ (fun s : ℝ => Real.log (2 * |s| / ε) /
        (|Real.log ε| / 2)) t :=
      (((contDiffAt_const.mul (contDiffAt_abs ht)).div_const ε).log
        (by positivity)).div_const _
    have heq : logarithmicCutoff ε = (fun s =>
        1 - Real.smoothTransition (Real.log (2 * |s| / ε) / (|Real.log ε| / 2))) :=
      funext (logarithmicCutoff_eq ε)
    rw [heq]
    exact contDiffAt_const.sub (Real.smoothTransition.contDiff.contDiffAt.comp t hg)

/-- The stronger outer plateau used to keep the *closed* support strictly inside
`(-√ε, √ε)`. -/
theorem logarithmicCutoff_eq_zero {ε t : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (ht : Real.sqrt ε / 2 ≤ |t|) : logarithmicCutoff ε t = 0 := by
  have hs : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have htp : 0 < |t| := lt_of_lt_of_le (half_pos hs) ht
  rw [logarithmicCutoff_eq, Real.smoothTransition.one_of_one_le, sub_self]
  apply (le_div_iff₀ (logLength_pos hε hε1)).mpr
  have hlog : Real.log (Real.sqrt ε / ε) ≤ Real.log (2 * |t| / ε) :=
    Real.log_le_log (div_pos hs hε) ((div_le_div_iff_of_pos_right hε).mpr (by linarith))
  rw [Real.log_div hs.ne' hε.ne', Real.log_sqrt hε.le] at hlog
  rw [abs_of_neg (Real.log_neg hε hε1)]
  linarith

theorem logarithmicCutoff_tsupport_subset {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    tsupport (logarithmicCutoff ε) ⊆ {t : ℝ | |t| < Real.sqrt ε} := by
  have hs : tsupport (logarithmicCutoff ε) ⊆ {t : ℝ | |t| ≤ Real.sqrt ε / 2} := by
    apply closure_minimal
    · intro t ht
      by_contra hn
      exact ht (logarithmicCutoff_eq_zero hε hε1 (le_of_lt (lt_of_not_ge hn)))
    · exact isClosed_le continuous_abs continuous_const
  intro t ht
  have hp : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  exact lt_of_le_of_lt (show |t| ≤ Real.sqrt ε / 2 from hs ht) (by linarith)

theorem logarithmicCutoff_hasCompactSupport {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    HasCompactSupport (logarithmicCutoff ε) := by
  apply IsCompact.of_isClosed_subset (isCompact_Icc (a := -Real.sqrt ε) (b := Real.sqrt ε))
    (isClosed_tsupport _)
  intro t ht
  exact abs_le.mp (le_of_lt (logarithmicCutoff_tsupport_subset hε hε1 ht))

theorem exists_smoothTransition_deriv_bound :
    ∃ M : ℝ, 0 < M ∧ ∀ x : ℝ, |deriv Real.smoothTransition x| ≤ M := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  have hMp : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp))
  refine ⟨M + 1, by linarith, fun x => ?_⟩
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · exact (hM x hx).trans (by linarith)
  have hz : deriv Real.smoothTransition x = 0 := by
    by_cases hx0 : x < 0
    · apply HasDerivAt.deriv
      apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds hx0] with y hy
      exact Real.smoothTransition.zero_of_nonpos hy.le
    · have hx1 : 1 < x := by
        by_contra hn
        exact hx ⟨le_of_not_gt hx0, le_of_not_gt hn⟩
      apply HasDerivAt.deriv
      apply (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hx1] with y hy
      exact Real.smoothTransition.one_of_one_le hy.le
  rw [hz, abs_zero]
  linarith

private theorem logarithmicCutoff_deriv_abs {ε t : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (ht : t ≠ 0) :
    |deriv (logarithmicCutoff ε) t| =
      |deriv Real.smoothTransition (Real.log (2 * |t| / ε) / (|Real.log ε| / 2))| /
        (|t| * (|Real.log ε| / 2)) := by
  let L := |Real.log ε| / 2
  let a := Real.log (2 * |t| / ε) / L
  have htp : 0 < |t| := abs_pos.mpr ht
  have hL : 0 < L := logLength_pos hε hε1
  have habs : HasDerivAt (fun s : ℝ => |s|) (SignType.sign t : ℝ) t := hasDerivAt_abs ht
  have hg := ((habs.const_mul 2).div_const ε).log (by positivity : 2 * |t| / ε ≠ 0)
  have hg' := hg.div_const L
  have hs := (Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num)
  have hd := (hasDerivAt_const t (1 : ℝ)).sub ((hs a).hasDerivAt.comp t hg')
  have heq : logarithmicCutoff ε = (fun s =>
      1 - Real.smoothTransition (Real.log (2 * |s| / ε) / L)) :=
    funext (logarithmicCutoff_eq ε)
  change HasDerivAt (fun s : ℝ => 1 - Real.smoothTransition
    (Real.log (2 * |s| / ε) / L)) _ t at hd
  rw [heq, hd.deriv]
  change |0 - deriv Real.smoothTransition a * ((2 * (SignType.sign t : ℝ) / ε /
    (2 * |t| / ε)) / L)| = |deriv Real.smoothTransition a| / (|t| * L)
  have halg : (2 * (SignType.sign t : ℝ) / ε / (2 * |t| / ε)) / L =
      (SignType.sign t : ℝ) / (|t| * L) := by field_simp
  rw [halg, zero_sub, abs_neg, abs_mul, abs_div,
    abs_mul, abs_abs, abs_of_pos hL]
  have hsign : |(SignType.sign t : ℝ)| = 1 := by
    rcases ht.lt_or_gt with hn | hp
    · simp [hn]
    · simp [hp]
  rw [hsign]
  ring

/-- A single positive constant controls the derivatives for every cutoff scale.
This is the exact denominator in (2.2), including the inner regularisation by `ε`. -/
theorem exists_logarithmicCutoff_deriv_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ t : ℝ,
      |deriv (logarithmicCutoff ε) t| ≤ C / (max |t| ε * |Real.log ε|) := by
  obtain ⟨M, hM, hMb⟩ := exists_smoothTransition_deriv_bound
  refine ⟨4 * M, by positivity, fun ε hε hε1 t => ?_⟩
  have hlog : 0 < |Real.log ε| := by
    exact abs_pos.mpr (Real.log_neg hε hε1).ne
  have hmax : 0 < max |t| ε := lt_of_lt_of_le hε (le_max_right _ _)
  by_cases ht : |t| < ε / 2
  · have hd : deriv (logarithmicCutoff ε) t = 0 :=
      ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq
        (logarithmicCutoff_eventually_one hε hε1 ht)).deriv
    rw [hd, abs_zero]
    positivity
  · have htle : ε / 2 ≤ |t| := le_of_not_gt ht
    have htp : 0 < |t| := lt_of_lt_of_le (half_pos hε) htle
    rw [logarithmicCutoff_deriv_abs hε hε1 (abs_pos.mp htp)]
    apply (div_le_div_of_nonneg_right (hMb _) (by positivity :
      0 ≤ |t| * (|Real.log ε| / 2))).trans
    apply (div_le_div_iff₀ (by positivity : 0 < |t| * (|Real.log ε| / 2))
      (mul_pos hmax hlog)).mpr
    have hmaxle : max |t| ε ≤ 2 * |t| := max_le (by linarith) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right hmaxle (mul_nonneg hM.le hlog.le)]

/-- Assiotis–Suzuki, Lemma 2.1, (2.1)–(2.2), with one positive constant
uniform over all `0 < ε < 1/4`. -/
theorem exists_logarithmicCutoff :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε < 1 / 4 →
      ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ HasCompactSupport h ∧
        (∀ t : ℝ, h (-t) = h t) ∧
        (∀ t : ℝ, 0 ≤ h t ∧ h t ≤ 1) ∧
        (∀ t : ℝ, |t| ≤ ε / 2 → h t = 1) ∧
        tsupport h ⊆ {t : ℝ | |t| < Real.sqrt ε} ∧
        (∀ t : ℝ, |deriv h t| ≤ C / (max |t| ε * |Real.log ε|)) := by
  obtain ⟨C, hC, hCb⟩ := exists_logarithmicCutoff_deriv_bound
  refine ⟨C, hC, fun ε hε hε4 => ?_⟩
  have hε1 : ε < 1 := by linarith
  exact ⟨logarithmicCutoff ε, logarithmicCutoff_contDiff hε hε1,
    logarithmicCutoff_hasCompactSupport hε hε1, logarithmicCutoff_even ε,
    logarithmicCutoff_mem_Icc ε, fun _ => logarithmicCutoff_eq_one hε hε1,
    logarithmicCutoff_tsupport_subset hε hε1, hCb ε hε hε1⟩

end
end CollisionNoncollision
