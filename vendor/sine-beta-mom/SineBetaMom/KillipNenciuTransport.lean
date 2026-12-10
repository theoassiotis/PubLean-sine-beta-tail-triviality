module

public import SineBetaMom.VerblunskyReversal
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ComplexConjugate

namespace SineBetaMom

private theorem unitPoint_star (θ : ℝ) : star (unitPoint θ) = unitPoint (-θ) := by
  change (starRingEnd ℂ) (Complex.exp (Complex.I * (θ:ℂ))) = Complex.exp (Complex.I * ((-θ:ℝ):ℂ))
  rw [← Complex.exp_conj]
  simp [Complex.conj_I, mul_neg, neg_mul]

theorem measurePreserving_neg_uniformAngle :
    MeasurePreserving (fun x : ℝ => -x) uniformAngle uniformAngle := by
  have hM : Measurable (fun x : ℝ => -x) := measurable_id.neg
  have hVol : MeasurePreserving (fun x : ℝ => -x) volume volume := volume.measurePreserving_neg
  have hPre : (fun x : ℝ => -x) ⁻¹' Ioc (-Real.pi) Real.pi = angleInterval := by
    ext x
    simp only [mem_preimage, mem_Ioc, angleInterval, mem_Ico]
    constructor <;> intro hx <;> exact ⟨by linarith [hx.1,hx.2], by linarith [hx.1,hx.2]⟩
  have h : MeasurePreserving (fun x : ℝ => -x) angleVolume angleVolume := by
    refine ⟨hM, ?_⟩
    unfold angleVolume
    rw [← hPre, ← Measure.restrict_map hM measurableSet_Ioc, hVol.map_eq, hPre]
    exact Measure.restrict_congr_set Ico_ae_eq_Ioc.symm
  exact h.smul_measure _

theorem measurePreserving_star_verblunskyLaw (β : ℝ) (hβ : 0 < β) (j : ℕ) :
    MeasurePreserving (star : ℂ → ℂ) (verblunskyLaw β j) (verblunskyLaw β j) := by
  let P := (betaMeasure 1 (β*((j:ℝ)+1)/2)).prod uniformAngle
  let F (x : ℝ × ℝ) := (Real.sqrt x.1:ℂ)*unitPoint x.2
  let G (x : ℝ × ℝ) := (x.1,-x.2)
  let : IsProbabilityMeasure (betaMeasure 1 (β*((j:ℝ)+1)/2)) :=
    isProbabilityMeasureBeta zero_lt_one (by positivity)
  have hG : MeasurePreserving G P P :=
    (MeasurePreserving.id _).prod measurePreserving_neg_uniformAngle
  have hF : Measurable F := by unfold F unitPoint; fun_prop
  have hS : Measurable (star : ℂ → ℂ) := continuous_star.measurable
  refine ⟨hS, ?_⟩
  change (P.map F).map star = P.map F
  have hEq : star ∘ F = F ∘ G := by
    funext x
    simp only [F, G, Function.comp_apply, star_mul, unitPoint_star,
      show star ((Real.sqrt x.1:ℝ):ℂ) = ((Real.sqrt x.1:ℝ):ℂ) from Complex.conj_ofReal _]
    ring
  rw [Measure.map_map hS hF, hEq, ← Measure.map_map hF hG.measurable, hG.map_eq]

private theorem measurePreserving_adjoint_verblunskyLaw (β : ℝ) (hβ : 0 < β) (j : ℕ)
    {η : ℂ} (hη : ‖η‖ = 1) :
    MeasurePreserving (fun a => -η*star a) (verblunskyLaw β j) (verblunskyLaw β j) := by
  have hU : unitPoint (-η).arg = -η := by
    have h := Complex.norm_mul_exp_arg_mul_I (-η)
    rw [norm_neg, hη, Complex.ofReal_one, one_mul, mul_comm] at h
    exact h
  have hR : MeasurePreserving (fun a => a*unitPoint (-η).arg)
      (verblunskyLaw β j) (verblunskyLaw β j) :=
    ⟨measurable_id.mul_const _, verblunskyLaw_map_mul_unitPoint β hβ j _⟩
  have h := hR.comp (measurePreserving_star_verblunskyLaw β hβ j)
  simpa only [Function.comp_def, hU, mul_comm] using h

private theorem measurePreserving_adjoint_sequence (β : ℝ) (hβ : 0 < β) {η : ℂ}
    (hη : ‖η‖ = 1) :
    MeasurePreserving (fun α j => -η*star (α j)) (verblunskySequence β hβ) (verblunskySequence β hβ) := by
  have h (j : ℕ) := measurePreserving_adjoint_verblunskyLaw β hβ j hη
  let (j : ℕ) := verblunskyLaw_isProbabilityMeasure hβ j
  refine ⟨Measurable.of_eval fun j => (h j).measurable.comp (measurable_pi_apply j), ?_⟩
  unfold verblunskySequence
  rw [Measure.infinitePi_map_pi (verblunskyLaw β) (f := fun _ a => -η*star a)
    (fun j => (h j).measurable)]
  simp_rw [(h _).map_eq]

/-- The terminal-dependent conjugation and rotation in KN Proposition B.2
preserve the full coefficient law, including the independent terminal. -/
theorem measurePreserving_adjoint_szegoLaw (β : ℝ) (hβ : 0 < β) :
    MeasurePreserving
      (fun s : (ℕ → ℂ) × ℂ => (fun j => -s.2*star (s.1 j),s.2))
      (szegoLaw β hβ) (szegoLaw β hβ) := by
  let F (s : (ℕ → ℂ) × ℂ) := (fun j => -s.2*star (s.1 j),s.2)
  have hF : Measurable F := by
    apply Measurable.prodMk _ measurable_snd
    exact Measurable.of_eval fun j => measurable_snd.neg.mul
      (continuous_star.measurable.comp ((measurable_pi_apply j).comp measurable_fst))
  have hU : ∀ᵐ η ∂uniformUnitPoint, ‖η‖ = 1 := by
    unfold uniformUnitPoint
    rw [ae_map_iff continuous_unitPoint.measurable.aemeasurable
      (measurableSet_eq_fun continuous_norm.measurable measurable_const)]
    exact Filter.Eventually.of_forall norm_unitPoint
  refine ⟨hF, ?_⟩
  ext A hA
  unfold szegoLaw
  rw [Measure.map_apply hF hA, Measure.prod_apply_symm (hF hA), Measure.prod_apply_symm hA]
  apply lintegral_congr_ae
  filter_upwards [hU] with η hη
  have hAdj := measurePreserving_adjoint_sequence β hβ hη
  have h := Measure.map_apply (μ := verblunskySequence β hβ) hAdj.measurable
    (measurable_prodMk_right (y := η) hA)
  rw [hAdj.map_eq] at h
  exact h.symm

theorem szegoPair_eq_of_prefix {α γ : ℕ → ℂ} (z : ℂ) {n : ℕ}
    (h : ∀ j < n, α j = γ j) : szegoPair α z n = szegoPair γ z n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h' := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
    simp only [szegoPair, h', h n (Nat.lt_succ_self _)]

/-- The monic form in KN Theorem 1, where the disk coefficient at index j
has squared radius Beta(1, β(N−j−1)/2), before coefficient reversal. -/
def KillipNenciuMonicFiniteEvaluations : Prop :=
  ∀ (β : ℝ) (hβ : 0 < β) (N : ℕ), 0 < N → ∀ (m : ℕ) (x : Fin m → ℝ),
    IdentDistrib (fun θ : Angles N => fun i => ∏ j, (unitPoint (x i)-unitPoint (θ j)))
      (fun s : (ℕ → ℂ) × ℂ => fun i =>
        szegoPhi (fun j => if j < N-1 then s.1 (N-2-j) else s.2) N (unitPoint (x i)))
      (circularLaw β N) (szegoLaw β hβ)

private theorem reverse_monicCharacteristic {N : ℕ} (θ : Angles N) {z : ℂ} (hz : ‖z‖ = 1) :
    z^N*star (∏ j, (z-unitPoint (θ j))) = characteristic θ z := by
  have hZ : z*star z = 1 := by simpa [hz] using Complex.mul_conj' z
  have hPow : z^N = ∏ _ : Fin N, z := by simp
  rw [hPow, star_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  rw [star_sub, unitPoint_star, mul_sub, hZ]

/-- Passage from KN's decreasing-rank monic recurrence to the increasing-rank
reversed terminal polynomial used in §3. -/
theorem killipNenciuFiniteEvaluations_of_monic (hKN : KillipNenciuMonicFiniteEvaluations) :
    KillipNenciuFiniteEvaluations := by
  intro β hβ N hN m x
  let F (y : Fin m → ℂ) (i : Fin m) := (unitPoint (x i))^N * star (y i)
  have hF : Measurable F := by
    apply Measurable.of_eval
    intro i
    exact (continuous_star.measurable.comp (measurable_pi_apply i :
      Measurable (fun f : Fin m → ℂ => f i))).const_mul _
  have hD := (hKN β hβ N hN m x).comp hF
  let A (s : (ℕ → ℂ) × ℂ) := (fun j => -s.2*star (s.1 j),s.2)
  let G (s : (ℕ → ℂ) × ℂ) (i : Fin m) :=
    paraorthogonal s.1 (N-1) s.2 (unitPoint (x i))
  have hG : Measurable G := by
    apply Measurable.of_eval
    intro i
    unfold G paraorthogonal
    have h := (measurable_szegoPair_past (N-1) (unitPoint (x i))).mono (verblunskyPast_le _) le_rfl
    exact (h.snd.comp measurable_fst).sub ((measurable_snd.const_mul _).mul (h.fst.comp measurable_fst))
  have hA := measurePreserving_adjoint_szegoLaw β hβ
  have hAG : IdentDistrib (G ∘ A) G (szegoLaw β hβ) (szegoLaw β hβ) :=
    ⟨(hG.comp hA.measurable).aemeasurable, hG.aemeasurable, by
      rw [← Measure.map_map hG hA.measurable, hA.map_eq]⟩
  have hL : F ∘ (fun θ : Angles N => fun i => ∏ j, (unitPoint (x i)-unitPoint (θ j))) =
      fun θ i => characteristic θ (unitPoint (x i)) := by
    funext θ i
    exact reverse_monicCharacteristic θ (norm_unitPoint (x i))
  have hR : F ∘ (fun s : (ℕ → ℂ) × ℂ => fun i =>
      szegoPhi (fun j => if j < N-1 then s.1 (N-2-j) else s.2) N (unitPoint (x i)))
      =ᵐ[szegoLaw β hβ] G ∘ A := by
    filter_upwards [ae_szegoLaw_terminal_norm β hβ] with s hs
    funext i
    let γ (j : ℕ) := if j < N-1 then s.1 (N-2-j) else s.2
    let z := unitPoint (x i)
    have hz : ‖z‖ = 1 := norm_unitPoint (x i)
    have hZ : z*star z = 1 := by simpa [hz] using Complex.mul_conj' z
    have hRec : z^N*star (szegoPhi γ N z) = szegoRev γ N z := by
      rw [szegoPhi_eq_reversal_on_circle γ hz, star_mul, star_star, star_pow]
      calc
        _ = z^N*(star z)^N*szegoRev γ N z := by ring
        _ = _ := by rw [← mul_pow, hZ, one_pow, one_mul]
    have hγ : γ (N-1) = s.2 := by simp [γ]
    have hPref : szegoPair γ z (N-1) = szegoPair (fun j => s.1 (N-2-j)) z (N-1) :=
      szegoPair_eq_of_prefix z (fun j hj => ite_eq_left hj)
    change z^N*star (szegoPhi γ N z) = paraorthogonal (fun j => -s.2*star (s.1 j)) (N-1) s.2 z
    rw [hRec]
    have hRev : szegoRev γ N z = paraorthogonal (fun j => s.1 (N-2-j)) (N-1) s.2 z := by
      nth_rw 1 [show N=(N-1)+1 by omega]
      rw [szegoRev_succ, hγ]
      unfold paraorthogonal
      rw [show szegoRev γ (N-1) z = szegoRev (fun j => s.1 (N-2-j)) (N-1) z from congrArg Prod.snd hPref,
        show szegoPhi γ (N-1) z = szegoPhi (fun j => s.1 (N-2-j)) (N-1) z from congrArg Prod.fst hPref]
    rw [hRev]
    conv_rhs => rw [paraorthogonal_reverse_coefficients _ _ hs]
    congr 1
    funext j
    rw [show (N-1)-1-j=N-2-j by omega, star_mul, star_star, star_neg]
    have hU : s.2*star s.2 = 1 := by simpa [hs] using Complex.mul_conj' s.2
    linear_combination -(s.1 (N-2-j))*hU
  rw [hL] at hD
  exact hD.trans ((IdentDistrib.of_ae_eq hD.aemeasurable_snd hR).trans hAG)

end SineBetaMom

end
