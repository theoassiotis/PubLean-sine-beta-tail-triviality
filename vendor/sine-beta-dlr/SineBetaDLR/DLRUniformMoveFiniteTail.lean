module

public import SineBetaDLR.DLRUniformMove

/-! A uniform bound for the difference of two finite symmetric line cutoffs. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaDLR

noncomputable section

/-- The two sides and the symmetric Lebesgue background control the entire
line tail. The estimates do not use any information past the outer cutoff. -/
def dlrFiniteLineTailEnvelope (A B : ℝ) (p N : ℕ) (γ : Configuration) : ℝ :=
  let S := (p : ℝ)/2-A
  let T := (N : ℝ)/2-A
  B * (dlrFarSideCutoffTailError .left A S T γ + dlrFarSideCutoffTailError .right A S T γ) +
    8*B^2/((p : ℝ)/2)

theorem dlrFiniteLineTailEnvelope_nonneg (A : ℝ) {B : ℝ} (hB : 0 ≤ B)
    (p N : ℕ) (γ : Configuration) : 0 ≤ dlrFiniteLineTailEnvelope A B p N γ := by
  unfold dlrFiniteLineTailEnvelope
  positivity [dlrFarSideCutoffTailError_nonneg .left A ((p : ℝ)/2-A) ((N : ℝ)/2-A) γ,
    dlrFarSideCutoffTailError_nonneg .right A ((p : ℝ)/2-A) ((N : ℝ)/2-A) γ]

theorem measurable_dlrFiniteLineTailEnvelope (A B : ℝ) (p N : ℕ) :
    Measurable (dlrFiniteLineTailEnvelope A B p N) :=
  (((measurable_dlrFarSideCutoffTailError .left A _ _).add
    (measurable_dlrFarSideCutoffTailError .right A _ _)).const_mul B).add_const _

/-- The literal cutoff of rank `N` and the fixed cutoff of rank `p` differ
by at most the common envelope for every row in the observation window. -/
theorem abs_dlrAnchoredCutoffRow_sub_finite_le {A B : ℝ} (hB : 0 < B) (hA : B+1 ≤ A)
    {p N : ℕ} (hpA : A ≤ (p : ℝ)/2) (hpB : 2*B ≤ (p : ℝ)/2) (hpN : p ≤ N)
    {Λ : Window} (hΛ : Λ.carrier ⊆ Icc (-B) B) {γ : Configuration}
    (hNegAtom : γ.measure {-A} = 0) (hPosAtom : γ.measure {A} = 0)
    {x : ℝ} (hx : x ∈ Λ.carrier) :
    |dlrAnchoredCutoffRow Λ γ N x - dlrAnchoredCutoffRow Λ γ p x| ≤
      dlrFiniteLineTailEnvelope A B p N γ := by
  let Rp := (p : ℝ)/2
  let RN := (N : ℝ)/2
  let S := Rp-A
  let T := RN-A
  let L := fun u => dlrFarCenteredRow .left A γ u x
  let R := fun u => dlrFarCenteredRow .right A γ u x
  let C := fun r => cutoffBackground r x - cutoffBackground r 0
  have hA₀ : 0 < A := by linarith
  have hΛ' : Λ.carrier ⊆ Ioo (-A) A := fun x hx =>
    ⟨by linarith [(hΛ hx).1], by linarith [(hΛ hx).2]⟩
  have hRpRN : Rp ≤ RN := by
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hpN) (by norm_num)
  have hS : 0 ≤ S := sub_nonneg.mpr hpA
  have hST : S ≤ T := sub_le_sub_right hRpRN A
  have hL : |L T - L S| ≤ B * dlrFarSideCutoffTailError .left A S T γ :=
    abs_dlrFarCenteredRow_sub_finite_le .left γ hB.le hA hS hST (abs_le.mpr (hΛ hx))
  have hR : |R T - R S| ≤ B * dlrFarSideCutoffTailError .right A S T γ :=
    abs_dlrFarCenteredRow_sub_finite_le .right γ hB.le hA hS hST (abs_le.mpr (hΛ hx))
  have hC (r : ℝ) (hr : Rp ≤ r) : |C r| ≤ (4*B/Rp)*B := by
    refine (cutoffBackground_centered_bound_symmetric hB (hpB.trans hr) (hΛ hx)).trans ?_
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by positivity) (by dsimp [Rp]; linarith) hr) hB.le
  have hDiff : dlrAnchoredCutoffRow Λ γ N x - dlrAnchoredCutoffRow Λ γ p x =
      (L T-L S) + (R T-R S) + (C RN-C Rp) := by
    rw [dlrAnchoredCutoffRow_eq_split hA₀ hΛ' (hpA.trans hRpRN) hNegAtom hPosAtom,
      dlrAnchoredCutoffRow_eq_split hA₀ hΛ' hpA hNegAtom hPosAtom]
    dsimp [L,R,C,Rp,RN,S,T]
    ring
  rw [hDiff]
  calc
    _ ≤ |(L T-L S) + (R T-R S)| + |C RN-C Rp| := abs_add_le _ _
    _ ≤ (|L T-L S| + |R T-R S|) + (|C RN| + |C Rp|) :=
      add_le_add (abs_add_le _ _) (abs_sub _ _)
    _ ≤ (B * dlrFarSideCutoffTailError .left A S T γ + B * dlrFarSideCutoffTailError .right A S T γ) +
        ((4*B/Rp)*B + (4*B/Rp)*B) :=
      add_le_add (add_le_add hL hR) (add_le_add (hC _ hRpRN) (hC _ le_rfl))
    _ = _ := by dsimp [dlrFiniteLineTailEnvelope, S, T, Rp, RN]; ring

end

end SineBetaDLR

end
