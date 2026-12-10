module

public import SineBetaMom.SecularGenusOne
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology

namespace SineBetaMom

/-- Jensen's formula gives a linear bound on the number of distinct real
zeros of a normalized entire function with the stated exponential bound. -/
theorem finite_real_zero_count_le {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h₀ : f 0 = 1)
    {Δ R : ℝ} (hΔ : 1 < Δ) (hR : 0 < R) (hGrow : ∀ z, ‖f z‖ ≤ Δ ^ (1 + ‖z‖))
    (T : Finset ℝ) (hT : ∀ x ∈ T, |x| ≤ R ∧ f (x : ℂ) = 0) :
    (T.card : ℝ) ≤ (1 + 2 * R) * Real.log Δ / Real.log 2 := by
  classical
  let U := closedBall (0 : ℂ) R
  let D := MeromorphicOn.divisor f U
  let e : ℝ ↪ ℂ := ⟨Complex.ofReal, Complex.ofReal_injective⟩
  let F := T.map e
  have hF (z : ℂ) (hz : z ∈ F) : z ∈ U ∧ f z = 0 := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hz
    have h := hT x hx
    refine ⟨?_, h.2⟩
    change ((x : ℝ) : ℂ) ∈ closedBall (0 : ℂ) R
    rw [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    exact h.1
  have A : AnalyticOnNhd ℂ f U := fun z _ => hf.analyticAt z
  have hM := A.meromorphicOn
  have h₀U : (0 : ℂ) ∈ U := mem_closedBall_self hR.le
  have h₀Ord : meromorphicOrderAt f 0 = 0 :=
    (A 0 h₀U).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr (by simp [h₀])
  have hD₀ (z : ℂ) : 0 ≤ D z := MeromorphicOn.AnalyticOnNhd.divisor_nonneg A z
  have hD (z : ℂ) (hz : z ∈ F) : 1 ≤ D z := by
    have hz' := hF z hz
    have hOrder := hM.meromorphicOrderAt_ne_top_of_isPreconnected
      (convex_closedBall (0 : ℂ) R).isPreconnected h₀U hz'.1 (by simp [h₀Ord])
    have hEq : (D z : WithTop ℤ) = meromorphicOrderAt f z := by
      change ((MeromorphicOn.divisor f U z : ℤ) : WithTop ℤ) = _
      rw [hM.divisor_apply hz'.1, WithTop.coe_untop₀_of_ne_top hOrder]
    have hNe : D z ≠ 0 := by
      intro h
      have hZ : meromorphicOrderAt f z = 0 := by simpa only [h, WithTop.coe_zero] using hEq.symm
      exact ((A z hz'.1).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mp hZ) hz'.2
    have hn := hD₀ z
    omega
  have hFin : D.support.Finite := D.finiteSupport (isCompact_closedBall _ _)
  have hSub : F ⊆ hFin.toFinset := by
    intro z hz
    exact hFin.mem_toFinset.mpr (ne_of_gt (zero_lt_one.trans_le (hD z hz)))
  have hCount : (T.card : ℤ) ≤ ∑ᶠ z, D z := by
    rw [finsum_eq_sum _ hFin]
    calc
      (T.card : ℤ) = ∑ _ ∈ F, (1 : ℤ) := by simp [F]
      _ ≤ ∑ z ∈ F, D z := Finset.sum_le_sum hD
      _ ≤ ∑ z ∈ hFin.toFinset, D z :=
        Finset.sum_le_sum_of_subset_of_nonneg hSub fun z _ _ => hD₀ z
  have hUpper : 0 < 2 * R := mul_pos zero_lt_two hR
  have hBig : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) |2 * R|) := fun z _ => hf.analyticAt z
  have hSphere (z : ℂ) (hz : z ∈ sphere (0 : ℂ) |2 * R|) :
      ‖f z‖ ≤ Δ ^ (1 + 2 * R) := by
    have hn : ‖z‖ = 2 * R := by simpa only [mem_sphere, dist_zero_right, abs_of_pos hUpper] using hz
    simpa only [hn] using hGrow z
  have hJ := AnalyticOnNhd.sum_divisor_le (r := R) (R := 2 * R)
    (abs_pos.mpr hR.ne') (by rw [abs_of_pos hR, abs_of_pos hUpper]; linarith)
    (Real.one_le_rpow hΔ.le (by positivity : 0 ≤ 1 + 2 * R)) hBig (by simp [h₀]) hSphere
  rw [abs_of_pos hR, h₀, norm_one, div_one, Real.log_rpow (zero_lt_one.trans hΔ),
    show 2 * R / R = 2 by field_simp] at hJ
  exact (show (T.card : ℝ) ≤ (((∑ᶠ z, D z) : ℤ) : ℝ) by exact_mod_cast hCount).trans hJ

private theorem exists_abs_lt_two_pow (x : ℝ) : ∃ n : ℕ, |x| < (2 : ℝ) ^ n :=
  ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (2 : ℝ))).eventually
    (eventually_gt_atTop |x|)).exists

private noncomputable def dyadicLevel (x : ℝ) : ℕ :=
  Nat.find (exists_abs_lt_two_pow x)

private theorem lt_two_pow_dyadicLevel (x : ℝ) : |x| < (2 : ℝ) ^ dyadicLevel x :=
  Nat.find_spec (exists_abs_lt_two_pow x)

private theorem two_pow_le_of_level_succ {x : ℝ} {n : ℕ} (h : dyadicLevel x = n + 1) :
    (2 : ℝ) ^ n ≤ |x| := by
  have hn : n < Nat.find (exists_abs_lt_two_pow x) := by
    change n < dyadicLevel x
    omega
  exact le_of_not_gt (Nat.find_min (exists_abs_lt_two_pow x) hn)

/-- The linear count bound gives square-summability of reciprocal real zeros
by dyadic shells. The near-origin shell is finite by local finiteness. -/
theorem summable_reciprocalSquare_of_exponential_bound {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (h₀ : f 0 = 1) (hGrow : CartwrightExponentialBound f) {points : Set ℝ}
    (hLocal : ∀ R : ℝ, (points ∩ Icc (-R) R).Finite)
    (hZeros : ∀ x ∈ points, f (x : ℂ) = 0) :
    Summable (fun x : points => ((x : ℝ)⁻¹) ^ 2) := by
  classical
  obtain ⟨Δ, hΔ, hGrowth⟩ := hGrow
  let S (n : ℕ) : Set points := {x | dyadicLevel (x : ℝ) = n}
  have hFin (n : ℕ) : (S n).Finite := by
    have hW := (hLocal ((2 : ℝ) ^ n)).preimage
      (Subtype.val_injective (p := (· ∈ points))).injOn
    refine hW.subset fun x hx => ⟨x.2, abs_le.mp ?_⟩
    have h := lt_two_pow_dyadicLevel (x : ℝ)
    change dyadicLevel (x : ℝ) = n at hx
    rw [hx] at h
    exact h.le
  let (n : ℕ) : Fintype (S n) := (hFin n).fintype
  have hPart (x : points) : ∃! n, x ∈ S n :=
    ⟨dyadicLevel (x : ℝ), rfl, fun _ h => h.symm⟩
  refine (summable_partition (fun x : points => sq_nonneg ((x : ℝ)⁻¹)) hPart).mpr
    ⟨fun _ => Summable.of_finite, ?_⟩
  let C := Real.log Δ / Real.log 2
  have hC : 0 ≤ C := div_nonneg (Real.log_nonneg hΔ.le) (Real.log_nonneg one_le_two)
  have hCard (n : ℕ) : (Fintype.card (S n) : ℝ) ≤ (1 + 2 * (2 : ℝ) ^ n) * C := by
    let e : S n ↪ ℝ := ⟨fun x => (x.1 : ℝ), fun _ _ h => Subtype.ext (Subtype.ext h)⟩
    let F := (Finset.univ : Finset (S n)).map e
    have hF (x : ℝ) (hx : x ∈ F) : |x| ≤ (2 : ℝ) ^ n ∧ f (x : ℂ) = 0 := by
      obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp hx
      have h := lt_two_pow_dyadicLevel (t.1 : ℝ)
      have hL : dyadicLevel (t.1 : ℝ) = n := t.2
      rw [hL] at h
      exact ⟨h.le, hZeros (t.1 : ℝ) t.1.2⟩
    have h := finite_real_zero_count_le hf h₀ hΔ (pow_pos zero_lt_two n) hGrowth F hF
    simpa only [F, Finset.card_map, Finset.card_univ, C, mul_div_assoc] using h
  apply (summable_nat_add_iff 1).mp
  refine (summable_geometric_two.mul_left (5 * C)).of_nonneg_of_le
    (fun _ => tsum_nonneg fun _ => sq_nonneg _) ?_
  intro n
  let a := (2 : ℝ) ^ n
  have ha : 0 < a := pow_pos zero_lt_two n
  have ha₁ : 1 ≤ a := one_le_pow₀ one_le_two
  have hCard' : (Fintype.card (S (n + 1)) : ℝ) ≤ 5 * a * C := by
    refine (hCard (n + 1)).trans ?_
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right (by change 1 + 2 * (a * 2) ≤ 5 * a; linarith) hC
  have hBound (x : S (n + 1)) : (((x.1 : ℝ)⁻¹) ^ 2) ≤ a⁻¹ ^ 2 := by
    have hL : a ≤ |(x.1 : ℝ)| := two_pow_le_of_level_succ x.2
    rw [← sq_abs, abs_inv]
    exact pow_le_pow_left₀ (inv_nonneg.mpr (abs_nonneg _))
      ((inv_le_inv₀ (ha.trans_le hL) ha).mpr hL) 2
  rw [tsum_fintype]
  calc
    _ ≤ ∑ _ : S (n + 1), a⁻¹ ^ 2 := Finset.sum_le_sum fun x _ => hBound x
    _ = (Fintype.card (S (n + 1)) : ℝ) * a⁻¹ ^ 2 := by simp
    _ ≤ (5 * a * C) * a⁻¹ ^ 2 := mul_le_mul_of_nonneg_right hCard' (sq_nonneg _)
    _ = (5 * C) * (1 / 2 : ℝ) ^ n := by
      have hA : (1 / 2 : ℝ) ^ n = a⁻¹ := by simp only [a, one_div, inv_pow]
      rw [hA]
      field_simp

/-- The reference secular input with the pointwise regularized determinant.
The sharp estimate and the Cartwright growth theorem supply reciprocal-square
summability in the adapter below. -/
def LiValkoPointwiseSecularReference : Prop :=
  ∀ β δ : ℝ, 0 < β → 0 < δ →
    ∃ (Q : PhaseModel) (ξ : Q.Sample → ℂ → ℂ),
      IsPhaseModel Q β δ ∧ Nonempty (JacobiSecularCoupling β δ Q ξ) ∧
        (∀ᵐ ω ∂Q.law, ∃ γ : ℝ, ∀ z, ξ ω z = Complex.exp (-(γ : ℂ) * z) *
          ∏' x : phasePoints Q ω, genusOneFactor (x : ℝ) z)

theorem liValkoPointwiseDeterminantReference_of_sharp
    (hRef : LiValkoPointwiseSecularReference) (hsharp : theorem2_11) :
    LiValkoPointwiseDeterminantReference := by
  intro β δ hβ hδ
  obtain ⟨Q, ξ, hQ, ⟨C⟩, hDet⟩ := hRef β δ hβ hδ
  have hCart := proposition2_10_of_coupling C hQ hsharp hβ hδ
  refine ⟨Q, ξ, hQ, ⟨C⟩, ?_⟩
  rcases hQ with ⟨_, _, _, _, _, _, _, hLocal⟩
  filter_upwards [hCart, secular_at_zero_ae C, C.zeros, hLocal, hDet] with ω hC h₀ hZeros hL hDetω
  refine ⟨summable_reciprocalSquare_of_exponential_bound hC.1 h₀ hC.2.1 hL.2 ?_, hDetω⟩
  intro x hx
  have h : (x : ℂ) ∈ Complex.ofReal '' phasePoints Q ω := ⟨x, hx, rfl⟩
  rw [← hZeros] at h
  exact h

/-- Pointwise reference determinant input suffices for the arbitrary-realization
coupling after Cartwright growth, product identification, and law transport. -/
theorem jacobiZetaCouplingExistence_of_liValkoPointwiseSecularReference
    (hRef : LiValkoPointwiseSecularReference) (hLevin : RealZeroCartwrightFactorization)
    (hUnique : phaseCountLawUnique) (hsharp : theorem2_11) : jacobiZetaCouplingExistence :=
  jacobiZetaCouplingExistence_of_liValkoPointwiseDeterminantReference
    (liValkoPointwiseDeterminantReference_of_sharp hRef hsharp) hLevin hUnique hsharp

end SineBetaMom

end
