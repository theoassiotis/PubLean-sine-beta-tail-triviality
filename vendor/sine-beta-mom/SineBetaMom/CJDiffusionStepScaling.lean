module

public import SineBetaMom.CJDiffusionStepAsymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section

open Filter
open scoped Topology

namespace SineBetaMom

/-- Convert the large-shape moment asymptotic into the uniform moment
asymptotic on every compact initial time interval of the finite walk. -/
theorem cjDiffusionStep_uniform_rescaling {f : ℝ → ℝ} {L β T : ℝ}
    (hβ : 0 < β) (hT : T < 1) (hf : Tendsto (fun s : ℝ => s*f s) atTop (𝓝 L)) :
    ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ j : ℕ, j+1 < N → (j:ℝ)/(N:ℝ) ≤ T →
      |(N:ℝ)*f (β/2*((N-j-1:ℕ):ℝ)) - (2*L/β)/(1-(j:ℝ)/(N:ℝ))| < ε := by
  intro ε hε
  let d := 1-T
  let C := 4/(β*d)
  let B := 4/(β*d^2)
  have hd : 0 < d := sub_pos.mpr hT
  have hC : 0 < C := by dsimp [C]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hA : ∀ᶠ s : ℝ in atTop, |s*f s-L| < ε/(2*C) := by
    rw [Metric.tendsto_nhds] at hf
    simpa only [Real.dist_eq] using hf (ε/(2*C)) (by positivity)
  obtain ⟨M,hM⟩ := eventually_atTop.mp hA
  obtain ⟨N₀,hN₀⟩ := exists_nat_gt (max (2/d) (max (4*M/(β*d)) (2*(|L| * B)/ε)))
  refine ⟨N₀,fun N hN j hj hJ => ?_⟩
  let n : ℝ := N
  let r := 1-(j:ℝ)/n
  let s := β/2*((N-j-1:ℕ):ℝ)
  have hn : 0 < n := Nat.cast_pos.mpr (by omega : 0 < N)
  have hMax : max (2/d) (max (4*M/(β*d)) (2*(|L| * B)/ε)) < n :=
    hN₀.trans_le (Nat.cast_le.mpr hN)
  have hnd : 2/d < n := (le_max_left _ _).trans_lt hMax
  have hnm : 4*M/(β*d) < n := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hMax
  have hnε : 2*(|L| * B)/ε < n := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hMax
  have hdr : d ≤ r := sub_le_sub_left hJ 1
  have hr : 0 < r := hd.trans_le hdr
  have hInv : n⁻¹ ≤ d/2 := by
    rw [inv_eq_one_div, div_le_iff₀ hn]
    have h := (div_lt_iff₀ hd).mp hnd
    nlinarith
  have hr' : 0 < r-n⁻¹ := by linarith
  have hr'ge : d/2 ≤ r-n⁻¹ := by linarith
  have hShape : s = (β/2)*n*(r-n⁻¹) := by
    dsimp [s,r,n]
    rw [Nat.cast_sub (by omega : 1 ≤ N-j), Nat.cast_sub (by omega : j ≤ N), Nat.cast_one]
    field_simp [show (N:ℝ) ≠ 0 from hn.ne']
  have hs : 0 < s := by rw [hShape]; positivity
  have hsMin : β*d*n/4 ≤ s := by
    rw [hShape]
    have h := mul_le_mul_of_nonneg_left hr'ge (by positivity : 0 ≤ (β/2)*n)
    calc
      β*d*n/4 = ((β/2)*n)*(d/2) := by ring
      _ ≤ (β/2)*n*(r-n⁻¹) := h
  have hsM : M ≤ s := by
    have h := (div_lt_iff₀ (mul_pos hβ hd)).mp hnm
    have he : M ≤ β*d*n/4 := by linarith only [h]
    exact he.trans hsMin
  have hScale : n/s = (2/β)/(r-n⁻¹) := by
    rw [hShape]
    field_simp [hβ.ne', hn.ne', hr'.ne']
    <;> ring
  have hNc : n/s ≤ C := by
    rw [hScale]
    unfold C
    have h := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2/β) (by positivity : 0 < d/2) hr'ge
    convert h using 1
    field_simp [hβ.ne',hd.ne']
    <;> ring
  have hDiff : n/s-(2/β)/r = (2/β)*n⁻¹/((r-n⁻¹)*r) := by
    rw [hScale]
    let t := r-n⁻¹
    have ht : 0 < t := hr'
    change (2/β)/t-(2/β)/r = (2/β)*n⁻¹/(t*r)
    rw [show n⁻¹ = r-t by dsimp [t]; ring]
    field_simp [hβ.ne',hr.ne',ht.ne']
  have hDiffBound : |n/s-(2/β)/r| ≤ B/n := by
    rw [hDiff, abs_of_nonneg (by positivity)]
    have hDen : d^2/2 ≤ (r-n⁻¹)*r := by
      have h := mul_le_mul hr'ge hdr hd.le hr'.le
      convert h using 1
      ring
    calc
      _ ≤ (2/β)*n⁻¹/(d^2/2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hDen
      _ = B/n := by
        dsimp [B]
        field_simp [hβ.ne',hd.ne',hn.ne']
        <;> ring
  have hSmall : |s*f s-L| < ε/(2*C) := hM s hsM
  have hScaleSmall : (n/s)*|s*f s-L| < ε/2 := by
    have ht := mul_lt_mul_of_pos_left hSmall (div_pos hn hs)
    have hb := mul_le_mul_of_nonneg_right hNc (by positivity : 0 ≤ ε/(2*C))
    have he : C*(ε/(2*C)) = ε/2 := by field_simp [hC.ne']
    exact ht.trans_le (hb.trans_eq he)
  have hLimitSmall : |L| *(B/n) < ε/2 := by
    rw [← mul_div_assoc, div_lt_iff₀ hn]
    have h := (div_lt_iff₀ hε).mp hnε
    nlinarith
  have he : n*f s - (2*L/β)/r = (n/s)*(s*f s-L)+(n/s-(2/β)/r)*L := by
    field_simp [hs.ne',hβ.ne',hr.ne']
    ring
  change |n*f s - (2*L/β)/r| < ε
  rw [he]
  calc
    _ ≤ |(n/s)*(s*f s-L)| + |(n/s-(2/β)/r)*L| := abs_add_le ..
    _ < ε/2 + ε/2 := by
      rw [abs_mul, abs_mul, abs_of_pos (div_pos hn hs)]
      exact add_lt_add hScaleSmall
        ((mul_le_mul_of_nonneg_right hDiffBound (abs_nonneg L)).trans_lt (by simpa only [mul_comm] using hLimitSmall))
    _ = _ := by ring

end SineBetaMom

end
