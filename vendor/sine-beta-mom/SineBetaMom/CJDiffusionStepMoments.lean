module

public import SineBetaMom.CJHyperbolicMomentsBetaPrime
public import SineBetaMom.CJHyperbolicMomentsPearson
import SineBetaMom.CJHyperbolicCoefficientTerminal
import Mathlib.Tactic.FieldSimp

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace SineBetaMom

/-- Real-tilt independent hyperbolic increment coordinates before restoring
`w=y−1` and `v=(1+y)u`. Here `d=2δ`. -/
noncomputable def cjDiffusionStepLaw (s d : ℝ) : Measure (ℝ × ℝ) :=
  (cjBetaPrimeLaw s (s+d+1)).prod (cjPearsonLaw (s+d/2+1))

private theorem cjBetaPrime_integral_powers {s d : ℝ} (hs : 4 < s) (hd : 0 ≤ d) :
    (∫ y, y ∂cjBetaPrimeLaw s (s+d+1)) = s/(s+d) ∧
    (∫ y, y^(2:ℕ) ∂cjBetaPrimeLaw s (s+d+1)) = (s/(s+d))*((s+1)/(s+d-1)) ∧
    (∫ y, y^(3:ℕ) ∂cjBetaPrimeLaw s (s+d+1)) = (s/(s+d))*((s+1)/(s+d-1))*((s+2)/(s+d-2)) ∧
    (∫ y, y^(4:ℕ) ∂cjBetaPrimeLaw s (s+d+1)) =
      (s/(s+d))*((s+1)/(s+d-1))*((s+2)/(s+d-2))*((s+3)/(s+d-3)) := by
  have h0 : 0 < s := by linarith
  have hT : 0 < s+d+1 := by linarith
  have hP₁ := integral_cjBetaPrime_pow h0 hT 1 (by norm_num; linarith)
  have hP₂ := integral_cjBetaPrime_pow h0 hT 2 (by norm_num; linarith)
  have hP₃ := integral_cjBetaPrime_pow h0 hT 3 (by norm_num; linarith)
  have hP₄ := integral_cjBetaPrime_pow h0 hT 4 (by norm_num; linarith)
  norm_num [Finset.prod_range_succ] at hP₁ hP₂ hP₃ hP₄
  simp only [
    show s+d+1-2-1 = s+d-2 by ring, show s+d+1-3-1 = s+d-3 by ring] at hP₁ hP₂ hP₃ hP₄
  simpa only [div_mul_div_comm] using And.intro hP₁ (And.intro hP₂ (And.intro hP₃ hP₄))

private theorem cjBetaPrime_integrable_powers {s d : ℝ} (hs : 4 < s) (hd : 0 ≤ d) :
    ∀ n : ℕ, n ≤ 4 → Integrable (fun y => y^n) (cjBetaPrimeLaw s (s+d+1)) := by
  intro n hn
  have hn' : (n:ℝ) ≤ 4 := by exact_mod_cast hn
  exact integrable_cjBetaPrime_pow (by linarith) (by linarith) n (by linarith)

private theorem integral_cjBetaPrime_shifted_one {s d e : ℝ} (hs : 4 < s) (hd : 0 ≤ d) :
    ∫ y, (y+e) ∂cjBetaPrimeLaw s (s+d+1) = s/(s+d)+e := by
  let : IsProbabilityMeasure (cjBetaPrimeLaw s (s+d+1)) :=
    cjBetaPrimeLaw_isProbabilityMeasure (by linarith) (by linarith)
  have h₁ : Integrable (fun y : ℝ => y) (cjBetaPrimeLaw s (s+d+1)) := by
    simpa only [pow_one] using cjBetaPrime_integrable_powers hs hd 1 (by decide)
  rw [integral_add h₁ (integrable_const _), (cjBetaPrime_integral_powers hs hd).1]
  simp

private theorem integral_cjBetaPrime_shifted_sq {s d e : ℝ} (hs : 4 < s) (hd : 0 ≤ d) :
    (∫ y, (y+e)^(2:ℕ) ∂cjBetaPrimeLaw s (s+d+1)) =
      (s/(s+d))*((s+1)/(s+d-1))+2*e*(s/(s+d))+e^2 := by
  let : IsProbabilityMeasure (cjBetaPrimeLaw s (s+d+1)) :=
    cjBetaPrimeLaw_isProbabilityMeasure (by linarith) (by linarith)
  have h₁ : Integrable (fun y : ℝ => y) (cjBetaPrimeLaw s (s+d+1)) := by
    simpa only [pow_one] using cjBetaPrime_integrable_powers hs hd 1 (by decide)
  have h₂ := cjBetaPrime_integrable_powers hs hd 2 (by decide)
  rw [show (fun y : ℝ => (y+e)^2) = fun y => y^2+(2*e)*y+e^2 by funext y; ring]
  rw [integral_add (f := fun y => y^2+(2*e)*y) (g := fun _ => e^2)
    (h₂.add (h₁.const_mul _)) (integrable_const _),
    integral_add (f := fun y => y^2) (g := fun y => (2*e)*y) h₂ (h₁.const_mul _), integral_const_mul, (cjBetaPrime_integral_powers hs hd).1,
    (cjBetaPrime_integral_powers hs hd).2.1]
  simp

private theorem integral_cjBetaPrime_shifted_four {s d e : ℝ} (hs : 4 < s) (hd : 0 ≤ d) :
    (∫ y, (y+e)^(4:ℕ) ∂cjBetaPrimeLaw s (s+d+1)) =
      (s/(s+d))*((s+1)/(s+d-1))*((s+2)/(s+d-2))*((s+3)/(s+d-3)) +
      4*e*((s/(s+d))*((s+1)/(s+d-1))*((s+2)/(s+d-2))) +
      6*e^2*((s/(s+d))*((s+1)/(s+d-1))) + 4*e^3*(s/(s+d)) + e^4 := by
  let μ := cjBetaPrimeLaw s (s+d+1)
  let : IsProbabilityMeasure μ := cjBetaPrimeLaw_isProbabilityMeasure (by linarith) (by linarith)
  let I (f : ℝ → ℝ) := ∫ y, f y ∂μ
  let f₁ (y : ℝ) := (4*e^3)*y
  let f₂ (y : ℝ) := (6*e^2)*y^2
  let f₃ (y : ℝ) := (4*e)*y^3
  let f₄ (y : ℝ) := y^4
  have hf₁ : Integrable f₁ μ := by
    have h₁ : Integrable (fun y : ℝ => y) μ := by
      simpa only [pow_one] using cjBetaPrime_integrable_powers hs hd 1 (by decide)
    exact h₁.const_mul _
  have hf₂ : Integrable f₂ μ := (cjBetaPrime_integrable_powers hs hd 2 (by decide)).const_mul _
  have hf₃ : Integrable f₃ μ := (cjBetaPrime_integrable_powers hs hd 3 (by decide)).const_mul _
  have hf₄ : Integrable f₄ μ := cjBetaPrime_integrable_powers hs hd 4 (by decide)
  have hAdd {f g : ℝ → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
      I (fun y => f y + g y) = I f + I g := integral_add hf hg
  have hExpand : (fun y : ℝ => (y+e)^4) =
      (fun y => f₄ y + f₃ y + f₂ y + f₁ y + e^4) := by
    funext y
    dsimp [f₁, f₂, f₃, f₄]
    ring
  obtain ⟨p₁, p₂, p₃, p₄⟩ := cjBetaPrime_integral_powers hs hd
  have h₁ : I f₁ = (4*e^3)*(s/(s+d)) :=
    (integral_const_mul (μ := μ) (4*e^3) (fun y : ℝ => y)).trans (congrArg ((4*e^3)*·) p₁)
  have h₂ : I f₂ = (6*e^2)*((s/(s+d))*((s+1)/(s+d-1))) :=
    (integral_const_mul (μ := μ) (6*e^2) (fun y : ℝ => y^2)).trans (congrArg ((6*e^2)*·) p₂)
  have h₃ : I f₃ = (4*e)*((s/(s+d))*((s+1)/(s+d-1))*((s+2)/(s+d-2))) :=
    (integral_const_mul (μ := μ) (4*e) (fun y : ℝ => y^3)).trans (congrArg ((4*e)*·) p₃)
  have hConst : I (fun _ => e^4) = e^4 := by simp [I]
  change I (fun y => (y+e)^4) = _
  calc
    _ = I (fun y => f₄ y + f₃ y + f₂ y + f₁ y + e^4) := congrArg I hExpand
    _ = I (fun y => f₄ y + f₃ y + f₂ y + f₁ y) + I (fun _ => e^4) :=
      hAdd (((hf₄.add hf₃).add hf₂).add hf₁) (integrable_const _)
    _ = I (fun y => f₄ y + f₃ y + f₂ y) + I f₁ + I (fun _ => e^4) :=
      congrArg (· + I (fun _ => e^4)) (hAdd ((hf₄.add hf₃).add hf₂) hf₁)
    _ = I (fun y => f₄ y + f₃ y) + I f₂ + I f₁ + I (fun _ => e^4) :=
      congrArg (fun z => z + I f₁ + I (fun _ => e^4)) (hAdd (hf₄.add hf₃) hf₂)
    _ = I f₄ + I f₃ + I f₂ + I f₁ + I (fun _ => e^4) :=
      congrArg (fun z => z + I f₂ + I f₁ + I (fun _ => e^4)) (hAdd hf₄ hf₃)
    _ = _ := by
      have h₄ : I f₄ = _ := p₄
      rw [h₄, h₃, h₂, h₁, hConst]

/-- Exact vertical drift at every sufficiently large shape. -/
theorem integral_cjDiffusionStep_vertical {s d : ℝ} (hs : 4 < s) (hd : 0 ≤ d) :
    (∫ p, p.1-1 ∂cjDiffusionStepLaw s d) = -d/(s+d) := by
  let : IsProbabilityMeasure (cjPearsonLaw (s+d/2+1)) := cjPearsonLaw_isProbabilityMeasure (by linarith)
  have h := integral_prod_mul (μ := cjBetaPrimeLaw s (s+d+1))
    (ν := cjPearsonLaw (s+d/2+1)) (fun y => y-1) (fun _ => (1:ℝ))
  simp only [mul_one, integral_const, probReal_univ, smul_eq_mul] at h
  rw [cjDiffusionStepLaw, h]
  simp_rw [sub_eq_add_neg]
  rw [integral_cjBetaPrime_shifted_one hs hd]
  field_simp [show s+d≠0 by linarith]
  ring

/-- The second moment of `w=Y−1`. -/
theorem integral_cjDiffusionStep_vertical_sq {s d : ℝ} (hs : 4 < s) (hd : 0 ≤ d) :
    (∫ p, (p.1-1)^(2:ℕ) ∂cjDiffusionStepLaw s d) =
      (d^2-d+2*s)/((s+d)*(s+d-1)) := by
  let : IsProbabilityMeasure (cjPearsonLaw (s+d/2+1)) := cjPearsonLaw_isProbabilityMeasure (by linarith)
  have h := integral_prod_mul (μ := cjBetaPrimeLaw s (s+d+1))
    (ν := cjPearsonLaw (s+d/2+1)) (fun y => (y-1)^(2:ℕ)) (fun _ => (1:ℝ))
  simp only [mul_one, integral_const, probReal_univ, smul_eq_mul] at h
  rw [cjDiffusionStepLaw, h]
  rw [show (fun y : ℝ => (y-1)^2) = (fun y => (y+(-1))^2) by funext y; rw [sub_eq_add_neg],
    integral_cjBetaPrime_shifted_sq hs hd]
  field_simp [show s+d≠0 by linarith, show s+d-1≠0 by linarith]
  ring

/-- Exact fourth raw increment moment for the vertical coordinate. -/
theorem integral_cjDiffusionStep_vertical_four {s d : ℝ} (hs : 4 < s) (hd : 0 ≤ d) :
    (∫ p, (p.1-1)^(4:ℕ) ∂cjDiffusionStepLaw s d) =
      (12*s^2+(12*d^2-60*d+84)*s+d^4-6*d^3+11*d^2-6*d)/
        ((s+d)*(s+d-1)*(s+d-2)*(s+d-3)) := by
  let : IsProbabilityMeasure (cjPearsonLaw (s+d/2+1)) := cjPearsonLaw_isProbabilityMeasure (by linarith)
  have h := integral_prod_mul (μ := cjBetaPrimeLaw s (s+d+1))
    (ν := cjPearsonLaw (s+d/2+1)) (fun y => (y-1)^(4:ℕ)) (fun _ => (1:ℝ))
  simp only [mul_one, integral_const, probReal_univ, smul_eq_mul] at h
  rw [cjDiffusionStepLaw, h]
  rw [show (fun y : ℝ => (y-1)^4) = (fun y => (y+(-1))^4) by funext y; rw [sub_eq_add_neg],
    integral_cjBetaPrime_shifted_four hs hd]
  field_simp [show s+d≠0 by linarith, show s+d-1≠0 by linarith,
    show s+d-2≠0 by linarith, show s+d-3≠0 by linarith]
  ring

/-- Reflection in the Pearson coordinate gives exact zero horizontal drift. -/
theorem integral_cjDiffusionStep_horizontal (s d : ℝ) :
    (∫ p, (p.1+1)*p.2 ∂cjDiffusionStepLaw s d) = 0 := by
  rw [cjDiffusionStepLaw, integral_prod_mul (fun y : ℝ => y+1) (fun u : ℝ => u),
    integral_cjPearson_id (s+d/2+1)]
  simp

/-- The mixed moment of the actual two affine step coordinates vanishes. -/
theorem integral_cjDiffusionStep_cross (s d : ℝ) :
    (∫ p, ((p.1+1)*p.2)*(p.1-1) ∂cjDiffusionStepLaw s d) = 0 := by
  have h (p : ℝ × ℝ) : (p.1+1)*p.2*(p.1-1) = ((p.1+1)*(p.1-1))*p.2 := by ring
  simp_rw [h]
  rw [cjDiffusionStepLaw, integral_prod_mul (fun y : ℝ => (y+1)*(y-1)) (fun u : ℝ => u),
    integral_cjPearson_id (s+d/2+1)]
  simp

/-- The horizontal second moment uses the full factor `1+Y`. -/
theorem integral_cjDiffusionStep_horizontal_sq {s d : ℝ} (hs : 4 < s) (hd : 0 ≤ d) :
    (∫ p, ((p.1+1)*p.2)^(2:ℕ) ∂cjDiffusionStepLaw s d) =
      ((s/(s+d))*((s+1)/(s+d-1))+2*(s/(s+d))+1)/(2*s+d-1) := by
  simp_rw [mul_pow]
  rw [cjDiffusionStepLaw, integral_prod_mul (fun y : ℝ => (y+1)^(2:ℕ)) (fun u : ℝ => u^(2:ℕ)),
    integral_cjBetaPrime_shifted_sq hs hd,
    integral_cjPearson_sq (by linarith)]
  norm_num only [mul_one, one_pow]
  rw [show 2*(s+d/2+1)-3 = 2*s+d-1 by ring]
  simp only [div_eq_mul_inv, one_mul]

/-- The horizontal fourth moment separates into the fourth raw positive
BetaPrime moment of `1+Y` and the exact Pearson fourth moment. -/
theorem integral_cjDiffusionStep_horizontal_four {s d : ℝ} (hs : 4 < s) (hd : 0 ≤ d) :
    (∫ p, ((p.1+1)*p.2)^(4:ℕ) ∂cjDiffusionStepLaw s d) =
      ((s/(s+d))*((s+1)/(s+d-1))*((s+2)/(s+d-2))*((s+3)/(s+d-3)) +
        4*((s/(s+d))*((s+1)/(s+d-1))*((s+2)/(s+d-2))) +
        6*((s/(s+d))*((s+1)/(s+d-1))) + 4*(s/(s+d)) + 1)*
        (3/((2*s+d-1)*(2*s+d-3))) := by
  simp_rw [mul_pow]
  rw [cjDiffusionStepLaw, integral_prod_mul (fun y : ℝ => (y+1)^(4:ℕ)) (fun u : ℝ => u^(4:ℕ)),
    integral_cjBetaPrime_shifted_four hs hd,
    integral_cjPearson_four (by linarith)]
  norm_num only [mul_one, one_pow]
  rw [show 2*(s+d/2+1)-3 = 2*s+d-1 by ring, show 2*(s+d/2+1)-5 = 2*s+d-3 by ring]

end SineBetaMom

end
