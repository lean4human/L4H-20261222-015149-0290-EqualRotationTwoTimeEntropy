import Mathlib

open scoped Matrix

noncomputable def tt_optimalGuess (v : ℝ) : ℝ := (1 + Real.sqrt (1 - 4*v))^2 / 8

abbrev tt_V3 := Fin 3 → ℝ
abbrev tt_R3 := Matrix (Fin 3) (Fin 3) ℝ

noncomputable def tt_normSq (v : tt_V3) : ℝ := v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2

noncomputable def tt_dot3 (v w : tt_V3) : ℝ := v 0*w 0 + v 1*w 1 + v 2*w 2

noncomputable def tt_transverseDot (v w : tt_V3) : ℝ := v 0*w 0 + v 1*w 1

structure tt_Experiment where
  n : tt_V3
  R : tt_R3
  w : tt_V3
  a : ℝ
  b : ℝ

noncomputable def tt_Valid (E : tt_Experiment) : Prop :=
  tt_normSq E.n ≤ 1 ∧ E.R.transpose * E.R = 1 ∧ E.R.det = 1 ∧
  tt_normSq E.w = 1 ∧ 0 ≤ E.b ∧ |E.a| + E.b ≤ 1

noncomputable def tt_u (E : tt_Experiment) : tt_V3 := fun i => E.R i 2

noncomputable def tt_t (E : tt_Experiment) : tt_V3 := fun i => E.R i 0 * E.n 0 + E.R i 1 * E.n 1

noncomputable def tt_r (E : tt_Experiment) : tt_V3 := fun i => tt_t E i + E.n 2 * tt_u E i

noncomputable def tt_sign (s : Bool) : ℝ := if s then 1 else -1

noncomputable def tt_p1 (E : tt_Experiment) (s : Bool) : ℝ := (1 + tt_sign s * E.n 2)/2

noncomputable def tt_p2 (E : tt_Experiment) (s : Bool) : ℝ := (1 + tt_sign s * tt_r E 2)/2

noncomputable def tt_p3 (E : tt_Experiment) (s : Bool) : ℝ := (1 + tt_sign s * E.a + tt_sign s * E.b * tt_dot3 E.w (tt_r E))/2

noncomputable def tt_transition12 (E : tt_Experiment) (s₁ s₂ : Bool) : ℝ := (1 + tt_sign s₁*tt_sign s₂*tt_u E 2)/2

noncomputable def tt_transition23 (E : tt_Experiment) (s₂ s₃ : Bool) : ℝ := (1 + tt_sign s₃*E.a + tt_sign s₂*tt_sign s₃*E.b*E.w 2)/2

noncomputable def tt_p12 (E : tt_Experiment) (s₁ s₂ : Bool) : ℝ := tt_p1 E s₁ * tt_transition12 E s₁ s₂

noncomputable def tt_p23 (E : tt_Experiment) (s₂ s₃ : Bool) : ℝ := tt_p2 E s₂ * tt_transition23 E s₂ s₃

noncomputable def tt_p123 (E : tt_Experiment) (s₁ s₂ s₃ : Bool) : ℝ := tt_p12 E s₁ s₂ * tt_transition23 E s₂ s₃

noncomputable def tt_p13 (E : tt_Experiment) (s₁ s₃ : Bool) : ℝ :=
  tt_p1 E s₁ * (1 + tt_sign s₃ * E.a + tt_sign s₁ * tt_sign s₃ * E.b * tt_dot3 E.w (tt_u E))/2

noncomputable def tt_A (E : tt_Experiment) : Prop := ∀ s₃ : Bool, (∑ s₂ : Bool, tt_p23 E s₂ s₃) = tt_p3 E s₃

noncomputable def tt_B (E : tt_Experiment) : Prop := ∀ s₂ s₃ : Bool, (∑ s₁ : Bool, tt_p123 E s₁ s₂ s₃) = tt_p23 E s₂ s₃

noncomputable def tt_D (E : tt_Experiment) : Prop := ∀ s₃ : Bool, (∑ s₁ : Bool, tt_p13 E s₁ s₃) = tt_p3 E s₃

noncomputable def tt_delta (E : tt_Experiment) (s₁ s₃ : Bool) : ℝ := (∑ s₂ : Bool, tt_p123 E s₁ s₂ s₃) - tt_p13 E s₁ s₃

noncomputable def tt_violation (E : tt_Experiment) : ℝ :=
  max (max |tt_delta E false false| |tt_delta E false true|) (max |tt_delta E true false| |tt_delta E true true|)

abbrev tt_String3 := Bool × Bool × Bool

noncomputable def tt_probability (E : tt_Experiment) (s : tt_String3) : ℝ := tt_p123 E s.1 s.2.1 s.2.2

noncomputable def tt_guess (E : tt_Experiment) : ℝ :=
  Finset.univ.sup' (by simp : (Finset.univ : Finset tt_String3).Nonempty) (tt_probability E)

noncomputable def tt_minimumEntropy (E : tt_Experiment) : ℝ := -Real.log (tt_guess E)/Real.log 2

noncomputable def tt_entropyBound (v : ℝ) : ℝ := -Real.log (tt_optimalGuess v)/Real.log 2

noncomputable def tt_angleModel (θ : ℝ) : tt_Experiment :=
  let c := Real.cos θ
  let s := Real.sin θ
  { n := 0
    R := !![c,0,s; 0,1,0; -s,0,c]
    w := ![-s,0,c]
    a := 0
    b := 1 }

noncomputable def tt_pairNSIT (E : tt_Experiment) : Prop :=
  (∀ b, (∑ a : Bool,tt_p12 E a b)=tt_p2 E b) ∧
  (∀ c, (∑ a : Bool,tt_p13 E a c)=tt_p3 E c) ∧
  (∀ c, (∑ b : Bool,tt_p23 E b c)=tt_p3 E c)

noncomputable def tt_corr (p : Bool → Bool → ℝ) : ℝ :=
  ∑ a : Bool, ∑ b : Bool, tt_sign a * tt_sign b * p a b

noncomputable def tt_rawLGI (θ : ℝ) : ℝ :=
  let E := tt_angleModel θ
  tt_corr (tt_p12 E) + tt_corr (tt_p23 E) - tt_corr (tt_p13 E)

noncomputable def tt_pairMaximum (p : Bool → Bool → ℝ) : ℝ :=
  Finset.univ.sup' (by simp : (Finset.univ : Finset (Bool × Bool)).Nonempty)
    (fun x => p x.1 x.2)

noncomputable def tt_modelTwoGuess (θ : ℝ) : ℝ :=
  let E := tt_angleModel θ
  max (max (tt_pairMaximum (tt_p12 E)) (tt_pairMaximum (tt_p23 E)))
    (tt_pairMaximum (tt_p13 E))

noncomputable def tt_modelTwoEntropy (θ : ℝ) : ℝ :=
  -Real.log (tt_modelTwoGuess θ) / Real.log 2

noncomputable def tt_modelTwoCosMax (θ : ℝ) : ℝ :=
  max (max ((Real.cos (θ/2))^2) ((Real.sin (θ/2))^2))
    (max ((Real.cos θ)^2) ((Real.sin θ)^2))

def wishpool_target_prop : Prop :=
  (∀ θ : ℝ, tt_modelTwoGuess θ = (1 + max |Real.cos θ| |Real.cos (2*θ)|)/4 ∧
    tt_modelTwoEntropy θ = 1 - Real.log (tt_modelTwoCosMax θ)/Real.log 2) ∧
  (∀ θ : ℝ, 0 < 2*Real.cos θ*(1-Real.cos θ) →
    tt_modelTwoEntropy θ ≤ Real.log (8/3)/Real.log 2 ∧
    (tt_modelTwoEntropy θ = Real.log (8/3)/Real.log 2 ↔ Real.cos θ = 1/2)) ∧
  (∀ θ : ℝ, 0 ≤ θ → θ ≤ 2*Real.pi →
    (tt_modelTwoEntropy θ = Real.log (8/3)/Real.log 2 ∧ 0 < 2*Real.cos θ*(1-Real.cos θ) ↔
      θ = Real.pi/3 ∨ θ = 5*Real.pi/3))
