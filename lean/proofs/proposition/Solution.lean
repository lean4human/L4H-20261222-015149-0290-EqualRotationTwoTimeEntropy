import Target

-- Two-time guessing probability and entropy of the equal-rotation model. The pair tables are
-- (1 + s1 s2 k)/4 with k = cos t, cos t, cos 2t, so each pair maximum is (1 + |k|)/4. The
-- entropy bound reduces to the scalar inequality max(c, |2c^2 - 1|) >= 1/2 for 0 < c < 1,
-- with equality exactly at c = 1/2.

def EqualRotation.pairTargetProp : Prop :=
  ∀ θ : ℝ, let E := tt_angleModel θ
    tt_pairNSIT E ∧
    (∀ a b : Bool,
      tt_p12 E a b = (1 + tt_sign a * tt_sign b * Real.cos θ)/4 ∧
      tt_p23 E a b = (1 + tt_sign a * tt_sign b * Real.cos θ)/4 ∧
      tt_p13 E a b = (1 + tt_sign a * tt_sign b * Real.cos (2*θ))/4) ∧
    tt_corr (tt_p12 E) = Real.cos θ ∧
    tt_corr (tt_p23 E) = Real.cos θ ∧
    tt_corr (tt_p13 E) = Real.cos (2*θ) ∧
    tt_rawLGI θ = 2*Real.cos θ - Real.cos (2*θ) ∧
    tt_rawLGI θ - 1 = 2*Real.cos θ*(1-Real.cos θ)

theorem EqualRotation.pair_proof : EqualRotation.pairTargetProp := by
  intro θ
  have hc2 : Real.cos (2*θ) = Real.cos θ ^ 2 - Real.sin θ ^ 2 := by
    rw [Real.cos_two_mul]; nlinarith [Real.sin_sq_add_cos_sq θ]
  have hs : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  simp only [tt_pairNSIT, tt_p12, tt_p23, tt_p13, tt_p1, tt_p2, tt_p3, tt_transition12,
    tt_transition23, tt_r, tt_t, tt_u, tt_dot3, tt_angleModel, tt_corr, tt_rawLGI, tt_sign,
    Fintype.sum_bool]
  simp [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, hc2]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  all_goals (repeat' constructor)
  all_goals linarith [hs]

open Real in
theorem EqualRotation.cos_eq_cos_period {θ a : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 2*π) (ha0 : 0 ≤ a) (ha1 : a ≤ π) :
    Real.cos θ = Real.cos a ↔ θ = a ∨ θ = 2*π - a := by
  constructor
  · intro h
    rcases le_total θ π with hθ | hθ
    · left; exact Real.injOn_cos ⟨h0, hθ⟩ ⟨ha0, ha1⟩ h
    · right
      have h2 : Real.cos (2*π - θ) = Real.cos a := by rw [Real.cos_two_pi_sub]; exact h
      have := Real.injOn_cos ⟨by linarith, by linarith⟩ ⟨ha0, ha1⟩ h2
      linarith
  · rintro (h | h)
    · rw [h]
    · rw [h, Real.cos_two_pi_sub]

theorem EqualRotation.pairMax_formula (p : Bool → Bool → ℝ) (k : ℝ)
    (hp : ∀ a b, p a b = (1 + tt_sign a * tt_sign b * k)/4) :
    tt_pairMaximum p = (1 + |k|)/4 := by
  unfold tt_pairMaximum
  apply le_antisymm
  · apply Finset.sup'_le
    intro x _
    rw [hp]
    have h1 := le_abs_self k
    have h2 := neg_abs_le k
    rcases x with ⟨a, b⟩
    cases a <;> cases b <;> simp [tt_sign] <;> linarith
  · rcases le_total 0 k with hk | hk
    · have := Finset.le_sup' (fun x : Bool × Bool => p x.1 x.2) (Finset.mem_univ (true, true))
      refine le_trans ?_ this
      simp only [hp, tt_sign, abs_of_nonneg hk]; norm_num
    · have := Finset.le_sup' (fun x : Bool × Bool => p x.1 x.2) (Finset.mem_univ (true, false))
      refine le_trans ?_ this
      simp only [hp, tt_sign, abs_of_nonpos hk]; norm_num

theorem EqualRotation.max_half (k : ℝ) : max ((1+k)/2) ((1-k)/2) = (1+|k|)/2 := by
  rcases le_total 0 k with hk | hk
  · rw [abs_of_nonneg hk, max_eq_left (by linarith)]
  · rw [abs_of_nonpos hk, max_eq_right (by linarith)]; ring

theorem EqualRotation.max_quarter (x y : ℝ) : max ((1+x)/4) ((1+y)/4) = (1 + max x y)/4 := by
  rcases le_total x y with h | h
  · rw [max_eq_right (by linarith), max_eq_right h]
  · rw [max_eq_left (by linarith), max_eq_left h]

theorem EqualRotation.guess_formula (θ : ℝ) :
    tt_modelTwoGuess θ = (1 + max |Real.cos θ| |Real.cos (2*θ)|)/4 := by
  obtain ⟨-, h, -⟩ := EqualRotation.pair_proof θ
  unfold tt_modelTwoGuess
  simp only
  rw [EqualRotation.pairMax_formula _ (Real.cos θ) (fun a b => (h a b).1),
    EqualRotation.pairMax_formula _ (Real.cos θ) (fun a b => (h a b).2.1),
    EqualRotation.pairMax_formula _ (Real.cos (2*θ)) (fun a b => (h a b).2.2), max_self, EqualRotation.max_quarter]

theorem EqualRotation.cosmax_formula (θ : ℝ) :
    tt_modelTwoCosMax θ = (1 + max |Real.cos θ| |Real.cos (2*θ)|)/2 := by
  unfold tt_modelTwoCosMax
  have a1 : Real.cos (θ/2) ^ 2 = (1 + Real.cos θ)/2 := by
    rw [Real.cos_sq, show 2*(θ/2) = θ by ring]; ring
  have a2 : Real.sin (θ/2) ^ 2 = (1 - Real.cos θ)/2 := by rw [Real.sin_sq, a1]; ring
  have a3 : Real.cos θ ^ 2 = (1 + Real.cos (2*θ))/2 := by rw [Real.cos_sq]; ring
  have a4 : Real.sin θ ^ 2 = (1 - Real.cos (2*θ))/2 := by rw [Real.sin_sq, a3]; ring
  rw [a1, a2, a3, a4, EqualRotation.max_half, EqualRotation.max_half]
  rcases le_total |Real.cos θ| |Real.cos (2*θ)| with h | h
  · rw [max_eq_right (by linarith), max_eq_right h]
  · rw [max_eq_left (by linarith), max_eq_left h]

theorem EqualRotation.entropy_eq (θ : ℝ) :
    tt_modelTwoEntropy θ = -Real.log ((1 + max |Real.cos θ| |Real.cos (2*θ)|)/4) / Real.log 2 := by
  unfold tt_modelTwoEntropy; rw [EqualRotation.guess_formula]

theorem EqualRotation.scalar_core (c : ℝ) (h0 : 0 < c) (h1 : c < 1) :
    1/2 ≤ max c |2*c^2-1| ∧ (max c |2*c^2-1| = 1/2 ↔ c = 1/2) := by
  constructor
  · rcases le_or_gt c (1/2) with h | h
    · have : 1/2 ≤ |2*c^2-1| := by
        rw [abs_of_nonpos (by nlinarith)]; nlinarith
      exact le_trans this (le_max_right _ _)
    · exact le_trans h.le (le_max_left _ _)
  · constructor
    · intro hm
      have hcle : c ≤ 1/2 := hm ▸ le_max_left _ _
      have habs : |2*c^2-1| ≤ 1/2 := hm ▸ le_max_right _ _
      rw [abs_of_nonpos (by nlinarith)] at habs
      nlinarith
    · intro hc; subst hc; norm_num [abs_of_nonpos]

theorem EqualRotation.part2 (θ : ℝ) (hr : 0 < 2*Real.cos θ*(1-Real.cos θ)) :
    tt_modelTwoEntropy θ ≤ Real.log (8/3)/Real.log 2 ∧
    (tt_modelTwoEntropy θ = Real.log (8/3)/Real.log 2 ↔ Real.cos θ = 1/2) := by
  have hc0 : 0 < Real.cos θ := by
    by_contra hn; push Not at hn; nlinarith [Real.cos_le_one θ]
  have hc1 : Real.cos θ < 1 := by
    by_contra hn; push Not at hn; nlinarith
  have hd : Real.cos (2*θ) = 2*Real.cos θ^2 - 1 := Real.cos_two_mul θ
  obtain ⟨hcore, hiff⟩ := EqualRotation.scalar_core (Real.cos θ) hc0 hc1
  have hM : max |Real.cos θ| |Real.cos (2*θ)| = max (Real.cos θ) |2*Real.cos θ^2-1| := by
    rw [abs_of_pos hc0, hd]
  rw [EqualRotation.entropy_eq, hM]
  set M := max (Real.cos θ) |2*Real.cos θ^2-1| with hMdef
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h83 : Real.log (8/3) = -Real.log (3/8) := by
    rw [show (8:ℝ)/3 = (3/8)⁻¹ by norm_num, Real.log_inv]
  have hG : 3/8 ≤ (1 + M)/4 := by linarith
  have hGpos : 0 < (1 + M)/4 := by linarith
  rw [h83]
  constructor
  · apply div_le_div_of_nonneg_right _ hl2.le
    have := (Real.log_le_log_iff (by norm_num) hGpos).mpr hG
    linarith
  · rw [← hiff]
    constructor
    · intro h
      have h' : Real.log ((1+M)/4) = Real.log (3/8) := by
        have := (div_left_inj' hl2.ne').mp h; linarith
      have := Real.log_injOn_pos (Set.mem_Ioi.mpr hGpos) (Set.mem_Ioi.mpr (by norm_num)) h'
      linarith
    · intro h; rw [h]; norm_num

theorem wishpool_solution : wishpool_target_prop := by
  have hpi := Real.pi_pos
  refine ⟨fun θ => ⟨EqualRotation.guess_formula θ, ?_⟩, EqualRotation.part2, ?_⟩
  · rw [EqualRotation.entropy_eq, EqualRotation.cosmax_formula]
    set X := 1 + max |Real.cos θ| |Real.cos (2*θ)| with hXdef
    have hX : 0 < X/2 := by
      have := le_max_left |Real.cos θ| |Real.cos (2*θ)|
      have := abs_nonneg (Real.cos θ); rw [hXdef]; linarith
    have hl2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    rw [show X/4 = (X/2)/2 by ring, Real.log_div hX.ne' (by norm_num)]
    field_simp
    ring
  · intro θ h0 h1
    have eh : Real.cos θ = 1/2 ↔ θ = Real.pi/3 ∨ θ = 5*Real.pi/3 := by
      have := EqualRotation.cos_eq_cos_period h0 h1 (by linarith : (0:ℝ) ≤ Real.pi/3) (by linarith)
      rw [Real.cos_pi_div_three] at this; rw [this]; constructor <;> rintro (h | h) <;> [left; right; left; right] <;> linarith
    constructor
    · rintro ⟨he, hr⟩
      exact eh.mp ((EqualRotation.part2 θ hr).2.mp he)
    · intro h
      have hc := eh.mpr h
      have hr : 0 < 2*Real.cos θ*(1-Real.cos θ) := by rw [hc]; norm_num
      exact ⟨(EqualRotation.part2 θ hr).2.mpr hc, hr⟩

