module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

namespace Erdos293

/-- Ordered, positive, distinct denominators, exactly $k$ terms, with reciprocal sum $1$. -/
def Decomposition (k : ℕ) (ns : List ℕ) : Prop :=
  ns.length = k ∧
  (∀ n ∈ ns, 1 ≤ n) ∧
  ns.Pairwise (fun a b => a < b) ∧
  (ns.map (fun n => (1 : ℚ) / (n : ℚ))).sum = 1

/-- The denominator $m$ occurs in a $k$-term decomposition. The tuple may depend on $m$. -/
def Occurs (k m : ℕ) : Prop :=
  ∃ ns : List ℕ, Decomposition k ns ∧ m ∈ ns

/-- Relational specification of $m = v(k)$, with the essential restriction $m > 1$.
This does not assert existence for arbitrary $k$. -/
def IsFirstMissing (k m : ℕ) : Prop :=
  1 < m ∧ ¬ Occurs k m ∧
  ∀ j : ℕ, 1 < j → j < m → Occurs k j

private def recSum (ns : List ℕ) : ℚ :=
  (ns.map (fun n => (1 : ℚ) / (n : ℚ))).sum

private lemma recSum_nil : recSum [] = 0 := by simp [recSum]

private lemma recSum_cons (a : ℕ) (rest : List ℕ) :
    recSum (a :: rest) = (1 : ℚ) / (a : ℚ) + recSum rest := by
  simp [recSum]

private lemma recSum_append (s t : List ℕ) : recSum (s ++ t) = recSum s + recSum t := by
  simp [recSum]

private lemma recSum_nonneg (t : List ℕ) : 0 ≤ recSum t := by
  induction t with
  | nil => simp [recSum_nil]
  | cons a rest ih =>
    rw [recSum_cons]
    exact add_nonneg (by positivity) ih

private lemma recSum_pos_cons {a : ℕ} (ha : 1 ≤ a) (rest : List ℕ) :
    0 < recSum (a :: rest) := by
  rw [recSum_cons]
  have h1 : (0 : ℚ) < (1 : ℚ) / (a : ℚ) := by positivity
  exact add_pos_of_pos_of_nonneg h1 (recSum_nonneg rest)

private lemma recSum_le_length_div {a : ℕ} (ha : 1 ≤ a) :
    ∀ l : List ℕ, (∀ n ∈ l, a ≤ n) → recSum l ≤ (l.length : ℚ) / (a : ℚ)
  | [], _ => by simp [recSum_nil]
  | b :: rest, hb => by
    have hab : a ≤ b := hb b (by simp)
    have hrest : ∀ n ∈ rest, a ≤ n := fun n hn => hb n (by simp [hn])
    have ih := recSum_le_length_div ha rest hrest
    have hterm : (1 : ℚ) / (b : ℚ) ≤ (1 : ℚ) / (a : ℚ) :=
      one_div_le_one_div_of_le (by exact_mod_cast ha) (by exact_mod_cast hab)
    rw [recSum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith [add_div (rest.length : ℚ) 1 (a : ℚ)]

private lemma prod_pos_of_one_le : ∀ l : List ℕ, (∀ n ∈ l, 1 ≤ n) → 1 ≤ l.prod
  | [], _ => by simp
  | a :: rest, h => by
    have ha : 1 ≤ a := h a (by simp)
    have hrest : 1 ≤ rest.prod := prod_pos_of_one_le rest (fun n hn => h n (by simp [hn]))
    simpa [List.prod_cons] using Nat.mul_le_mul ha hrest

private lemma prod_mul_recSum_nat :
    ∀ pref : List ℕ, (∀ n ∈ pref, 1 ≤ n) →
      ∃ m : ℕ, ((pref.prod : ℕ) : ℚ) * recSum pref = (m : ℚ)
  | [], _ => ⟨0, by simp [recSum_nil]⟩
  | a :: rest, h => by
    have ha : 1 ≤ a := h a (by simp)
    have ha0 : (a : ℚ) ≠ 0 := by positivity
    obtain ⟨m, hm⟩ := prod_mul_recSum_nat rest (fun n hn => h n (by simp [hn]))
    refine ⟨rest.prod + a * m, ?_⟩
    rw [recSum_cons, List.prod_cons, Nat.cast_mul, Nat.cast_add, Nat.cast_mul]
    calc
      (a : ℚ) * (rest.prod : ℚ) * ((1 : ℚ) / (a : ℚ) + recSum rest)
          = (rest.prod : ℚ) * ((a : ℚ) * (1 / (a : ℚ))) +
              (a : ℚ) * ((rest.prod : ℚ) * recSum rest) := by ring
      _ = (rest.prod : ℚ) * 1 + (a : ℚ) * (m : ℚ) := by rw [mul_one_div_cancel ha0, hm]
      _ = (rest.prod : ℚ) + (a : ℚ) * (m : ℚ) := by ring

private lemma head_le_len_mul_prod {pref rest : List ℕ} {a : ℕ}
    (hpos : ∀ n ∈ pref ++ a :: rest, 1 ≤ n)
    (hpw : (pref ++ a :: rest).Pairwise (fun x y => x < y))
    (hsum : recSum (pref ++ a :: rest) = 1) :
    a ≤ (a :: rest).length * pref.prod := by
  have hpos_pref : ∀ n ∈ pref, 1 ≤ n := fun n hn => hpos n (by simp [hn])
  have ha : 1 ≤ a := hpos a (by simp)
  have hP : 1 ≤ pref.prod := prod_pos_of_one_le pref hpos_pref
  have hPq : (0 : ℚ) < (pref.prod : ℚ) := by positivity
  have haq : (0 : ℚ) < (a : ℚ) := by positivity
  have hsum_split : recSum pref + recSum (a :: rest) = 1 := by
    rwa [recSum_append] at hsum
  have hrest_pos : 0 < recSum (a :: rest) := recSum_pos_cons ha rest
  obtain ⟨m, hm⟩ := prod_mul_recSum_nat pref hpos_pref
  have hPm : (pref.prod : ℚ) * recSum (a :: rest) = (pref.prod : ℚ) - (m : ℚ) := by
    have := congrArg (fun x : ℚ => (pref.prod : ℚ) * x) hsum_split
    linarith [this, hm]
  have hm_lt : m < pref.prod := by
    have : (m : ℚ) < (pref.prod : ℚ) := by linarith [mul_pos hPq hrest_pos, hPm]
    exact_mod_cast this
  have hge1 : (1 : ℚ) ≤ (pref.prod : ℚ) * recSum (a :: rest) := by
    have hdiff : (1 : ℕ) ≤ pref.prod - m := Nat.sub_pos_of_lt hm_lt
    have hdiffq : (1 : ℚ) ≤ (pref.prod : ℚ) - (m : ℚ) := by
      have : ((pref.prod - m : ℕ) : ℚ) = (pref.prod : ℚ) - (m : ℚ) :=
        Nat.cast_sub (le_of_lt hm_lt)
      rw [← this]
      exact_mod_cast hdiff
    linarith [hPm, hdiffq]
  have hpw_suff : (a :: rest).Pairwise (fun x y => x < y) :=
    (List.pairwise_append.mp hpw).2.1
  have hle_all : ∀ n ∈ a :: rest, a ≤ n := by
    intro n hn
    simp only [List.mem_cons] at hn
    rcases hn with rfl | hn
    · exact le_rfl
    · exact le_of_lt ((List.pairwise_cons.mp hpw_suff).1 n hn)
  have hupper : recSum (a :: rest) ≤ ((a :: rest).length : ℚ) / (a : ℚ) :=
    recSum_le_length_div ha (a :: rest) hle_all
  have hineq : (1 : ℚ) ≤ (pref.prod : ℚ) * (((a :: rest).length : ℚ) / (a : ℚ)) := by
    calc
      (1 : ℚ) ≤ (pref.prod : ℚ) * recSum (a :: rest) := hge1
      _ ≤ (pref.prod : ℚ) * (((a :: rest).length : ℚ) / (a : ℚ)) :=
        mul_le_mul_of_nonneg_left hupper (le_of_lt hPq)
  have hineq' : (a : ℚ) ≤ ((a :: rest).length : ℚ) * (pref.prod : ℚ) := by
    have := mul_le_mul_of_nonneg_right hineq (le_of_lt haq)
    have hsimp :
        (pref.prod : ℚ) * (((a :: rest).length : ℚ) / (a : ℚ)) * (a : ℚ) =
          ((a :: rest).length : ℚ) * (pref.prod : ℚ) := by
      field_simp [ne_of_gt haq]
    linarith [this, hsimp]
  exact_mod_cast hineq'

private lemma take_prod_bound {k : ℕ} {ns : List ℕ} (hdec : Decomposition k ns) :
    ∀ r : ℕ, r ≤ ns.length → (ns.take r).prod ≤ (k + 1) ^ (2 ^ r - 1) := by
  rcases hdec with ⟨hlen, hpos, hpw, hsum⟩
  intro r
  induction r with
  | zero =>
    intro _
    simp
  | succ r ih =>
    intro hr
    have hrt : r < ns.length := Nat.lt_of_succ_le hr
    have htake_eq : ns.take (r + 1) = ns.take r ++ [ns[r]] :=
      List.take_succ_eq_append_getElem hrt
    have hsplit : ns = ns.take r ++ ns[r] :: ns.drop (r + 1) := by
      rw [← List.drop_eq_getElem_cons hrt, List.take_append_drop]
    have hpos' : ∀ n ∈ ns.take r ++ ns[r] :: ns.drop (r + 1), 1 ≤ n := by
      rwa [← hsplit]
    have hpw' : (ns.take r ++ ns[r] :: ns.drop (r + 1)).Pairwise (fun x y => x < y) := by
      rwa [← hsplit]
    have hsum' : recSum (ns.take r ++ ns[r] :: ns.drop (r + 1)) = 1 := by
      simpa [recSum, ← hsplit] using hsum
    have hhead : ns[r] ≤ (ns[r] :: ns.drop (r + 1)).length * (ns.take r).prod :=
      head_le_len_mul_prod hpos' hpw' hsum'
    have hlen_le : (ns[r] :: ns.drop (r + 1)).length ≤ k + 1 := by
      simp only [List.length_cons, List.length_drop]
      omega
    have hprod_ih : (ns.take r).prod ≤ (k + 1) ^ (2 ^ r - 1) := ih (le_of_lt hrt)
    have hstep :
        (ns.take (r + 1)).prod ≤ (k + 1) * ((ns.take r).prod * (ns.take r).prod) := by
      rw [htake_eq, List.prod_append, List.prod_singleton]
      calc
        (ns.take r).prod * ns[r]
            ≤ (ns.take r).prod * ((k + 1) * (ns.take r).prod) :=
              Nat.mul_le_mul_left _ (le_trans hhead (Nat.mul_le_mul_right _ hlen_le))
        _ = (k + 1) * ((ns.take r).prod * (ns.take r).prod) := by ring
    have hexp : 1 + ((2 ^ r - 1) + (2 ^ r - 1)) = 2 ^ (r + 1) - 1 := by
      have hp : 1 ≤ 2 ^ r := Nat.one_le_two_pow
      have hp2 : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
      omega
    calc
      (ns.take (r + 1)).prod
          ≤ (k + 1) * ((ns.take r).prod * (ns.take r).prod) := hstep
      _ ≤ (k + 1) * ((k + 1) ^ (2 ^ r - 1) * (k + 1) ^ (2 ^ r - 1)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul hprod_ih hprod_ih)
      _ = (k + 1) ^ (1 + ((2 ^ r - 1) + (2 ^ r - 1))) := by
        simp [pow_add, pow_one]
      _ = (k + 1) ^ (2 ^ (r + 1) - 1) := by rw [hexp]

private lemma mem_le_bound {k m : ℕ} (h : Occurs k m) : m ≤ (k + 1) ^ (2 ^ k) := by
  rcases h with ⟨ns, hdec, hm⟩
  have hlen : ns.length = k := hdec.1
  have hpos : ∀ n ∈ ns, 1 ≤ n := hdec.2.1
  have hprod_pos : 0 < ns.prod := Nat.lt_of_lt_of_le Nat.zero_lt_one (prod_pos_of_one_le ns hpos)
  have hm_le_prod : m ≤ ns.prod := Nat.le_of_dvd hprod_pos (List.dvd_prod hm)
  have hprod_le : ns.prod ≤ (k + 1) ^ (2 ^ k - 1) := by
    have h := take_prod_bound hdec ns.length le_rfl
    rw [List.take_length, hlen] at h
    exact h
  have hpow_le : (k + 1) ^ (2 ^ k - 1) ≤ (k + 1) ^ (2 ^ k) :=
    Nat.pow_le_pow_right (Nat.succ_pos k) (Nat.sub_le _ _)
  exact le_trans hm_le_prod (le_trans hprod_le hpow_le)

private lemma nat_bound_le_double_exp {k : ℕ} (hk : 1 ≤ k) :
    (((k + 1) ^ (2 ^ k) + 1 : ℕ) : ℝ) ≤ Real.exp (Real.exp (3 * (k : ℝ))) := by
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1_le : ((k : ℝ) + 1) ≤ Real.exp (k : ℝ) := by
    linarith [Real.add_one_le_exp (k : ℝ)]
  have hpow_le : (((k : ℝ) + 1) ^ (2 ^ k)) ≤ Real.exp ((2 ^ k : ℕ) * (k : ℝ)) := by
    calc
      ((k : ℝ) + 1) ^ (2 ^ k) ≤ (Real.exp (k : ℝ)) ^ (2 ^ k) :=
        pow_le_pow_left₀ (by positivity) hk1_le (2 ^ k)
      _ = Real.exp ((2 ^ k : ℕ) * (k : ℝ)) := by rw [← Real.exp_nat_mul]
  have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h1_le_exp : (1 : ℝ) ≤ Real.exp ((2 ^ k : ℕ) * (k : ℝ)) :=
    Real.one_le_exp (by positivity)
  have hlhs_le :
      (((k + 1) ^ (2 ^ k) + 1 : ℕ) : ℝ) ≤ Real.exp (((2 ^ k : ℕ) : ℝ) * (k : ℝ) + 1) := by
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    calc
      ((k : ℝ) + 1) ^ (2 ^ k) + 1
          ≤ Real.exp (((2 ^ k : ℕ) : ℝ) * (k : ℝ)) + Real.exp (((2 ^ k : ℕ) : ℝ) * (k : ℝ)) :=
            add_le_add hpow_le h1_le_exp
      _ = 2 * Real.exp (((2 ^ k : ℕ) : ℝ) * (k : ℝ)) := by ring
      _ ≤ Real.exp 1 * Real.exp (((2 ^ k : ℕ) : ℝ) * (k : ℝ)) :=
        mul_le_mul_of_nonneg_right h2_le_e (le_of_lt (Real.exp_pos _))
      _ = Real.exp (((2 ^ k : ℕ) : ℝ) * (k : ℝ) + 1) := by
        rw [← Real.exp_add]
        ring_nf
  have h2_le_ek : (2 : ℝ) ≤ Real.exp (k : ℝ) :=
    le_trans h2_le_e (Real.exp_le_exp.mpr hk_real)
  have h2k_le_ek : ((2 ^ k : ℕ) : ℝ) ≤ Real.exp (k : ℝ) := by
    push_cast
    calc
      (2 : ℝ) ^ k ≤ (Real.exp 1) ^ k := pow_le_pow_left₀ (by norm_num) h2_le_e k
      _ = Real.exp ((k : ℕ) * (1 : ℝ)) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (k : ℝ) := by ring_nf
  have hk_le_ek : (k : ℝ) ≤ Real.exp (k : ℝ) := by
    linarith [Real.add_one_le_exp (k : ℝ)]
  have hprod_ge_one : (1 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) * (k : ℝ) := by
    have h1 : (1 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast (Nat.one_le_two_pow (n := k))
    nlinarith
  have hexp_inner : ((2 ^ k : ℕ) : ℝ) * (k : ℝ) + 1 ≤ Real.exp (3 * (k : ℝ)) := by
    calc
      ((2 ^ k : ℕ) : ℝ) * (k : ℝ) + 1
          ≤ 2 * (((2 ^ k : ℕ) : ℝ) * (k : ℝ)) := by linarith
      _ = 2 * ((2 ^ k : ℕ) : ℝ) * (k : ℝ) := by ring
      _ ≤ Real.exp (k : ℝ) * Real.exp (k : ℝ) * Real.exp (k : ℝ) := by
        have h12 : 2 * ((2 ^ k : ℕ) : ℝ) ≤ Real.exp (k : ℝ) * Real.exp (k : ℝ) :=
          mul_le_mul h2_le_ek h2k_le_ek (by positivity) (by positivity)
        exact mul_le_mul h12 hk_le_ek (by positivity) (by positivity)
      _ = Real.exp (3 * (k : ℝ)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        ring_nf
  exact le_trans hlhs_le (Real.exp_le_exp.mpr hexp_inner)

/-- The complementary classical bound $\log\log v(k)\ll k$ [BvD, Appendix A]. -/
theorem erdos_293.upper_bound :
    ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ, 1 ≤ K ∧
      ∀ k : ℕ, K ≤ k → ∃ m : ℕ, IsFirstMissing k m ∧
        (m : ℝ) ≤ Real.exp (Real.exp (C * (k : ℝ))) := by
  classical
  refine ⟨3, by norm_num, 1, le_rfl, ?_⟩
  intro k hk
  let M : ℕ := (k + 1) ^ (2 ^ k) + 1
  have hM1 : 1 < M := by
    have hp : 1 ≤ (k + 1) ^ (2 ^ k) := Nat.one_le_pow _ _ (Nat.succ_pos k)
    omega
  have hMnot : ¬ Occurs k M := by
    intro hocc
    have hle := mem_le_bound hocc
    omega
  have hex : ∃ n : ℕ, 1 < n ∧ ¬ Occurs k n := ⟨M, hM1, hMnot⟩
  let m : ℕ := Nat.find hex
  have hm_spec : 1 < m ∧ ¬ Occurs k m := Nat.find_spec hex
  have hm_le_M : m ≤ M := Nat.find_min' hex ⟨hM1, hMnot⟩
  refine ⟨m, ⟨hm_spec.1, hm_spec.2, ?_⟩, ?_⟩
  · intro j hj1 hjm
    by_contra hnot
    exact Nat.find_min hex hjm ⟨hj1, hnot⟩
  · have hm_le_real : (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast hm_le_M
    exact le_trans hm_le_real (nat_bound_le_double_exp hk)

end Erdos293
