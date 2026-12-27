import Mathlib

namespace AvaglianoSquare

private theorem ofDigits_sum_zero (b : ℕ) (xs : List ℕ) (hs : xs.sum = 0) :
    Nat.ofDigits b xs = 0 := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    rw [List.sum_cons] at hs
    have hy : y = 0 := by omega
    subst y
    simp [Nat.ofDigits, ih (by omega)]

private theorem ofDigits_sum_one (b : ℕ) (xs : List ℕ)
    (hs : xs.sum = 1) : ∃ i : ℕ, Nat.ofDigits b xs = b^i := by
  induction xs with
  | nil => simp at hs
  | cons x xs ih =>
    rw [List.sum_cons] at hs
    by_cases hx : x = 0
    · subst x
      obtain ⟨i, hi⟩ := ih (by omega)
      exact ⟨i+1, by simp [Nat.ofDigits, hi, pow_succ']⟩
    · have h1 : x = 1 := by omega
      have h0 : xs.sum = 0 := by omega
      have rest := ofDigits_sum_zero b xs h0
      exact ⟨0, by simp [Nat.ofDigits, h1, rest]⟩

private theorem ofDigits_sum_two (b : ℕ) (xs : List ℕ)
    (hs : xs.sum = 2) : ∃ i j : ℕ, i ≤ j ∧ Nat.ofDigits b xs = b^i + b^j := by
  induction xs with
  | nil => simp at hs
  | cons x xs ih =>
    rw [List.sum_cons] at hs
    have xle : x ≤ 2 := by omega
    interval_cases x
    · obtain ⟨i, j, hij, hEq⟩ := ih (by omega)
      exact ⟨i+1, j+1, by omega, by simp [Nat.ofDigits, hEq, pow_succ', mul_add]⟩
    · obtain ⟨j, hj⟩ := ofDigits_sum_one b xs (by omega)
      exact ⟨0, j+1, by omega, by simp [Nat.ofDigits, hj, pow_succ']⟩
    · exact ⟨0, 0, le_rfl, by simp [Nat.ofDigits, ofDigits_sum_zero b xs (by omega)]⟩

theorem odd_prime_base_witness_for_even_square (p m : ℕ) (hp : p.Prime)
    (hodd : Odd p) (heven : Even m) :
    ((Nat.digits p (m ^ 2)).sum).Prime → p = 3 ∧ ∃ t : ℕ, m = 2 * 3^t := by
  intro hsum
  have ev : Even (m^2) := by
    obtain ⟨k, hk⟩ := heven
    exact ⟨2*k^2, by rw [hk]; ring⟩
  have hm := Nat.modEq_digits_sum 2 p (Nat.odd_iff.mp hodd) (m ^ 2)
  have hs : Even (Nat.digits p (m^2)).sum :=
    Nat.even_iff.mpr ((show m^2%2 = _ from hm).symm.trans (Nat.even_iff.mp ev))
  have sum_two : (Nat.digits p (m^2)).sum = 2 := by
    have h2 := even_iff_two_dvd.mp hs
    rcases (Nat.dvd_prime hsum).mp h2 with h | h
    · omega
    · exact h.symm
  obtain ⟨i,j,hij,hEq⟩ := ofDigits_sum_two p _ sum_two
  rw [Nat.ofDigits_digits] at hEq
  have hpow : p^j = p^i * p^(j-i) := by rw [← pow_add]; congr 1; omega
  have square : m^2 = p^i * (1+p^(j-i)) := by rw [hEq,hpow]; ring
  have mpos : m ≠ 0 := by intro h; subst m; simp at sum_two
  have h2 : ¬ p ∣ 2 := by
    intro hp2
    rcases (Nat.dvd_prime Nat.prime_two).mp hp2 with h | h
    · exact hp.ne_one h
    · rw [h] at hodd; norm_num at hodd
  by_cases eq : i = j
  · have fac := congrArg (fun n : ℕ => n.factorization 2) square
    have hnot : ¬ 2 ∣ p := by
      intro h
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h)
    have pair : m.factorization 2 + m.factorization 2 = 1 := by
      simpa [← eq, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (by decide : (2:ℕ) ≠ 0),
        Nat.factorization_pow, Nat.factorization_eq_zero_of_not_dvd hnot,
        Nat.Prime.factorization_self Nat.prime_two, two_mul] using fac
    exfalso
    omega
  · let d := j-i
    have dpos : 0 < d := by dsimp [d]; omega
    have ndvd : ¬ p ∣ 1+p^d := by
      intro h
      have hdvd : p ∣ p^d := dvd_pow_self p dpos.ne'
      have one := (Nat.dvd_add_iff_left hdvd).2 h
      exact hp.not_dvd_one one
    have fac := congrArg (fun n : ℕ => n.factorization p) square
    have e : 2 * m.factorization p = i := by
      simpa [d, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (by positivity : 1+p^(j-i) ≠ 0),
        Nat.factorization_pow_self hp, Nat.factorization_eq_zero_of_not_dvd ndvd,
        Nat.factorization_pow, Nat.Prime.factorization_self hp] using fac
    let t := m.factorization p
    have dvd_m : p^t ∣ m := (hp.pow_dvd_iff_le_factorization mpos).2 le_rfl
    obtain ⟨k, hk⟩ := dvd_m
    have eqk : k^2 = 1+p^d := by
      have eq_power : p^i = (p^t)^2 := by rw [← pow_mul]; congr 1; omega
      change m^2 = p^i * (1+p^d) at square
      rw [hk, mul_pow, eq_power] at square
      exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (Nat.pow_pos hp.pos)) square
    have kge : 2 ≤ k := by
      have pos : 0 < p^d := Nat.pow_pos hp.pos
      by_contra! h
      interval_cases k <;> simp_all
    have product : (k-1)*(k+1) = p^d := by
      have hk1 : k - 1 + 1 = k := by omega
      nlinarith [eqk]
    obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow hp).mp
      (show k-1 ∣ p^d by rw [← product]; exact dvd_mul_right _ _)
    obtain ⟨b, _, hb⟩ := (Nat.dvd_prime_pow hp).mp
      (show k+1 ∣ p^d by rw [← product]; exact dvd_mul_left _ _)
    have pb : 0 < b := by
      by_contra! h
      have bz : b = 0 := by omega
      rw [bz, pow_zero] at hb
      omega
    by_cases az : a = 0
    · rw [az,pow_zero] at ha
      have k2 : k = 2 := by omega
      have h3 : p^b = 3 := by omega
      have hdp : p ∣ 3 := h3 ▸ dvd_pow_self p pb.ne'
      rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hdp with f | f
      · exact (hp.ne_one f).elim
      · subst p
        exact ⟨rfl, t, by rw [hk,k2,mul_comm]⟩
    · have pa : 0 < a := by omega
      have dx : p ∣ k-1 := ha ▸ dvd_pow_self p pa.ne'
      have dy : p ∣ k+1 := hb ▸ dvd_pow_self p pb.ne'
      have dd := Nat.dvd_sub dy dx
      have diff : k+1-(k-1) = 2 := by omega
      exact (h2 (diff ▸ dd)).elim

theorem three_witnesses_special_squares (t : ℕ) :
    ((Nat.digits 3 ((2*3^t)^2)).sum).Prime := by
  have eq : (2*3^t)^2 = Nat.ofDigits 3 (List.replicate (2*t) 0 ++ [1,1]) := by
    rw [Nat.ofDigits_append]
    simp [Nat.ofDigits, mul_pow, ← pow_mul, mul_comm t 2, mul_comm (4:ℕ)]
  rw [eq, Nat.digits_ofDigits 3 (by decide)]
  · simp
    decide
  · intro z hz
    simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with h | h | h <;> omega
  · simp

theorem admissible_odd_prime_base_iff (p m : ℕ) (hp : p.Prime)
    (hodd : Odd p) (hm : Even m) :
    (p^2 ≤ m^2 ∧ ((Nat.digits p (m^2)).sum).Prime) ↔
      p = 3 ∧ ∃ t : ℕ, 0 < t ∧ m = 2 * 3^t := by
  constructor
  · rintro ⟨admissible, witness⟩
    obtain ⟨rfl,t,ht⟩ := odd_prime_base_witness_for_even_square p m hp hodd hm witness
    refine ⟨rfl,t,?_,ht⟩
    by_contra! hz
    have z : t = 0 := by omega
    simp [z] at ht
    norm_num [ht] at admissible
  · rintro ⟨rfl,t,ht,rfl⟩
    refine ⟨?_,three_witnesses_special_squares t⟩
    have small : 3 ≤ 3^t := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) (show 1 ≤ t by omega)
    exact Nat.pow_le_pow_left (by omega) 2

theorem composite_odd_base_family (k : ℕ) (hk : 4 ≤ k) (heven : Even k) :
    let b := k^2 - 1
    let m := b*k
    Odd b ∧ ¬ b.Prime ∧ Even m ∧ b^2 ≤ m^2 ∧
      ((Nat.digits b (m^2)).sum).Prime := by
  let b := k^2 - 1
  let m := b*k
  have hsq : b+1 = k^2 := Nat.sub_add_cancel (by nlinarith : 1 ≤ k^2)
  have hbase : 2 ≤ b := by nlinarith
  have bfactor : b = (k-1)*(k+1) := by
    have hs : k-1+1=k := by omega
    nlinarith
  have bf : ¬ b.Prime := by
    intro hp
    have div : k-1 ∣ b := by rw [bfactor]; exact dvd_mul_right _ _
    rcases (Nat.dvd_prime hp).mp div with h | h
    · omega
    · have positive : 0 < k-1 := by omega
      nlinarith [bfactor]
  obtain ⟨v,hv⟩ := heven
  have hev : Even m := ⟨b*v, by dsimp [m]; rw [hv]; ring⟩
  have hodd : Odd b := ⟨2*v^2-1, by
    have vpos : 0 < v := by omega
    rw [hv] at hsq
    nlinarith [Nat.sub_add_cancel (show 1 ≤ 2*v^2 by nlinarith)]⟩
  have eq : m^2 = Nat.ofDigits b [0,0,1,1] := by
    simp only [m, Nat.ofDigits]
    calc
      (b*k)^2 = b^2 * k^2 := by ring
      _ = b^2 * (b+1) := by rw [hsq]
      _ = _ := by ring
  have list_digits : Nat.digits b (m^2) = [0,0,1,1] := by
    rw [eq, Nat.digits_ofDigits b (by omega)]
    · simp [show 0 < b by omega, show 1 < b by omega]
    · simp_all
  have hbm : b ≤ m := by dsimp [m]; nlinarith
  refine ⟨hodd,bf,hev,Nat.pow_le_pow_left hbm 2,?_⟩
  rw [list_digits]
  decide

end AvaglianoSquare

#print axioms AvaglianoSquare.odd_prime_base_witness_for_even_square
#print axioms AvaglianoSquare.three_witnesses_special_squares
#print axioms AvaglianoSquare.admissible_odd_prime_base_iff
#print axioms AvaglianoSquare.composite_odd_base_family
