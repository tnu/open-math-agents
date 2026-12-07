import OMAReductions.R_oeis_a002385_R3

/-!
Use a decimal power below the cutoff to split Chebyshev's prime sum.
This gives separate bounds for equal-length ranks and ranks two digits shorter.
-/
namespace OMA.R_oeis_a002385_R3_H1_R1

open Finset OMA.S_oeis_a002385

private lemma primeCard_le (x y : ℕ) :
    ((Nat.primesLE x).filter (· ≤ y)).card ≤ y := by
  calc
    _ ≤ (Finset.Icc 1 y).card := by
      apply Finset.card_le_card
      intro p hp
      exact Finset.mem_Icc.mpr
        ⟨(Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1).one_le,
          (Finset.mem_filter.mp hp).2⟩
    _ = y := by simp

private lemma primeCount_le (x : ℕ) : x.primeCounting ≤ x := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  have hfilter : (Nat.primesLE x).filter (· ≤ x) = Nat.primesLE x :=
    Finset.filter_eq_self.mpr fun _ hp => Nat.le_of_mem_primesLE hp
  simpa only [hfilter] using primeCard_le x x

private lemma primeSumBound (x y : ℕ) (hy : 1 ≤ y) :
    (x.primeCounting : ℝ) * Real.log y ≤
      Real.log 4 * (x : ℝ) + (y : ℝ) * Real.log y := by
  have ly : 0 ≤ Real.log (y : ℝ) := Real.log_nonneg (by exact_mod_cast hy)
  calc
    _ = ∑ p ∈ Nat.primesLE x, Real.log (y : ℝ) := by
      simp [Nat.primesLE_card_eq_primeCounting, nsmul_eq_mul]
    _ ≤ ∑ p ∈ Nat.primesLE x,
          (Real.log (p : ℝ) + if p ≤ y then Real.log (y : ℝ) else 0) := by
      apply Finset.sum_le_sum
      intro p hp
      split_ifs with h
      · exact le_add_of_nonneg_left (Real.log_natCast_nonneg p)
      · rw [add_zero]
        exact Real.log_le_log (by exact_mod_cast (Nat.zero_lt_of_lt hy))
          (by exact_mod_cast (le_of_lt (lt_of_not_ge h)))
    _ = Chebyshev.theta (x : ℝ) +
          (((Nat.primesLE x).filter (· ≤ y)).card : ℝ) * Real.log y := by
      rw [Finset.sum_add_distrib, Chebyshev.theta_eq_sum_primesLE_log, ← Finset.sum_filter]
      simp [nsmul_eq_mul]
    _ ≤ _ := add_le_add (Chebyshev.theta_le_log4_mul_x (by positivity))
      (mul_le_mul_of_nonneg_right (by exact_mod_cast primeCard_le x y) ly)

private lemma logFourBound : Real.log 4 ≤ (53 / 88 : ℝ) * Real.log 10 := by
  have h := Real.log_le_log (by positivity : 0 < (4 : ℝ)^88)
    (by norm_num : (4 : ℝ)^88 ≤ (10 : ℝ)^53)
  rw [Real.log_pow, Real.log_pow] at h
  norm_num at h
  linarith

private lemma primeCountPower (d r : ℕ) (hr : r ≤ d)
    (hcrit : 53 * 10^r < 8712 * (d-r)) :
    (10^d : ℕ).primeCounting < 100 * 10^(d-r) := by
  let y : ℕ := 10^(d-r)
  have hy : 0 < (y : ℝ) := by dsimp [y]; positivity
  have hlog : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hlogy : Real.log (y : ℝ) = ((d-r : ℕ) : ℝ) * Real.log 10 := by
    simp only [y, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hcrit' : (53 / 88 : ℝ) * 10^r < 99 * ((d-r : ℕ) : ℝ) := by
    have h := (show (53 : ℝ) * 10^r < 8712 * ((d-r : ℕ) : ℝ) by
      exact_mod_cast hcrit)
    linarith
  have hscale : ((10^d : ℕ) : ℝ) = (y : ℝ) * 10^r := by
    simp only [y, Nat.cast_pow, Nat.cast_ofNat, ← pow_add, Nat.sub_add_cancel hr]
  have hbound := primeSumBound (10^d) y (by exact_mod_cast hy)
  have hupper := mul_le_mul_of_nonneg_right logFourBound
    (show 0 ≤ ((10^d : ℕ) : ℝ) by positivity)
  by_contra! hfail
  have hfail' : 100 * (y : ℝ) ≤ ((10^d : ℕ).primeCounting : ℝ) := by
    exact_mod_cast hfail
  have hposy : 0 < y := by exact_mod_cast hy
  have hyle : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hposy)
  have hlower := mul_le_mul_of_nonneg_right hfail' (Real.log_nonneg hyle)
  have hstrict := mul_lt_mul_of_pos_right hcrit' (mul_pos hy hlog)
  rw [hscale, hlogy] at hbound
  rw [hscale] at hupper
  rw [hlogy] at hlower
  nlinarith only [hbound, hupper, hlower, hstrict]

private lemma oddLength {p : ℕ} (hp : IsPalindromicPrime p) (hgt : 11 < p) :
    Odd (Nat.digits 10 p).length := by
  rcases Nat.even_or_odd (Nat.digits 10 p).length with he | ho
  · have hd := Nat.eleven_dvd_of_palindrome hp.2 he
    have heq := (hp.1.dvd_iff_eq (by decide : (11 : ℕ) ≠ 1)).mp hd
    omega
  · exact ho

private lemma rank_short {p d r : ℕ} (hd : (Nat.digits 10 p).length = d)
    (hr : r ≤ d) (hcrit : 53 * 10^r < 8712 * (d-r)) :
    (Nat.digits 10 p.primeCounting).length ≤ (d-r)+2 := by
  have hp : p < 10^d := hd ▸ Nat.lt_base_pow_length_digits (by decide)
  have upper := (Nat.monotone_primeCounting hp.le).trans_lt (primeCountPower d r hr hcrit)
  apply (Nat.digits_length_le_iff (by decide : 1 < (10 : ℕ)) _).2
  simpa only [pow_add, Nat.mul_comm, show (10 : ℕ)^2 = 100 by decide] using upper

/-- Equal lengths can only occur through nine digits. -/
def H1 : Prop :=
  ∀ p : ℕ, 100 ≤ p → (Nat.digits 10 p).length < 10 →
    (Nat.digits 10 p.primeCounting).length = (Nat.digits 10 p).length →
    ¬ (IsPalindromicPrime p ∧ IsPalindromicPrime p.primeCounting)

/-- The two-digit gap can only occur below 614 digits. -/
def H2 : Prop :=
  ∀ p : ℕ, 100 ≤ p → (Nat.digits 10 p).length < 614 →
    (Nat.digits 10 p.primeCounting).length + 2 = (Nat.digits 10 p).length →
    ¬ (IsPalindromicPrime p ∧ IsPalindromicPrime p.primeCounting)

theorem main : H1 → H2 → OMA.R_oeis_a002385_R3.H1 := by
  intro same two p hp _ hgap both
  let d := (Nat.digits 10 p).length
  let e := (Nat.digits 10 p.primeCounting).length
  have hlt : p < 10^d := Nat.lt_base_pow_length_digits (by decide)
  have he : e ≤ d := (Nat.digits_length_le_iff (by decide : 1 < (10 : ℕ)) _).2
    ((primeCount_le p).trans_lt hlt)
  obtain ⟨a, ha⟩ := oddLength both.1 (by omega)
  have rank_gt : 11 < p.primeCounting :=
    (by decide +kernel : 11 < Nat.primeCounting 100).trans_le (Nat.monotone_primeCounting hp)
  obtain ⟨b, hb⟩ := oddLength both.2 rank_gt
  change d = _ at ha
  change e = _ at hb
  change d ≤ e + 2 at hgap
  have hgaps : e = d ∨ e + 2 = d := by omega
  rcases hgaps with h | h
  · have hd : d < 10 := by
      by_contra! hlarge
      have hcrit : 53 * 10^3 < 8712 * (d-3) := by norm_num; omega
      have hs := rank_short (p := p) (d := d) (r := 3) rfl (by omega) hcrit
      change e ≤ _ at hs
      omega
    exact same p hp hd h both
  · have hd : d < 614 := by
      by_contra! hlarge
      have hcrit : 53 * 10^5 < 8712 * (d-5) := by norm_num; omega
      have hs := rank_short (p := p) (d := d) (r := 5) rfl (by omega) hcrit
      change e ≤ _ at hs
      omega
    exact two p hp hd h both

end OMA.R_oeis_a002385_R3_H1_R1


