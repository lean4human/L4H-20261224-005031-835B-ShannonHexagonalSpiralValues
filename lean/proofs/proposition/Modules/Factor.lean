import Mask
namespace Delta
def cap (x : ℕ) := if x < 5 then 1 else if x < 25 then 4 else if x < 289 then 16 else if x < 4225 then 64 else if x < 66049 then 256 else 600

def check (x : ℕ) := decide (2 ≤ x ∧ x < (cap x + 1)^2 ∧ Nat.gcd x (cap x).factorial = 1)

theorem checked (x : ℕ) (h : check x = true) : Nat.Prime x := by
  obtain ⟨a,b,c⟩ := of_decide_eq_true h
  by_contra notp
  have u := Nat.minFac_sq_le_self (by omega : 0 < x) notp
  have p := Nat.minFac_prime (by omega : x ≠ 1)
  have d : x.minFac ≤ cap x := by
    by_contra! e
    have := Nat.pow_le_pow_left e 2
    nlinarith
  have dv := Nat.dvd_gcd (Nat.minFac_dvd x) (Nat.dvd_factorial p.pos d)
  rw [c] at dv
  exact p.not_dvd_one dv

def union (v : ℕ) : List ℕ → ℕ
| [] => 0
| p::ps => stripes p (v/p+1) ||| union v ps

theorem covered {v i : ℕ} (lt : i < v) (ps : List ℕ)
    (all : ps.all check = true) (g : 1 < Nat.gcd i ps.prod) :
    (union v ps).testBit i = true := by
  obtain ⟨q,hq,d⟩ := Nat.exists_prime_and_dvd (ne_of_gt g)
  have di := d.trans (Nat.gcd_dvd_left _ _)
  have dp := d.trans (Nat.gcd_dvd_right _ _)
  clear d g
  induction ps with
  | nil =>
    rw [List.prod_nil] at dp
    exact (hq.not_dvd_one dp).elim
  | cons p ps ih =>
    rw [List.all_cons,Bool.and_eq_true] at all
    rw [List.prod_cons] at dp
    rw [union,Nat.testBit_or,Bool.or_eq_true]
    rcases hq.dvd_mul.mp dp with e|e
    · left
      have pr := checked p all.1
      have he := ((Nat.dvd_prime pr).mp e).resolve_left hq.ne_one
      subst q
      apply (stripeBit pr.pos ?_).mpr di
      exact lt.trans (by rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul pr.pos).mp (Nat.lt_succ_self _))
    exact Or.inr (ih all.2 e)
end Delta
