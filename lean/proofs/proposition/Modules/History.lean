import Mathlib
namespace Delta
def readAt (h d : ℕ) := h / 32768^d % 32768
def push (h v : ℕ) := v + 32768*(h % 32768^511)

theorem readZero (h v : ℕ) (hv : v < 32768) : readAt (push h v) 0 = v := by
  unfold push readAt
  rw [pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hv]

theorem readSucc (h v d : ℕ) (hv : v < 32768) (hd : d < 511) :
    readAt (push h v) (d+1) = readAt h d := by
  unfold readAt push
  rw [pow_succ' 32768 d,← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by decide),
    Nat.div_eq_of_lt hv,zero_add]
  have aux (a : ℕ) :
      a / 32768^d % 32768 = (a % 32768^(d+1)) / 32768^d := by
    rw [pow_succ]
    exact (Nat.mod_mul_right_div_self _ _ _).symm
  rw [aux,aux h,Nat.mod_mod_of_dvd _ (pow_dvd_pow 32768 hd)]

def Saved (a : ℕ → ℕ) (n h : ℕ) : Prop :=
  ∀ j < n, n - 1 - j < 512 → readAt h (n-1-j) = a j

theorem savedStep {a : ℕ → ℕ} {n h : ℕ} (g : Saved a n h) (hv : a n < 32768) :
    Saved a (n+1) (push h (a n)) := by
  intro j hj r
  by_cases e : j = n
  · subst j
    simpa using readZero h (a n) hv
  rw [show n+1-1-j = n-1-j+1 by omega,readSucc h _ _ hv (by omega)]
  exact g j (by omega) (by omega)

def Taken (a : ℕ → ℕ) (n seen : ℕ) : Prop :=
  ∀ v : ℕ, 0 < v → (seen.testBit v = true ↔ ∃ j < n, a j = v)

theorem takenStep {a : ℕ → ℕ} {n seen : ℕ} (g : Taken a n seen) :
    Taken a (n+1) (seen ||| 2^a n) := by
  intro v hv
  rw [Nat.testBit_or,Bool.or_eq_true,g v hv,Nat.testBit_two_pow,decide_eq_true_eq]
  constructor
  · rintro (⟨j,h,e⟩|e)
    · exact ⟨j,by omega,e⟩
    · exact ⟨n,by omega,e⟩
  · rintro ⟨j,h,e⟩
    by_cases l : j < n
    · exact Or.inl ⟨j,l,e⟩
    · exact Or.inr ((show j = n by omega) ▸ e)
end Delta
