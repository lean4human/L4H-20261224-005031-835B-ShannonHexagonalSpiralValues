import Target
import Mathlib
namespace Hex

abbrev Point := ℤ × ℤ

def key (x y : ℤ) : Point :=
  if x > 0 ∧ y < 0 ∧ x + y > 0 then (x, x+y)
  else if x > 0 ∧ y ≥ 0 then (x+y, x+2*y)
  else if x ≤ 0 ∧ x+y > 0 then (y, 2*y-x)
  else if x < 0 ∧ y > 0 then (-x, -4*x-y)
  else if x < 0 then (-x-y, -4*x-5*y)
  else (-y, -5*y+x)
def base (r : ℤ) : ℤ := 3*r*(r-1)
def addr (x y : ℤ) : ℤ := let k := key x y; base k.1 + k.2
def index (x y : ℤ) := (addr x y).toNat

theorem bounds (x y : ℤ) :
    let k := key x y
    0 ≤ k.1 ∧ (k.1 = 0 ∧ k.2 = 0 ∨ 0 < k.2 ∧ k.2 ≤ 6*k.1) := by
  simp only [key]
  split_ifs <;> simp only <;> omega

theorem origin (x y : ℤ) : 0 ≤ addr x y := by
  obtain ⟨r,h⟩ := bounds x y
  have aux (n : ℤ) : 0 ≤ base n := by
    unfold base
    by_cases a : 1 ≤ n
    · have := mul_nonneg (by omega : 0 ≤ 3*n) (by omega : 0 ≤ n-1)
      exact this
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have := aux (key x y).1
  unfold addr
  dsimp only
  omega

theorem ltRing (x y u v : ℤ) (h : (key x y).1 < (key u v).1) :
    addr x y < addr u v := by
  obtain ⟨r,hr⟩ := bounds x y
  obtain ⟨s,hs⟩ := bounds u v
  have m := mul_nonneg (by omega : 0 ≤ (key u v).1 - (key x y).1 - 1)
    (by omega : 0 ≤ (key u v).1 + (key x y).1)
  have a : (key x y).2 ≤ 6*(key x y).1 := by omega
  have b : 0 < (key u v).2 := by omega
  simp only [addr,base]
  nlinarith only [a,b,m]

theorem keyInj (x y u v : ℤ) (h : key x y = key u v) : (x,y) = (u,v) := by
  simp only [key] at h
  split_ifs at h <;> simp only [Prod.mk.injEq] at * <;> omega

theorem idxInj {x y u v : ℤ} (e : index x y = index u v) : (x,y) = (u,v) := by
  have h : addr x y = addr u v := by
    have := origin x y
    have := origin u v
    unfold index at e
    omega
  rcases lt_trichotomy (key x y).1 (key u v).1 with t|t|t
  · exact (ne_of_lt (ltRing x y u v t) h).elim
  · apply keyInj
    apply Prod.ext t
    simp only [addr,t] at h
    omega
  · exact (ne_of_lt (ltRing u v x y t) h.symm).elim

def next (x y : ℤ) : Point :=
    if x > 0 ∧ y < 0 ∧ x + y > 0 then (x, y + 1)
    else if x > 0 ∧ y ≥ 0 then (x - 1, y + 1)
    else if x ≤ 0 ∧ x + y > 0 then (x - 1, y)
    else if x < 0 ∧ y > 0 then (x, y - 1)
    else if x < 0 then (x + 1, y - 1)
    else (x + 1, y)

theorem move (x y : ℤ) :
    let z := next x y
    addr z.1 z.2 = addr x y + 1 := by
  have h :
      let z := next x y
      let k := key x y
      key z.1 z.2 = (k.1,k.2+1) ∨
        (k.2 = 6*k.1 ∧ key z.1 z.2 = (k.1+1,1)) := by
    simp only [next]
    split_ifs <;> simp only [key] <;> split_ifs <;> simp only [Prod.mk.injEq,true_and] <;> try omega
  simp only [addr,base]
  rcases h with e|⟨l,e⟩
  · rw [e]
    ring
  · rw [e,l]
    ring

theorem atIndex (n : ℕ) : index (hexPlace n).1 (hexPlace n).2 = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [hexPlace]
    generalize hexPlace n = p at *
    rcases p with ⟨x,y⟩
    change (addr (next x y).1 (next x y).2).toNat = _
    rw [move]
    change (addr x y).toNat = n at ih
    have := origin x y
    omega
end Hex
