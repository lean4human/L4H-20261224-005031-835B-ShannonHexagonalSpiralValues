import Target
import Mathlib
namespace Hex
open scoped Classical

theorem consecutive (n : ℕ) : hexTouch (n+1) n := by
  unfold hexTouch
  rw [hexPlace]
  generalize hexPlace n = p
  obtain ⟨x,y⟩ := p
  dsimp only
  split_ifs <;> simp

def legal (n : ℕ) (f : ∀ j, j < n → ℕ) (v : ℕ) :=
  0 < v ∧ (∀ j (h : j < n), f j h ≠ v) ∧
  ∀ j (h : j < n), hexTouch n j → 1 < Nat.gcd v (f j h)

noncomputable def pick (n : ℕ) (f : ∀ j, j < n → ℕ) :=
  if h : ∃ v, legal n f v then Nat.find h else 2

noncomputable def path (n : ℕ) : ℕ :=
  if n = 0 then 2 else pick n (fun j _ => path j)
termination_by n

theorem picked (n : ℕ) (f : ∀ j, j < n → ℕ) (big : ∀ j (h : j < n), 1 < f j h) :
    IsLeast {v | legal n f v} (pick n f) := by
  let m := (Finset.univ : Finset (Fin n)).sup (fun i => f i i.isLt)
  have l (j : ℕ) (h : j < n) : f j h ≤ m :=
    Finset.le_sup (f := fun i : Fin n => f i i.isLt) (Finset.mem_univ ⟨j,h⟩)
  have u : ∃ v, legal n f v := by
    have gt := (Nat.lt_succ_self m).trans_le (Nat.self_le_factorial (m+1))
    refine ⟨(m+1).factorial,Nat.factorial_pos _,fun j h => ne_of_lt ((l j h).trans_lt gt),?_⟩
    intro j h _
    have d := Nat.dvd_factorial (Nat.zero_lt_of_lt (big j h)) ((l j h).trans (Nat.le_succ m))
    rw [Nat.gcd_comm,Nat.gcd_eq_left d]
    exact big j h
  rw [pick,dite_eq_left u]
  exact ⟨Nat.find_spec u,fun _ h => Nat.find_min' u h⟩

theorem big (n : ℕ) : 1 < path n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [path]
    split
    · decide
    · rename_i hn
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      have g := (picked _ (fun j _ => path j) ih).1
      exact (g.2.2 m (Nat.lt_succ_self _) (consecutive m)).trans_le
        (Nat.le_of_dvd g.1 (Nat.gcd_dvd_left _ _))

theorem rules : hexRules path := by
  refine ⟨by rw [path,ite_eq_left rfl],?_⟩
  intro n h
  have e : path n = pick n (fun j _ => path j) := by
    rw [path,ite_eq_right (Nat.ne_of_gt h)]
  rw [e]
  exact picked n (fun j _ => path j) (fun j _ => big j)
end Hex
