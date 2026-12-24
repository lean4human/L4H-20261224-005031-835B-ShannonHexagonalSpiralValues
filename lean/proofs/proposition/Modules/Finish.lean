import Walk
namespace Delta
open Hex
def start : State := ⟨1,(1,0),2,5⟩

theorem firstValid {a : ℕ → ℕ} (g : hexRules a) : start.Valid a := by
  have e : a 0 = 2 := g.1
  refine ⟨by decide,rfl,?_,?_⟩
  · intro j h _
    change j < 1 at h
    rw [show j = 0 by omega,e]
    rfl
  · intro v hv
    change (5:ℕ).testBit v = true ↔ ∃ j < 1, a j = v
    rw [show (5:ℕ) = 1 ||| 2^2 by decide,Nat.testBit_or,Bool.or_eq_true,
      Nat.testBit_eq_false_of_lt (one_lt_pow₀ (by decide) (by omega : v ≠ 0)),
      Nat.testBit_two_pow,decide_eq_true_eq]
    simp [e]

theorem finish (xs : List ℕ) (t : State) (verifiedAll : Segment start xs t)
    (last : t.n = 20000) {a : ℕ → ℕ} (g : hexRules a) :
    ∀ i : ℕ, i < 20000 → (2::xs)[i]? = some (a i) := by
  obtain ⟨l,r⟩ := verifiedAll
  change t.n = 1 + xs.length at l
  rintro (_|i) hi
  · simp [g.1]
  rw [List.getElem?_cons_succ]
  have h := (r a g (firstValid g)).2 i (by omega)
  change xs[i]? = some (a (1+i)) at h
  rw [Nat.add_comm] at h
  exact h

theorem adjacent : ∀ j : ℕ, j < 10 → (hexTouch 10 j ↔ j = 2 ∨ j = 9) := by
  intro j h
  unfold hexTouch
  interval_cases j <;> decide +kernel

theorem examples {xs : List ℕ} {a : ℕ → ℕ}
    (u : ∀ i : ℕ, i < 20000 → (xs[i]? = some (a i)))
    (h : ∃ tail : List ℕ, xs = 2::4::6::8::10::12::14::16::18::20::15::tail) :
    a 10 = 15 ∧ a 2 = 6 ∧ a 9 = 20 := by
  obtain ⟨tail,rfl⟩ := h
  exact ⟨(Option.some.inj (u 10 (by decide))).symm,
         (Option.some.inj (u 2 (by decide))).symm,
         (Option.some.inj (u 9 (by decide))).symm⟩
end Delta
