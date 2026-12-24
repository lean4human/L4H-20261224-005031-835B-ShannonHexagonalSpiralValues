import Cover
import Neighbors

namespace Delta
open Hex
structure State where
  n : ℕ
  p : Point
  h : ℕ
  seen : ℕ
deriving DecidableEq

def State.Valid (s : State) (a : ℕ → ℕ) : Prop :=
  0 < s.n ∧ hexPlace s.n = s.p ∧ Saved a s.n s.h ∧ Taken a s.n s.seen

def advance (s : State) (v : ℕ) : State :=
  ⟨s.n+1,Hex.next s.p.1 s.p.2,push s.h v,s.seen ||| 2^v⟩

def validStep (s : State) (v : ℕ) (fs : Factors) : Bool :=
  checkRow s.n s.h s.seen v (back s.n s.p) fs

theorem step {a : ℕ → ℕ} (g : hexRules a) {s : State} (e : s.Valid a)
    {v : ℕ} {fs : Factors} (t : validStep s v fs = true) :
    a s.n = v ∧ (advance s v).Valid a := by
  obtain ⟨hn,hp,sv,tk⟩ := e
  obtain ⟨b,lv⟩ := least sv tk t
  have same (w : ℕ) : Fits a (back s.n s.p) w ↔
      ∀ j < s.n, hexTouch s.n j → 1 < Nat.gcd w (a j) := by
    rw [← hp]
    simp only [Fits,back_iff,and_imp]
  have l := g.2 s.n hn
  have eq : a s.n = v := by
    apply Nat.le_antisymm
    · exact l.2 ⟨lv.1.1,lv.1.2.1,(same v).mp lv.1.2.2⟩
    · exact lv.2 ⟨l.1.1,l.1.2.1,(same _).mpr l.1.2.2⟩
  subst v
  exact ⟨rfl,Nat.succ_pos _,by simp only [advance,placeSucc,hp],savedStep sv b,takenStep tk⟩

def verify (goal : State) (s : State) : List ℕ → List Factors → Bool
| [], [] => decide (s = goal)
| v::vs, f::fs => validStep s v f && verify goal (advance s v) vs fs
| _,_ => false

def Segment (s : State) (xs : List ℕ) (t : State) : Prop :=
  t.n = s.n + xs.length ∧ ∀ a : ℕ → ℕ, hexRules a → s.Valid a →
    t.Valid a ∧ ∀ j < xs.length, xs[j]? = some (a (s.n+j))

theorem verified (s : State) (xs : List ℕ) (t : State) (fs : List Factors)
    (h : verify t s xs fs = true) : Segment s xs t := by
  induction xs generalizing s fs with
  | nil =>
    cases fs with
    | nil =>
      have e : s = t := of_decide_eq_true h
      subst t
      exact ⟨rfl,fun _ _ a => ⟨a,by simp⟩⟩
    | cons => simp [verify] at h
  | cons x xs ih =>
    cases fs with
    | nil => simp [verify] at h
    | cons f fs =>
      rw [verify,Bool.and_eq_true] at h
      obtain ⟨len,g⟩ := ih _ _ h.2
      refine ⟨by simp only [advance] at len; rw [List.length_cons]; omega,?_⟩
      intro a ha hs
      obtain ⟨eq,nx⟩ := step ha hs h.1
      obtain ⟨endok,hx⟩ := g _ ha nx
      refine ⟨endok,?_⟩
      intro j hj
      cases j with
      | zero => simp [eq]
      | succ j =>
        rw [List.getElem?_cons_succ,show s.n+j.succ = (advance s x).n+j by simp only [advance]; omega]
        exact hx j (by simpa using hj)

theorem appendSeg {s u t : State} {xs ys : List ℕ} (x : Segment s xs u)
    (y : Segment u ys t) : Segment s (xs++ys) t := by
  obtain ⟨l,g⟩ := x
  obtain ⟨r,h⟩ := y
  refine ⟨by rw [List.length_append]; omega,?_⟩
  intro a ha hs
  obtain ⟨hu,ex⟩ := g a ha hs
  obtain ⟨ht,ey⟩ := h a ha hu
  refine ⟨ht,?_⟩
  intro j hj
  by_cases v : j < xs.length
  · rw [List.getElem?_append_left v,ex j v]
  rw [List.length_append] at hj
  rw [List.getElem?_append_right (by omega),ey _ (by omega),show u.n+(j-xs.length)=s.n+j by omega]
end Delta
