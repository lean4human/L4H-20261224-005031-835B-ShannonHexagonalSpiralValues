import Factor
import History
namespace Delta

abbrev Factors := List (List ℕ)

def checkFac (n h v : ℕ) : List ℕ → Factors → Bool
| [], [] => true
| j::js, ps::fs =>
    decide (j < n ∧ n-1-j < 512 ∧ readAt h (n-1-j) = ps.prod ∧
      1 < Nat.gcd v ps.prod) && ps.all check && checkFac n h v js fs
| _,_ => false

def possible (v : ℕ) : Factors → ℕ
| [] => 2^v-1
| ps::fs => union v ps &&& possible v fs

def Fits (a : ℕ → ℕ) (js : List ℕ) (w : ℕ) :=
  ∀ j ∈ js, 1 < Nat.gcd w (a j)

theorem fit {a : ℕ → ℕ} {n h v : ℕ} (saved : Saved a n h) {js : List ℕ} {fs : Factors}
    (ok : checkFac n h v js fs = true) :
    Fits a js v ∧ ∀ i < v, Fits a js i → (possible v fs).testBit i = true := by
  induction js generalizing fs with
  | nil =>
    cases fs with
    | nil => simp [Fits,possible,Nat.testBit_two_pow_sub_one]
    | cons => simp [checkFac] at ok
  | cons j js ih =>
    cases fs with
    | nil => simp [checkFac] at ok
    | cons ps fs =>
      simp only [checkFac,Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨⟨⟨lt,b,r,g⟩,pr⟩,tail⟩ := ok
      rw [saved j lt b] at r
      obtain ⟨good,all⟩ := ih tail
      constructor
      · intro k hk
        rcases List.mem_cons.mp hk with e|t
        · rw [e,r]; exact g
        exact good k t
      intro i hi adj
      rw [possible,Nat.testBit_and,Bool.and_eq_true]
      refine ⟨covered hi ps pr ?_,all i hi (fun k t => adj k (List.mem_cons_of_mem _ t))⟩
      rw [← r]
      exact adj j (by simp)

def checkRow (n h seen v : ℕ) (js : List ℕ) (fs : Factors) : Bool :=
  decide (0 < v ∧ v < 32768) && !seen.testBit v && checkFac n h v js fs &&
  ((possible v fs ||| seen) == seen)

theorem least {a : ℕ → ℕ} {n h seen v : ℕ} (saved : Saved a n h) (taken : Taken a n seen)
    {js : List ℕ} {fs : Factors} (ok : checkRow n h seen v js fs = true) :
    v < 32768 ∧ IsLeast {i : ℕ | 0 < i ∧ (∀ j < n, a j ≠ i) ∧ Fits a js i} v := by
  simp only [checkRow,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨pos,b⟩,free⟩,m⟩,sub⟩ := ok
  obtain ⟨gd,cov⟩ := fit saved m
  refine ⟨b,⟨pos,?_,gd⟩,?_⟩
  · intro j l e
    have := (taken v pos).mpr ⟨j,l,e⟩
    rw [free] at this; contradiction
  · rintro i ⟨ip,unused,f⟩
    by_contra! hi
    have e : seen.testBit i = true := by
      rw [← sub,Nat.testBit_or,cov i hi f,Bool.true_or]
    obtain ⟨j,l,t⟩ := (taken i ip).mp e
    exact unused j l t
end Delta
