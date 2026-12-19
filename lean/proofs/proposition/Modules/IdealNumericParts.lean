import IdealNumericData

namespace SunIdealNumeric

def advance (n : Nat) : Nat → Nat → Nat
  | 0, lo => lo
  | fuel+1, lo =>
    if lo > n then lo else
      advance n fuel (n/(n/lo)+1)

theorem blocks_stop (F G : Nat → Int) (n fuel lo : Nat) (h : lo > n) :
    blocks F G n fuel lo = 0 := by
  cases fuel <;> simp [blocks,h]

theorem blocks_append (F G : Nat → Int) (n a b lo : Nat) :
    blocks F G n (a+b) lo = blocks F G n a lo + blocks F G n b (advance n a lo) := by
  induction a generalizing lo with
  | zero => simp [blocks,advance]
  | succ a ih =>
    rw [Nat.succ_add, blocks, blocks, advance]
    split
    · rename_i h
      simp [blocks_stop F G n b lo h]
    · dsimp only
      rw [ih]
      exact (Int.add_assoc ..).symm

theorem blocks_piece (F G : Nat → Int) (n fuel lo len nextlo : Nat)
    (part rest total : Int)
    (hlen : len ≤ fuel)
    (hNext : advance n len lo = nextlo)
    (hPart : blocks F G n len lo = part)
    (hRest : blocks F G n (fuel-len) nextlo = rest)
    (hSum : part + rest = total) :
    blocks F G n fuel lo = total := by
  have h : len+(fuel-len) = fuel := Nat.add_sub_of_le hlen
  have hh := blocks_append F G n len (fuel-len) lo
  rw [h,hNext,hPart,hRest,hSum] at hh
  exact hh

theorem range_all_combine (p : Nat → Bool) (s a b : Nat)
    (ha : (List.range' s a).all p = true)
    (hb : (List.range' (s+a) b).all p = true) :
    (List.range' s (a+b)).all p = true := by
  rw [← List.range'_append_1, List.all_append, ha, hb]
  rfl

end SunIdealNumeric
