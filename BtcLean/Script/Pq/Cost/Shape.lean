import BtcLean.Script.Pq.Cost.Rules

/-!
  # What an honest spend weighs and what it may be charged

  A `Shape` is a spend by the sizes of its witness items, its script and
  the number of branch hashes in its proof. The witness is laid out as the
  base layer's: the items, the script, and a proof of one byte and a 32-byte
  hash per level. Keys carry a one-byte scheme flag and signatures a
  hash-type byte, as CHECKSIGMUX has them.
-/

namespace BtcLean.Script.Pq.Cost

/-- An input's spend, by sizes. -/
structure Shape where
  /-- What is spent. -/
  name : String
  /-- The sizes of the witness items the script consumes. -/
  items : List Nat
  /-- The size of the leaf script. -/
  script : Nat
  /-- The number of levels of the tree above the leaf. -/
  depth : Nat
  /-- The number of signature checks. -/
  checks : Nat
  /-- The SHA-256 compressions of the spend's SHRINCS checks. -/
  compressions : Nat
  /-- The number of P-521 checks. -/
  p521 : Nat

namespace Shape

/-- The size of a witness item with its length prefix. -/
def itemSize (n : Nat) : Nat := (if n < 253 then 1 else 3) + n

/-- The serialized size of the witness. -/
def witness (s : Shape) : Nat :=
  1 + (s.items.map itemSize).sum + itemSize s.script + itemSize (1 + 32 * s.depth)

/-- The weight of an input's 41 non-witness bytes. -/
def inputBase : Nat := 164

/-- The weight of a transaction with this one input and two outputs of 43
bytes. -/
def paymentWeight (s : Shape) : Nat := 550 + s.witness

/-- What the spend is charged when a P-521 check costs `p521` units. -/
def charge (s : Shape) (p521 : Nat) : Nat := workCharge s.compressions + s.p521 * p521

/-- The witness bytes a spender must add to afford the charge when the
budget is the witness plus a grant. -/
def padding (s : Shape) (p521 grant : Nat) : Nat := s.charge p521 - (s.witness + grant)

end Shape

end BtcLean.Script.Pq.Cost
