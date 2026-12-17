import BtcLean.Script.Pq.Cost.Op
import BtcLean.Script.Pq.Cost.Compressions

/-!
  # What a leaf version charges and forbids

  The choices a proposal makes about resources, as data: the price of each
  kind of signature check, the largest element an opcode may duplicate, and
  whether hashing, copying, scanning and rolling are charged as well.

  `workCharge` turns compressions into weight units at BIP342's own rate:
  50 units buy one BIP340 verification, and one BIP340 verification takes as
  long as 127 SHA-256 compressions in software (the figure of the SHRINCS
  specification).
-/

namespace BtcLean.Script.Pq.Cost

/-- The SHA-256 compressions one BIP340 verification is worth. -/
def schnorrCompressions : Nat := 127

/-- The weight units that pay for a number of compressions at BIP342's rate,
rounded up. -/
def workCharge (compressions : Nat) : Nat :=
  (50 * compressions + schnorrCompressions - 1) / schnorrCompressions

/-- The resource rules of a leaf version. -/
structure Rules where
  /-- What the rule set is. -/
  name : String
  /-- The price of a BIP340 check, in weight units. -/
  schnorr : Nat
  /-- The price of a P-521 check; `none` if the leaf has none. -/
  p521 : Option Nat
  /-- The price of a stateful SHRINCS check at a depth; `none` if the leaf
  has none. -/
  stateful : Option (Nat → Nat)
  /-- The price of a stateless SHRINCS check; `none` if the leaf has none. -/
  stateless : Option Nat
  /-- The largest element an opcode may duplicate. -/
  copyLimit : Nat
  /-- Whether an input remembers the signatures it has verified. -/
  signatureCache : Bool
  /-- Budget units charged per 64-byte block hashed. -/
  hashBlock : Nat
  /-- Budget units charged per byte copied or scanned. -/
  touchByte : Nat
  /-- Budget units charged per stack entry that `OP_ROLL` moves. -/
  rollEntry : Nat

end BtcLean.Script.Pq.Cost
