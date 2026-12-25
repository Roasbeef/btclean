import BtcLean.Impl.ISA.Direct

/-!
# The copies of the list code in verifyWitnessProgram of btcd

The function puts the witness script on the list of the engine, and it moves the
witness items to the stack. The Go compiler has made three copies of this code, one
for a key hash, one for a script hash and one for a tapscript. They differ in their
offsets and in the slots of the frame.

Checked claims: `keySite`, `hashSite` and `tapSite` name the offsets of the copies.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessStart

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The offsets of one copy of the code. The first four are places in the
function, and the next three are the slots of the new script. -/
structure ListSite where
  /-- The code starts here. -/
  parsed : Nat
  /-- growslice returns to this place. -/
  back : Nat
  /-- The list has room at this place. -/
  room : Nat
  /-- setStack returns to this place. -/
  done : Nat
  /-- The slot of the pointer to the script. -/
  ptr : Nat
  /-- The slot of its length. -/
  len : Nat
  /-- The slot of its capacity. -/
  cap : Nat
  /-- The slot of the number of items. -/
  num : Nat
  /-- The code takes this from the number. -/
  less : Nat
  /-- It first tests the answer of the parser. -/
  asks : Bool
  /-- Other known words of the frame. -/
  more : List (Nat × Word)

/-- The copy for the key hash script. -/
def keySite : ListSite := ⟨128, 168, 206, 286, 240, 184, 192, 408, 0, true, []⟩

/-- The copy for a witness script. -/
def hashSite : ListSite := ⟨688, 728, 766, 850, 232, 160, 176, 408, 1, true, []⟩

/-- The copy for a tapscript, with `n` items for the stack. -/
def tapSite (n : Nat) : ListSite :=
  ⟨2728, 2764, 2802, 2884, 224, 152, 168, 200, 0, false, [(200, word n)]⟩

end BtcLean.Impl.ISA.RV64.WitnessStart
