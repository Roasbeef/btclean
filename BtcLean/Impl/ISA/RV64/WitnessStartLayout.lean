/-!
# The two copies of the list code in verifyWitnessProgram of btcd

The function puts the witness script on the list of the engine, and it moves the
witness items to the stack. The Go compiler has made two copies of this code, one
for a key hash and one for a script hash. They differ in their offsets and in the
slots of the frame.

Checked claims: `keySite` and `hashSite` name the offsets of the two copies.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessStart

/-- The offsets of one copy of the code. The first four are places in the
function, the next three are the slots of the new script, and `less` is the number
of witness items that do not go to the stack. -/
structure ListSite where
  /-- The parser returns to this place. -/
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
  /-- The number of witness items that do not go to the stack. -/
  less : Nat

/-- The copy for the key hash script. -/
def keySite : ListSite := ⟨128, 168, 206, 286, 240, 184, 192, 0⟩

/-- The copy for a witness script. -/
def hashSite : ListSite := ⟨688, 728, 766, 850, 232, 160, 176, 1⟩

end BtcLean.Impl.ISA.RV64.WitnessStart
