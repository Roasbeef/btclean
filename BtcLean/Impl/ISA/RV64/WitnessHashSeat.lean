import BtcLean.Impl.ISA.RV64.WitnessHashModes
import BtcLean.Impl.ISA.RV64.WitnessHashSingle

/-!
  # A state on the way to the three RV64 BIP143 hashes

  The selection keeps the script, the input index, the amount pointer
  and the transaction in callee-saved registers. It changes the three
  hash slots, its spill of the cache pointer, the second hash context
  and the stack below the frame.

  Checked claims:
  * A block that keeps memory preserves the contents of the slots.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.WitnessHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead put put_apply)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash
open BtcLean.Serialize
open ShaReply (argument)
open CoreSha (Service library saved)

set_option maxRecDepth 65536

/-- The ranges changed on the way to the main constructor. -/
def selecting : List (Word × Nat) :=
  [below, (0#64, 8), (176#64, 32), (208#64, 32), (240#64, 32), (368#64, 32), (400#64, 104)]

variable {sp script amt tx : Word} {m : Memory} {g g' b : Nat → Word} {i : Nat} {off off' : Word}
  {t u : State} {h₁ h₂ h₃ : List UInt8}

/-- The routine on the way to the main constructor. -/
structure Seat (sp : Word) (b : Nat → Word) (script amt tx : Word) (i : Nat) (m : Memory)
    (g : Nat → Word) (h₁ h₂ h₃ : List UInt8) (off : Word) (t : State) : Prop
    extends Point sp m (spots sp selecting) g off t where
  /-- S0 holds the script object. -/
  script : g 8 = script
  /-- S1 holds the input index. -/
  index : g 9 = word i
  /-- S3 holds the amount pointer. -/
  amount : g 19 = amt
  /-- S5 holds the transaction. -/
  tx : g 21 = tx
  /-- The platform registers still have their values at entry. -/
  fixed : g 3 = b 3 ∧ g 4 = b 4
  /-- The contents of the three slots. -/
  slots : Slots t.mem sp h₁ h₂ h₃

/-- A block that keeps memory, the four pointers and the platform
registers moves the seat. -/
theorem Seat.move (h : Seat sp b script amt tx i m g h₁ h₂ h₃ off t)
    (point : Point sp m (spots sp selecting) g' off' u) (mem : u.mem = t.mem)
    (same : g' 8 = g 8 ∧ g' 9 = g 9 ∧ g' 19 = g 19 ∧ g' 21 = g 21 ∧ g' 3 = g 3 ∧ g' 4 = g 4) :
    Seat sp b script amt tx i m g' h₁ h₂ h₃ off' u :=
  ⟨point, same.1.trans h.script, same.2.1.trans h.index, same.2.2.1.trans h.amount,
    same.2.2.2.1.trans h.tx,
    ⟨same.2.2.2.2.1.trans h.fixed.1, same.2.2.2.2.2.trans h.fixed.2⟩, mem ▸ h.slots⟩

end BtcLean.Impl.ISA.RV64.Eval.WitnessHash
