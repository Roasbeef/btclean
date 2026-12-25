import BtcLean.Impl.ISA.MultisigMarks
import BtcLean.Impl.ISA.RV64.MultisigWalked

/-!
  # The marks in the signature records of btcd's RV64 opcodeCheckMultiSig

  After the parser of the signature returned, the walk writes its answer to
  byte 24 of the record and sets byte 25.

  Checked claims:
  * The two stores keep the memory facts of the walk.
-/

namespace BtcLean.Impl.ISA.RV64.Multisig

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Multisig (Call Item marked marked_changes)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {H : GoHeap} {I : Word → Prop} {sp keys sigs src rec bit : Word}
  {depth cap cost i : Nat} {c : Call} {flags : Script.Flags} {code : List UInt8}
  {start m : Memory} {l : List (Nat × Word)} {recs : List Word} {x : Item}

/-- The marks of a signature that the walk has just parsed. -/
theorem Walked.mark
    (h : Walked p H I sp depth c flags start keys sigs recs src cap code cost l m)
    (above : Above l = true) (at_ : recs[i]? = some rec) (sig : c.sigs.reverse[i]? = some x)
    (fine : Spend.derFault flags x.bytes = none)
    (value : bit = if Spend.signatureParses x.bytes.dropLast then 1 else 0) :
    Walked p H I sp depth c flags start keys sigs recs src cap code cost l (marked m rec bit) := by
  have mem := List.mem_of_getElem? at_
  obtain ⟨paused, spent⟩ := h.paused.stored (heap := marked m rec bit) (h.tables.blocks rec mem)
    marked_changes above
  refine ⟨paused, h.tables.mark at_ sig fine ?_ spent,
    h.coded.keep spent (.single (h.coded.clear rec mem))⟩
  rw [value]
  split <;> rfl

end BtcLean.Impl.ISA.RV64.Multisig
