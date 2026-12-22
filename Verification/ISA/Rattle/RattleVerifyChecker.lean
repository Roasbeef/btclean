import RattleVerifyDecision
import BtcLean.Impl.ISA.X86.VerifySavedPairMethodPublic

/-!
  # The actual CHECKSIG result reaches the guarded return

  A true result owns a byte even when an unexpected witness
  causes the public rejection. Keep the item and the final answer
  as separate values throughout the releases.

  Checked claims:
  * A null result releases only the array.
  * A true signature result releases its payload before the array.
-/

namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word readLE DisjointRead)
open Verify Verify.SequencePool Verify.SequencePool.KeyHash
open Verify.SequencePool.KeyHash.Backup
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open VerifyWitness (sp)
open Core.StackItems (Items)
open StackCopy (DataAllocation)

set_option maxRecDepth 65536

variable {flags : Script.Flags} {ok yes : Bool} {array code ptr address : Word}
  {t main origin target u z done : State} {hash signature key : List UInt8}

/-- The verifier tests the actual top item and releases its main
stack. The last reply and the caller are the two processor states. -/
def CheckerEnd (flags : Script.Flags) (signature key : List UInt8)
    (array : Word) (t back out : State) (code : Word) (yes : Bool) (items : Items) : Prop :=
  ∃ main, VerifiedRoute flags signature key array t main code yes ∧
    DeletedReturn flags yes array items main back out ∧
    Decided (flagRegisters flags) live t.mem sp 0x6000 0x5000 code yes out

/-- The stored null item and the original four-slot capacity survive
the status write. The reply to the array release feeds the same RET. -/
theorem empty_exit
    (path : VerifiedRoute flags signature key array t main code yes)
    (head : Core.Output.Header t.mem (sp + 1984#64) array (array + 24) (array + 96#64))
    (null : readLE t.mem array 8 = 0) (slots : DataAllocation live permissions array 96) :
    ∃ back out, CheckerEnd flags signature key array t back out code yes [] := by
  have route : Routed t.mem main.mem sp (registers 9) code := path.2.2.2
  have cap : readLE main.mem (sp + 2000#64) 8 = array + 96#64 := by
    have limit := head.2.2
    rw [BitVec.add_assoc] at limit
    obtain ⟨_, _, unchanged, spill⟩ := route
    have gap : DisjointRead sp 1968 (sp + 2000#64) 8 :=
      separate (by decide) (by decide) (by decide)
    rw [spill _ _ gap, report_read statusSlot _ _ _ _ (by decide), unchanged]
    exact limit
  have empty : readLE main.mem array 8 = 0 := by
    have kept (a : Word) (k : Nat) (span : Span live a k) : DisjointRead a k array 8 := by
      simpa using (slots.apart span).flip.field 0 8 (by decide)
    have gap : Verify.Outside sp (registers 9) array 8 :=
      ⟨kept _ _ (held (by decide)), fun _ => kept _ _ (held (by decide))⟩
    exact (route.preserved _ _ gap).trans null
  obtain ⟨back, out, released, decided⟩ :=
    (last_empty path.2.2.1 path.2.1 empty cap slots).decision (s := t) route
  exact ⟨back, out, main, path, released, decided⟩

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The result stack owns a one-byte payload exactly when the
signature test succeeds. Either layout executes the guarded return. -/
theorem checker_exit
    (h : VerifiedEval flags hash signature key ptr address array origin target u z done t ok)
    (path : VerifiedRoute flags signature key array t main code yes) :
    ∃ back out, CheckerEnd flags signature key array t back out code yes
      (verifiedPayloads ok) := by
  have item := h.item
  cases ok
  · change Core.Output.Header t.mem array 0 0 0 at item
    exact empty_exit path h.head item.1 h.slots
  change MainStack permissions live t.mem sp array 4 [(Core.SequencePool.payload 2, [1])] at item
  obtain ⟨cap, data⟩ := item.routed path.2.2.2 statusSlot (held (by decide)) fun _ =>
    held (a := registers 9) (by decide)
  have owned : Eval.Payload.Appended permissions live main.mem array 4
      [(Core.SequencePool.payload 2, [1])] := ⟨data, item.storage.2⟩
  obtain ⟨back, out, released, decided⟩ :=
    (last_items path.2.2.1 path.2.1 cap item.nonempty item.fits owned).decision (s := t) path.2.2.2
  exact ⟨back, out, main, path, released, decided⟩

#assert_axioms CheckerEnd
#assert_axioms empty_exit
#assert_axioms checker_exit

end BtcLean.Impl.ISA.X86.Rattle
