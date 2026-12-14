import SailTrace
import BtcLean.Impl.ISA.RV64.ScanChecked

/-!
  # The linked RV64 OP_SUCCESS scanner in lockstep with Sail

  Restrict execution to the scanner and Next. No runtime response
  is required on a path that reaches OP_SUCCESS or exhaustion
  without a malformed read and has the write barrier disabled.

  Checked claims:
  * Sail agrees at every checked halfword in both images.
  * On ordinary user RAM, the linked scanner and all nested calls
    retire in Sail with identical PC, registers and memory.
  * The return is one exactly when the Lean scan finds OP_SUCCESS,
    including a hit before an unparsed suffix.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

/-- The scanner and the linked tokenizer supply every fetched byte. -/
def ScanImages (addr : Word) (code : Array (BitVec 8)) : Prop :=
  (addr = btcdRV64ScanBase ∧ code = btcdRV64Scan) ∨
    (addr = btcdRV64NextBase ∧ code = btcdRV64Next)

private theorem scan_fetches : everyHalfword btcdRV64Scan 0
    (btcdRV64Scan.size / 2) = true := by decide +kernel

private theorem next_fetches : everyHalfword btcdRV64Next 0
    (btcdRV64Next.size / 2) = true := by decide +kernel

private theorem scan_separate : Separated ScanImages := by
  rintro a left b right (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  all_goals first | exact .inl ⟨rfl, rfl⟩ | exact .inr (by decide +kernel)

variable {p : Permissions} {m : Memory} {r : Nat → Word} {sp : Word} {bytes : List UInt8}

private theorem narrowerScan (h : Scan.Access p sp (r 27) (r 10) bytes) :
    Scan.Access (withinImages p ScanImages) sp (r 27) (r 10) bytes :=
  ⟨member_access (.inl ⟨rfl, rfl⟩) h.scan, member_access (.inr ⟨rfl, rfl⟩) h.next,
    h.read, h.write, h.aligned, h.spill, h.reload, h.separate, h.code, h.tables,
    h.guard, h.safe, h.barrier, h.flag, h.lookup, h.opcode, h.hit⟩

/-- On ordinary user RAM the linked ScriptHasOpSuccess returns through
Sail with exactly the independent scan verdict for every input that
reaches OP_SUCCESS or exhaustion before a failed read. -/
theorem paired_scan (ramOK : UserRAM p) (access : Scan.Access p sp (r 27) (r 10) bytes)
    (scan : Mapped btcdRV64ScanBase btcdRV64Scan m)
    (next : Mapped btcdRV64NextBase btcdRV64Next m)
    (stack : r 2 = sp + 104) (size : r 11 = word bytes.length) (even : r 1 &&& ~~~1 = r 1)
    (room : (readLE m (r 27 + 16) 8).toNat < sp.toNat)
    (disabled : readLE m btcdRV64Barrier 4 = 0)
    (contents : ∀ (i : Nat) (hi : i < bytes.length), m (r 10 + word i) = bytes[i].toBitVec)
    (live : LiveTables m btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase)
    (bound : bytes.length < 2 ^ 31) (fits : bytes.length ≤ (r 12).toNat)
    (limit : (r 12).toNat < 2 ^ 63) (valid : Script.OpSuccessScan.scan bytes ≠ .malformed) :
    PairedReturnIn p ScanImages ⟨btcdRV64ScanBase, r, m⟩
      (Scan.CheckedResult sp r m bytes) := by
  apply paired_images ramOK scan_separate _ (Scan.returns_checked (narrowerScan access)
    scan next stack size even room disabled contents live bound fits limit valid)
  rintro a code (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · exact ⟨access.scan, scan, _, scan_fetches⟩
  · exact ⟨access.next, next, _, next_fetches⟩

#assert_axioms BtcLean.Impl.ISA.RV64.Scan.returns_checked
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.paired_scan

end BtcLean.Impl.ISA.RV64.SailCheck
