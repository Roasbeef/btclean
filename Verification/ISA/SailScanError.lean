import SailError
import BtcLean.Impl.ISA.RV64.ScanRejected

/-!
  # The malformed RV64 OP_SUCCESS scan in lockstep with Sail

  The scanner calls Next for every ordinary token before the truncated
  push. The malformed path admits exactly two runtime responses and
  pairs all other instructions, including both trampoline jumps.

  Checked claims:
  * The failed read occurs at the script cursor reached by the linked
    scanner and all successful calls to Next.
  * Sail reaches both Go helpers and then retires the false return to
    the caller with the original script and published error intact.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Tokenizer (ScriptView)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {sp : Word} {bytes : List UInt8}
  {protect : Word → Prop} {respond : State → Option State}

/-- The malformed scan executes the scanner, Next and both trampolines. -/
def ScanErrorImages (addr : Word) (code : Array (BitVec 8)) : Prop :=
  (addr = btcdRV64ScanBase ∧ code = btcdRV64Scan) ∨ ErrorImages addr code

private theorem scan_fetches : everyHalfword btcdRV64Scan 0
    (btcdRV64Scan.size / 2) = true := by decide +kernel

private theorem scan_gap : Gapped ScanErrorImages := by
  rintro a left b right (⟨rfl, rfl⟩ | ha) (⟨rfl, rfl⟩ | hb)
  · exact .inl ⟨rfl, rfl⟩
  · rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact .inr (by decide +kernel)
  · rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact .inr (by decide +kernel)
  · exact error_gap _ _ _ _ ha hb

private theorem narrowerScan (h : Scan.Access p sp (r 27) (r 10) bytes) :
    Scan.Access (withinImages p ScanErrorImages) sp (r 27) (r 10) bytes :=
  ⟨member_access (.inl ⟨rfl, rfl⟩) h.scan, member_access (.inr (.inl ⟨rfl, rfl⟩)) h.next,
    h.read, h.write, h.aligned, h.spill, h.reload, h.separate, h.code, h.tables,
    h.guard, h.safe, h.barrier, h.flag, h.lookup, h.opcode, h.hit⟩

/-- A malformed independent scan returns zero with its precise failed
cursor, two runtime responses and boxed error. All fetched instructions
through the final caller return retire in Sail on ordinary user RAM. -/
theorem paired_scan_malformed (ramOK : UserRAM p)
    (access : Scan.Access p sp (r 27) (r 10) bytes)
    (layout : Scan.Layout protect p.readable m sp (r 10) (r 27) bytes.length)
    (error : ∀ op, Next.ErrorAccess p sp op)
    (stack : r 2 = sp + 104) (size : r 11 = word bytes.length) (even : r 1 &&& ~~~1 = r 1)
    (disabled : readLE m btcdRV64Barrier 4 = 0)
    (contents : ∀ (i : Nat) (hi : i < bytes.length), m (r 10 + word i) = bytes[i].toBitVec)
    (bound : bytes.length < 2 ^ 31) (fits : bytes.length ≤ (r 12).toNat)
    (limit : (r 12).toNat < 2 ^ 63) (invalid : Script.OpSuccessScan.scan bytes = .malformed)
    (runtime : Scan.Runtime respond protect p.readable sp (r 1) (r 10) (r 27) bytes (r 12).toNat m) :
    ∃ (i : Nat) (_hi : i < bytes.length) (why : PushFailure) (active s u : State),
      Script.Token.read bytes[i] (bytes.drop (i + 1)) = none ∧
      Relation.ReflTransGen (PairedIn p ScanErrorImages) ⟨btcdRV64ScanBase, r, m⟩ active ∧
      active.pc = btcdRV64NextBase ∧
      active.regs 10 = sp + 16 ∧
      ScriptView active.mem (sp + 16) (r 10) bytes i ∧
      FailedAt active.mem (r 10) bytes[i] i bytes.length why ∧
      Relation.ReflTransGen (PairedIn p ScanErrorImages) active s ∧
      Next.ConcatArgs s.mem (Next.frame sp) (r 27) bytes[i] why s.regs ∧
      PairedError p ScanErrorImages protect respond why s u ∧
      PairedReturnIn p ScanErrorImages u (Scan.MalformedResult protect p.readable sp r m bytes active s) := by
  obtain ⟨loaded, stable⟩ := error_loaded access.next (error 0) layout.next
  have code : Loaded p ScanErrorImages m := by
    rintro a image (⟨rfl, rfl⟩ | mem)
    · exact ⟨access.scan, layout.scan, _, scan_fetches⟩
    · exact loaded _ _ mem
  have safe : Protected protect ScanErrorImages := by
    rintro a image (⟨rfl, rfl⟩ | mem)
    · exact layout.protectedScan
    · exact stable _ _ mem
  have service : Scan.Runtime (preserving protect respond) protect p.readable sp
      (r 1) (r 10) (r 27) bytes (r 12).toNat m := by
    intro suffix args heap link stack tok tg ready
    exact preserving_runtime (runtime suffix args heap link stack tok tg ready)
  obtain ⟨i, hi, why, active, s, u, failed, start, pc, tok, view, reason, path, actual, calls, ret⟩ :=
    Scan.returns_malformed (narrowerScan access) layout
      (fun op => narrowerError (fun _ _ mem => .inr mem) (error op)) stack size even
      disabled contents bound fits limit invalid service
  have call : s.pc = btcdRV64ConcatString4Base := by
    obtain ⟨_, _, dest, _⟩ := calls
    exact dest
  have prefixRun := paired_segment ramOK scan_gap code start (by rw [pc]; decide)
  have current := code.after start
  have run := paired_segment ramOK scan_gap current path (by rw [call]; decide)
  obtain ⟨paired, mapped⟩ := paired_error ramOK scan_gap (current.after path) safe calls
  exact ⟨i, hi, why, active, s, u, failed, prefixRun, pc, tok, view, reason, run, actual,
    paired,
    paired_end ramOK scan_gap mapped ret⟩

#assert_axioms BtcLean.Impl.ISA.RV64.Scan.reach_malformed
#assert_axioms BtcLean.Impl.ISA.RV64.Scan.returns_malformed
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.paired_scan_malformed

end BtcLean.Impl.ISA.RV64.SailCheck
