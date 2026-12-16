import SailTrace
import BtcLean.Impl.ISA.RV64.GetOpVector
import BtcLean.Impl.ISA.RV64.ParseComplete

/-!
  # Linked Script token readers in lockstep with RV64 Sail

  The existing checked calls supply every access permission. Apply
  them with executable bytes restricted to each reader's text. The
  caller supplies ordinary user RAM for permitted data accesses.

  Checked claims:
  * Every checkable halfword in Core GetScriptOp and btcd Next
    agrees with Sail, including offsets beyond the linear boundaries.
  * GetScriptOp returns the Lean token result with null output or
    sufficient payload capacity.
  * Next returns false when stopped and publishes the exact token
    for every successful read with its write barrier disabled.
  * checkScriptParses succeeds for every complete version-zero script,
    pairing all calls to Next with Sail on the same mapped memory.
  * Each step through each return retires in Sail with identical state.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.TokenizerImages

set_option maxRecDepth 32768

private theorem reader_fetches : everyHalfword coreRV64GetOp 0 274 = true := by
  decide +kernel

private theorem next_fetches : everyHalfword btcdRV64Next 0 587 = true := by
  decide +kernel

open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.Btcd.RiscV.Tokenizer (Stopped)

variable {p : Permissions} {base : Word} {r : Nat → Word}
  {m : Memory} {data : Word} {bytes : List UInt8}

private theorem narrowerReader (h : GetOp.ReaderAccess p base r m data bytes.length) :
    GetOp.ReaderAccess (withinText p base coreRV64GetOp.size) base r m data bytes.length :=
  ⟨restricted h.text, h.cell, h.guard, h.read, h.write, h.aligned, h.script, h.iter,
    h.advance, h.publish⟩

/-- A null-output GetScriptOp call on ordinary user RAM returns
the Lean token result. Every checked instruction through the return
retires in Sail with identical registers, memory and PC. -/
theorem paired_getScriptOp (ramOK : UserRAM p)
    (entry : (GetOp.area r).Entry 112 base coreRV64GetOp m data (r 11) bytes)
    (got : DisjointRead (GetOp.area r).sp 112 (base + 0x6b153e) 8)
    (guard : (GetOp.area r).Clear 112 (GetOp.guardAddress base m) 8)
    (access : GetOp.ReaderAccess p base r m data bytes.length)
    (link : r 1 &&& ~~~1 = r 1) (null : r 13 = 0) :
    PairedReturn p base coreRV64GetOp ⟨base, r, m⟩ (GetOp.Returned r m data bytes) :=
  paired_return reader_fetches ramOK access.text entry.2.2.2.2.1
    (GetOp.checked_getScriptOp entry got guard (narrowerReader access) link null)

/-- A GetScriptOp call with enough output capacity returns the Lean
token and payload through paired instructions, with no runtime call. -/
theorem paired_withRoom {buf finish : Word} {cap : Nat} (ramOK : UserRAM p)
    (entry : (GetOp.area r).Entry 112 base coreRV64GetOp m data (r 11) bytes)
    (space : Output.Space (GetOp.area r) 112 (r 13) buf cap base coreRV64GetOp data bytes)
    (header : Output.Header m (r 13) buf finish (buf + word cap))
    (room : (Output.payload bytes).length ≤ cap)
    (got : DisjointRead (GetOp.area r).sp 112 (base + 0x6b153e) 8)
    (guard : Output.Outside (GetOp.area r) 112 (r 13) buf cap (GetOp.guardAddress base m) 8)
    (access : GetOp.ReaderAccess p base r m data bytes.length)
    (hdr : Span p.readable (r 13) 24 ∧ Span p.writable (r 13) 24 ∧ (r 13).toNat % 8 = 0)
    (target : Span p.writable buf (Output.payload bytes).length)
    (aligned : r 1 &&& ~~~1 = r 1) :
    PairedReturn p base coreRV64GetOp ⟨base, r, m⟩
      (GetOp.ReturnedWithRoom r m data buf cap bytes) :=
  paired_return reader_fetches ramOK access.text entry.2.2.2.2.1
    (GetOp.checked_withRoom entry space header room got guard (narrowerReader access)
      hdr target aligned)

private theorem narrowerNext (h : Next.EntryAccess p r) :
    Next.EntryAccess (withinText p btcdRV64NextBase btcdRV64Next.size) r :=
  ⟨restricted h.text, h.guard, h.spill, h.link, h.read, h.aligned⟩

/-- If the tokenizer has already stopped, Next returns false through
paired instructions on ordinary user RAM. -/
theorem paired_stopped (ramOK : UserRAM p) (access : Next.EntryAccess p r)
    (mapped : Text.Mapped btcdRV64NextBase btcdRV64Next m)
    (stack : (readLE m (r 27 + 16) 8).toNat < (r 2).toNat)
    (code : Apart (Next.frame (r 2)) btcdRV64NextBase btcdRV64Next.size)
    (obj : Apart (Next.frame (r 2)) (r 10) 88)
    (aligned : r 1 &&& ~~~1 = r 1) (done : Stopped m (r 10)) :
    PairedReturn p btcdRV64NextBase btcdRV64Next ⟨btcdRV64NextBase, r, m⟩
      (Next.ReturnedFalse r m) :=
  paired_return next_fetches ramOK access.text mapped
    (Next.checked_stopped r m (narrowerNext access) mapped stack code obj aligned done)

/-- Every successful independent token read gives a true Next return
through paired instructions. This includes direct and prefixed pushes,
with their exact payloads, cursors and remaining suffixes. -/
theorem paired_of_read {pos cap : Nat} {lt : pos < bytes.length} (ramOK : UserRAM p)
    (h : Next.PushAccess p r m data bytes pos cap lt)
    {token : Script.Token} {rest : List UInt8}
    (parsed : Script.Token.read bytes[pos] (bytes.drop (pos + 1)) = some (token, rest)) :
    PairedReturn p btcdRV64NextBase btcdRV64Next ⟨btcdRV64NextBase, r, m⟩ (fun t =>
      t.pc = r 1 ∧ t.regs 1 = r 1 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 10 = 1 ∧
      Next.Preserves r m t.mem ∧ readLE t.mem (r 10 + 80) 8 = readLE m (r 10 + 80) 8 ∧
      Tokenizer.Published m t.mem (r 10) data btcdRV64Slot btcdRV64OpcodesBase
        btcdRV64SuccessBase btcdRV64Barrier bytes pos cap token rest) := by
  have narrow : Next.PushAccess (withinText p btcdRV64NextBase btcdRV64Next.size)
      r m data bytes pos cap lt :=
    ⟨h.bound, h.fits, h.limit, narrowerNext h.entry, h.lookup, h.write, h.save, h.barrier,
      h.mapped, h.stack, h.aligned, h.input, h.link, h.spill, h.safe, h.flag, h.code, h.text⟩
  exact paired_return next_fetches ramOK h.entry.text h.mapped
    (Next.checked_of_read narrow parsed)

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.paired_getScriptOp
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.paired_withRoom
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.paired_stopped
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.paired_of_read

open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)

/-- The complete parser calls only Next on this successful path. -/
def ParserImages (addr : Word) (code : Array (BitVec 8)) : Prop :=
  (addr = btcdRV64CheckScriptParsesBase ∧ code = btcdRV64CheckScriptParses) ∨
    (addr = btcdRV64NextBase ∧ code = btcdRV64Next)

private theorem parser_fetches : everyHalfword btcdRV64CheckScriptParses 0
    (btcdRV64CheckScriptParses.size / 2) = true := by decide +kernel

private theorem parser_separate : Separated ParserImages := by
  rintro a left b right (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  all_goals first | exact .inl ⟨rfl, rfl⟩ | exact .inr (by decide +kernel)

private theorem narrowerParser {sp : Word} (h : Parse.Readable p sp (r 27) (r 11) bytes) :
    Parse.Readable (withinImages p ParserImages) sp (r 27) (r 11) bytes :=
  ⟨⟨member_access (.inl ⟨rfl, rfl⟩) h.layout.parser, h.layout.separate, h.layout.read,
      h.layout.write, h.layout.aligned, member_access (.inr ⟨rfl, rfl⟩) h.layout.next,
      h.layout.away, h.layout.spill, h.layout.reload⟩,
    h.guard, h.guardFrame, h.guardSpill, h.tables, h.spill, h.separate, h.barrier,
    h.flag, h.flagSpill, h.lookup⟩

/-- When independent token reads consume a version-zero script, the linked
checkScriptParses returns a nil error. Sail retires every reached
instruction with the same state, including each Boolean return from Next. -/
theorem paired_checkScriptParses {sp : Word} (ramOK : UserRAM p)
    (access : Parse.Readable p sp (r 27) (r 11) bytes)
    (parser : Mapped btcdRV64CheckScriptParsesBase btcdRV64CheckScriptParses m)
    (next : Mapped btcdRV64NextBase btcdRV64Next m)
    (stack : r 2 = sp + 224) (version : r 10 = 0) (size : r 12 = word bytes.length)
    (even : r 1 &&& ~~~1 = r 1) (room : (readLE m (r 27 + 16) 8).toNat < sp.toNat)
    (disabled : readLE m btcdRV64Barrier 4 = 0)
    (contents : ∀ (i : Nat) (hi : i < bytes.length), m (r 11 + word i) = bytes[i].toBitVec)
    (live : LiveTables m btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase)
    (bound : bytes.length < 2 ^ 31) (fits : bytes.length ≤ (r 13).toNat)
    (limit : (r 13).toNat < 2 ^ 63) (valid : Spend.Parses bytes) :
    PairedReturnIn p ParserImages ⟨btcdRV64CheckScriptParsesBase, r, m⟩
      (fun t => Parse.Success sp (r 1) (r 27) t ∧ Parse.Preserved sp m t.mem) := by
  apply paired_images ramOK parser_separate _ (Parse.returns_complete (narrowerParser access)
    parser next stack version size even room disabled contents live bound fits limit valid)
  rintro a code (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · exact ⟨access.layout.parser, parser, _, parser_fetches⟩
  · exact ⟨access.layout.next, next, _, next_fetches⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.paired_checkScriptParses

end BtcLean.Impl.ISA.RV64.SailCheck
