import BtcLean.Impl.ISA.X86.InterpreterShort
import BtcLean.Impl.ISA.X86.InterpreterSlice

/-!
  # The multisig opcodes in a tapscript on x86-64

  Tapscript replaced OP_CHECKMULTISIG and OP_CHECKMULTISIGVERIFY by
  OP_CHECKSIGADD. Their common handler first tests the signature version.

  Checked claims:
  * `multisigTap`: in a tapscript the handler stores the status 49 and goes
    to the common exit.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig

set_option maxRecDepth 65536

private def multiRaw := isa_region coreAMD64EvalScript 3502 13
private def multiEndRaw := isa_region coreAMD64EvalScript 10330 44

private def multiCode := multiRaw.val
private def multiEndCode := multiEndRaw.val

private def multiPart : Slice := ⟨3502, multiCode, _, by decide +kernel, multiRaw.property⟩
private def multiEnd : Slice := ⟨10330, multiEndCode, _, by decide +kernel, multiEndRaw.property⟩

variable {p : Permissions} {m : Memory} {fs sp err altHi altLo : Word} {r : Nat → Word}
  {f : Flags}

/-- The test of the multisig opcodes. -/
private theorem multiFailed (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (version : readLE m (sp + 168#64) 4 = 3#64)
    (errAt : readLE m (sp + 152#64) 8 = err) (first : readLE m (sp + 320#64) 8 = altLo)
    (last : readLE m (sp + 328#64) 8 = altHi) (some : err ≠ 0) (write : UserSpan p.writable err 4) :
    CheckedArrives p ⟨evalEntry + 3502, r, f, m, fs⟩
      (FailedAt fs sp (r 12) altHi altLo (storeLE 4 m err 49)) := by
  have whole := linked
  have null : (err == 0#64) = false := by simpa using some
  have tap : (BitVec.zeroExtend 64 (BitVec.truncate 32 (3#64 : Word)) ==
      BitVec.zeroExtend 64 (BitVec.truncate 32 3#64)) = true := by decide
  refine enterSlice multiPart multiCode 0 linked rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [frame, version, tap, ↓reduceIte]
  refine enterSlice multiEnd multiEndCode 0 whole rfl (by decide) fun code ex => ?_
  x86_steps 3 code ex room [top, frame, errAt, first, last, null, Bool.false_eq_true, ↓reduceIte]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl, rfl, rfl,
    rfl, rfl⟩

variable {H : Heap (Data p)} {lib : Library} {S : Word × Nat} {base start : Memory}
  {E : EvalCall} {mine : List (Word × Nat)} {rows : List StackRow} {k j n room cap : Nat}
  {old out : Word} {last : List UInt8} {u : State} {post : State → Prop}

/-- OP_CHECKMULTISIG and OP_CHECKMULTISIGVERIFY in a tapscript. -/
theorem multisigTap (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine (k + j) u.mem n old room last out cap rows [])
    (tap : E.version = 3#64) (site : EvalSite fs E (evalEntry + 3502) u)
    (next : Failing p H lib post S base start fs E mine k 49) : Served p lib post u := by
  have linked := fixed.linked.work fixed.ses h.work
  have room' := fixed.frame.room fixed.ses (by decide)
  have write := err_write fixed
  obtain ⟨pc, r, f, m, fsV⟩ := u
  obtain ⟨pcE, top, frame, script, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, t, path, failed⟩ := multiFailed linked room' top frame
    ((h.cells (168#64, 4, E.version) (by simp [EvalCall.cells])).trans tap)
    (h.cells (152#64, 8, E.err) (by simp [EvalCall.cells]))
    (h.cells (320#64, 8, E.altFirst) (by simp [EvalCall.cells]))
    (h.cells (328#64, 8, E.altLast) (by simp [EvalCall.cells])) fixed.errSome write (f := f)
    (fs := fsV)
  exact .code path (next.next fixed h (script ▸ failed) (path.direction.trans df) (by decide))

end BtcLean.Impl.ISA.X86.Interpreter
