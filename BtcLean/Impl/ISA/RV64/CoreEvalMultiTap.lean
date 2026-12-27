import BtcLean.Impl.ISA.RV64.CoreEvalFailing
import BtcLean.Impl.ISA.RV64.CoreEvalSlice

/-!
  # The multisig opcodes in a tapscript on RV64

  Tapscript replaced OP_CHECKMULTISIG and OP_CHECKMULTISIGVERIFY by
  OP_CHECKSIGADD. Their common handler first tests the signature version.

  Checked claims:
  * `multisigTap`: in a tapscript the handler stores the status 49 and goes
    to the common exit.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend

set_option maxRecDepth 65536

private def testRaw := isa_region coreRV64EvalScript 2060 10
private def failRaw := isa_region coreRV64EvalScript 14274 22

private def testCode := testRaw.val
private def failCode := failRaw.val

private def testSlice : Slice := ⟨2060, testCode, by decide +kernel, _, by decide +kernel,
  testRaw.property⟩
private def failSlice : Slice := ⟨14274, failCode, by decide +kernel, _, by decide +kernel,
  failRaw.property⟩

variable {p : Permissions} {m : Memory} {sp err altHi altLo : Word} {r : Nat → Word}

/-- The test of the multisig opcodes. -/
private theorem multiFailed (linked : Linked p m) (room : Room p 65776 1744 0 sp) (top : r 2 = sp)
    (version : r 21 = 3#64) (errAt : r 19 = err) (first : readLE m (sp + 336#64) 8 = altLo)
    (last : readLE m (sp + 344#64) 8 = altHi) (some : err ≠ 0)
    (write : DataAccess p.writable err 4) :
    CheckedArrives p ⟨evalEntry + 2060, r, m⟩
      (FailedAt r altHi altLo (storeLE 4 m err (word 49))) := by
  have null : (err == 0#64) = false := by simpa using some
  refine enterSlice testSlice testCode 0 linked rfl (by decide) fun code ex => ?_
  rv_steps 2 code ex linked [version, bne, beq_self_eq_true]
  refine enterSlice failSlice failCode 0 linked rfl (by decide) fun code ex => ?_
  rv_steps 3 code ex room [top, first, last, errAt, null]
  exact ⟨_, .refl, by dsimp only; decide, by simp [put_apply], rfl, rfl, rfl, rfl⟩

variable {H : Heap (Data p)} {lib : Library} {S : Word × Nat} {base start : Memory}
  {cell : Word} {E : EvalCall} {mine : List (Word × Nat)} {rows : List StackRow}
  {k j n room cap : Nat} {old out : Word} {last : List UInt8} {u : State} {post : State → Prop}

/-- OP_CHECKMULTISIG and OP_CHECKMULTISIGVERIFY in a tapscript. -/
theorem multisigTap (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine (k + j) u.mem n old room last out cap rows [])
    (tap : E.version = 3#64) (site : EvalSite E (evalEntry + 2060) u)
    (next : Failing p H lib post S base start E mine k 49) : Served p lib post u := by
  obtain ⟨pc, r, m⟩ := u
  obtain ⟨pcE, hold⟩ := site
  dsimp only at *
  subst pcE
  have regs := hold.all
  obtain ⟨t, path, failed⟩ := multiFailed (fixed.linked.work fixed.ses h.work)
    (fixed.frame.room fixed.ses) regs.1 (regs.2.2.2.2.2.2.1.trans tap) regs.2.2.2.2.2.1
    (h.cells (336#64, 8, E.altFirst) (by simp [EvalCall.cells]))
    (h.cells (344#64, 8, E.altLast) (by simp [EvalCall.cells])) fixed.errSome (err_write fixed)
  exact .code path (next.next fixed h hold failed (by decide))

end BtcLean.Impl.ISA.RV64.CoreEval
