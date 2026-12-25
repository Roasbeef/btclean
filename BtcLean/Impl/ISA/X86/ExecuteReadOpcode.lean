import BtcLean.Impl.ISA.X86.ExecuteReadCall

/-!
  # The x86-64 Step path to executeOpcode

  Both linked calls use the same return slot. The first returns through
  the checked Next RET. The second installs Step's new continuation.
  The resulting slice and the tokenizer input remain available for
  reasoning about this dispatch and the following token.

  Checked claims:
  * Any complete live suffix reaches executeOpcode with the record,
    exact data slice and a readable payload.
  * The engine retains its opcode index and operation count. The
    tokenizer has advanced by the whole token and retained its capacity.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead Apart)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Execute (ScriptIndex scriptCount scriptCount_first)

set_option maxRecDepth 32768

variable {p : Permissions} {m out : Memory} {r : Nat → Word} {sp fs vm g data : Word}
  {bytes rest : List UInt8} {pos cap : Nat} {token : Script.Token} {s t : State}

variable {ordinal count index : Word} {f : Flags}

/-- The path from Step to executeOpcode passes through the linked
tokenizer call and RET. The call to executeOpcode has installed its
own return link and exposes the complete payload. -/
def ReadOpcode (p : Permissions) (start : State) (sp vm data : Word)
    (bytes : List UInt8) (pos cap : Nat) (token : Script.Token) (rest : List UInt8)
    (ordinal count : Word) (u : State) : Prop :=
  ∃ req before t,
    CheckedTrace p start req ∧ ToNext start.mem sp start.fsBase vm (start.regs 14) req ∧
    CheckedTrace p req before ∧ firstDecode (parcels before.mem before.pc) 15 = some (.ret, 1) ∧
    CheckedStep p before t ∧
    StepToken start.mem sp start.fsBase vm (start.regs 14) data bytes pos cap token rest t ∧
    CheckedTrace p t u ∧ SliceCall t.mem sp start.fsBase vm (start.regs 14) data pos cap token u ∧
    PayloadAt p token u ∧
    Input u.mem (vm + 176) data btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase
      btcdAMD64Barrier bytes (pos + token.byteSize) cap ∧
    (readLE u.mem (vm + 208) 4).truncate 32 = ordinal.truncate 32 ∧
    readLE u.mem (vm + 160) 8 = ordinal ∧ readLE u.mem (vm + 376) 8 = count

/-- The stages of the read give a single checked trace. -/
theorem ReadOpcode.trace (h : ReadOpcode p s sp vm data bytes pos cap token rest ordinal count t) :
    CheckedTrace p s t := by
  obtain ⟨_, _, _, first, _, next, _, last, _, call, _⟩ := h
  exact (first.trans (next.tail last)).trans call

/-- The two calls preserve every read outside the frame and tokenizer. -/
theorem ReadOpcode.kept {a : Word} {n : Nat}
    (h : ReadOpcode p s sp vm data bytes pos cap token rest ordinal count t)
    (frame : DisjointRead sp 440 a n) (tok : DisjointRead (vm + 176) 88 a n) :
    readLE t.mem a n = readLE s.mem a n := by
  obtain ⟨_, _, _, _, _, _, _, _, published, _, call, _⟩ := h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, pushed⟩ := call
  rw [pushed]
  exact ((frame.storeField 120 8 (by decide)).read_store _ _).trans
    (published.frame.kept frame tok)

/-- The linked Step consumes a complete token and calls executeOpcode
with the published slice. The byte position need not equal the engine
opcode index or the operation count. -/
theorem readOpcode (access : StepAccess p sp vm (r 14) data bytes)
    (step : Mapped btcdAMD64EngineStepBase btcdAMD64EngineStep m)
    (next : Mapped btcdAMD64NextBase btcdAMD64Next m)
    (top : r 4 = sp + 376) (bp : r 5 = sp + 400) (ptr : r 0 = vm)
    (lo : r 46 = 0) (hi : r 47 = 0)
    (room : (readLE m (r 14 + 16) 8).toNat < sp.toNat)
    (idx : readLE m (vm + 152) 8 = index) (scripts : readLE m (vm + 136) 8 = scriptCount index)
    (valid : ScriptIndex index)
    (input : Input m (vm + 176) data btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase
      btcdAMD64Barrier bytes pos cap)
    (lt : pos < bytes.length) (bound : bytes.length < 2 ^ 31)
    (fits : bytes.length ≤ cap) (limit : cap < 2 ^ 63)
    (complete : Spend.Parses (bytes.drop pos))
    (position : readLE m (vm + 160) 8 = ordinal)
    (prior : (readLE m (vm + 208) 4).truncate 32 = ordinal.truncate 32 - 1)
    (charged : readLE m (vm + 376) 8 = count) :
    ∃ token rest u, Script.Token.read bytes[pos] (bytes.drop (pos + 1)) = some (token, rest) ∧
      Spend.Parses rest ∧ ReadOpcode p ⟨btcdAMD64EngineStepBase, r, f, m, fs⟩ sp vm data bytes
        pos cap token rest ordinal count u := by
  obtain ⟨token, rest, parsed, tail, _, req, first, reached, before, t, run, ret, last, h,
    ord, same, cnt⟩ := readStep (fs := fs) (f := f) access step next top bp ptr lo hi room
      idx scripts valid input lt bound fits limit complete position prior charged
  have mapped := Eval.preserve (first.trans (run.tail last)) step access.step
  obtain ⟨_, u, path, call, payload⟩ := h.call access fits mapped
  refine ⟨token, rest, u, parsed, tail, req, before, t, first, reached, run, ret, last, h,
    path, call, payload, ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, pushed⟩ := call
  have gap := access.apart.storeField 120 8 (by decide)
  have ready := h.published.2.2.1
  rw [h.consumed] at ready
  rw [pushed]
  refine ⟨ready.spill ⟨gap.field 176 88 (by decide), access.tables.field 120 8 (by decide),
    access.stackFlag.storeField 120 8 (by decide)⟩ _, ?_,
    ((gap.field 160 8 (by decide)).read_store _ _).trans same,
    ((gap.field 376 8 (by decide)).read_store _ _).trans cnt⟩
  exact (congrArg (BitVec.truncate 32) ((gap.field 208 4 (by decide)).read_store _ _)).trans ord

end BtcLean.Impl.ISA.X86.Execute
