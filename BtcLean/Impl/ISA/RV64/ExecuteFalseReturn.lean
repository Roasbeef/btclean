import BtcLean.Impl.ISA.RV64.ExecuteFalseBox

/-!
  # Returning ErrEvalFalse through the RV64 callers

  The condition method, loop and wrapper share the two error
  registers. The final two returns forward those registers intact.

  Checked claims:
  * All three returns restore their saved links and stack pointers.
  * On the one-byte OP_0 path the public method returns the linked nonnil error table and
    the copy of error 10, with the original live inputs preserved.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer (errorType Keeps)
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {live protect : Word → Prop} {m heap : Memory} {r : Nat → Word}
  {old sp vm pair script cap main alt ra g : Word} {s t start : State}
  {respond : State → Option State} {pk : List UInt8}

/-- The public error interface contains the pinned table and error 10.
The Boolean observation tests the interface's first word for nil. -/
def Rejected (live : Word → Prop) (m : Memory) (old vm ra g : Word)
    (verdict : Bool) (t : State) : Prop :=
  t.pc = ra ∧ t.regs 2 = old + 200 ∧ t.regs 27 = g ∧
  t.regs 10 = btcdRV64ErrorITabBase ∧ t.regs 11 ≠ 0 ∧
  Mapped btcdRV64ErrorITabBase btcdRV64ErrorITab t.mem ∧
  Spend.ErrorAt t.mem (t.regs 11) 10 0x5ae763 44 ∧ readLE t.mem (vm + 296) 8 = 0 ∧
  Preserved live old 296 m t.mem ∧ (t.regs 10 == 0) = verdict

/-- Starting immediately after the final conversion, the three checked
returns deliver the same error interface to the original caller.
The public wrapper's return is the last instruction. -/
theorem FalseCopy.finish (copy : FalseCopy live m old vm ra g t)
    (images : Images p live old m) (drop : DropImages p live old m)
    (checks : CheckImages p live old m) (read : Span p.readable (base old) 296)
    (aligned : (base old).toNat % 8 = 0) (even : ra &&& ~~~1 = ra) :
    Returns p t (Rejected live m old vm ra g false) := by
  obtain ⟨pc, rs, out⟩ := t
  obtain ⟨addr, top, thread, nz, err, links, depth, kept⟩ := copy
  dsimp only at addr top thread nz err links depth kept
  subst pc
  have method := checks.check.after kept
  have loop := images.loop.after kept
  have wrapper := images.wrapper.after kept
  have itab := drop.table.after kept
  obtain ⟨_, ⟨pc, a, heap⟩, call, _, ret, dest, stack, tg, mem, table, value⟩ :=
    leaveFalse method.1 method.2.1 top links.1 (by decide)
      (Spend.rvSlot read aligned (by decide) (by decide) (by decide))
  dsimp only at dest stack tg mem table value
  subst pc heap
  rw [BitVec.add_assoc] at stack
  obtain ⟨_, ⟨pc, b, heap⟩, run, _, last, back, sp', g', same, tab, obj⟩ :=
    leaveLoop loop.1 loop.2.1 stack links.2.1 (by decide)
      (Spend.rvSlot read aligned (by decide) (by decide) (by decide))
  dsimp only at back sp' g' same tab obj
  subst pc heap
  rw [BitVec.add_assoc] at sp'
  obtain ⟨before, u, tail, decoded, finalStep, pc, rsp, goroutine, endMem, typ, data⟩ :=
    leaveWrapper wrapper.1 wrapper.2.1 sp' links.2.2 even
      (Spend.rvSlot read aligned (by decide) (by decide) (by decide))
  have result : u.regs 10 = btcdRV64ErrorITabBase := typ.trans (tab.trans table)
  have ptr : u.regs 11 = rs 10 := data.trans (obj.trans value)
  rw [BitVec.add_assoc, show (208 : Word) + 48 + 24 + 16 = 296 from rfl, caller] at rsp
  refine ⟨before, u, (call.tail ret).trans ((run.tail last).trans tail), decoded, finalStep,
    pc, rsp, goroutine.trans (g'.trans (tg.trans thread)), result, ?_⟩
  rw [endMem, ptr, result]
  exact ⟨nz, itab.1, err, depth, kept, rfl⟩

/-- A finite execution prefix with exactly two calls to the conversion
helper. The first copies the DropN error, the second ErrEvalFalse. -/
def ViaErrors (p : Permissions) (during finalLive : Word → Prop)
    (respond : State → Option State) (start stop : State) : Prop :=
  ∃ t, ViaConversion p during respond (btcdRV64DropNBase + 82) 28 0x5b0457 46 start t ∧
    ViaConversion p finalLive respond (btcdRV64CheckErrorConditionBase + 340)
      10 0x5ae763 44 t stop

/-- The nested frames avoid the allocations, and the runtime returns a
fresh copy at each reached conversion, preserving the live bytes for
that call. Neither runtime contract takes the spend verdict as input. -/
def ZeroCalls (p : Permissions) (live during finalLive : Word → Prop)
    (respond : State → Option State) (m : Memory) (old vm main ra g : Word)
    (start : State) : Prop :=
  DispatchStack p live old vm main ∧ Clear old main 24 ∧
  DropLive live during old vm main ∧ RejectLive live finalLive old vm ∧
  Runtime p respond during start ∧
  ∀ t, ViaConversion p during respond (btcdRV64DropNBase + 82) 28 0x5b0457 46 start t →
    Observed live m old vm main ra g t → Runtime p respond finalLive t

/-- From an engine returned for an empty scriptSig and a one-byte
OP_0 locking script the linked public Execute method retires a checked
return to the caller with ErrEvalFalse. Only the two error conversions
are external. -/
theorem executeZero {during finalLive : Word → Prop}
    (ret : Returned p live respond old vm pair main alt r m script 0 cap s)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 27) (r 10) [0])
    (code : Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size))
    (dispatch : Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
      (TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size))
    (table : Span p.readable btcdRV64OpcodesBase (256 * 32))
    (stack : r 2 = old + 200) (free : StackClear live old)
    (apart : ∀ vm pair t, ViaPair p live respond old vm pair r m t →
      Clear old vm 440 ∧ Clear old pair 48)
    (drop : DropImages p live old m)
    (checks : CheckImages p live old m)
    (size : r 11 = 1) (ra : Word) (even : ra &&& ~~~1 = ra)
    (calls : ZeroCalls p live during finalLive respond m old vm main ra (r 27) (invoke s ra)) :
    ∃ before t, ViaErrors p during finalLive respond (invoke s ra) before ∧
      (∃ n, fetch before = some (.jalr 0 1 0, n)) ∧ CheckedStep p before t ∧
      Rejected live m old vm ra (r 27) false t := by
  obtain ⟨frame, item, regions, finish, first, second⟩ := calls
  obtain ⟨v, run, observed⟩ := zeroObserved ret env images ctx code dispatch table stack free
    apart frame drop checks regions item size ra first
  have clear := (objectsClear ret apart).1
  obtain ⟨_, _, _, _, success⟩ := ret
  obtain ⟨u, box, result⟩ :=
    observed.box success env checks drop ctx free clear finish (second v run observed)
  have layout := ctx.access.layout
  obtain ⟨before, t, tail, decoded, last, done⟩ := result.finish images drop checks
    (region layout.read env.read) (aligned layout.read layout.aligned) even
  exact ⟨before, t, ⟨v, run, box.append tail⟩, decoded, last, done⟩

end BtcLean.Impl.ISA.RV64.Execute
