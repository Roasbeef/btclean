import BtcLean.Impl.ISA.RV64.ExecutePushReply

/-!
  # Returning a push-sequence verdict from RV64 Execute.

  The loop and public wrapper forward the error interface
  received from the final condition check. Only the false
  branch needs another runtime conversion after the pop.

  Checked claims:
  * Both linked returns preserve the error interface and depth.
  * The caller observes nil exactly when the popped value is true.
  * The last checked instruction retires the public return.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word}
  {old sp vm pair script cap main alt ra g data : Word} {s t : State}
  {live protect : Word → Prop} {respond : State → Option State}
  {bytes rest : List UInt8} {i n d pos ordinal count : Nat} {token next : Script.Token}
  {capacity len sigCap index : Word} {step u w : State}

variable {prior tokens : List Script.Token}
open BtcLean.Impl.Btcd.RiscV.Tokenizer (signed32)
variable {out : Memory} {pk : List UInt8}

variable {result : Bool} {during : Word → Prop} {start : State}

/-- The public caller receives the exact error interface,
remaining depth and Boolean observation through its nil test. -/
def PushReturned (live : Word → Prop) (m : Memory) (old vm ra g : Word)
    (d : Nat) (result : Bool) (t : State) : Prop :=
  t.pc = ra ∧ t.regs 2 = old + 200 ∧ t.regs 27 = g ∧
  PushReply result t ∧ readLE t.mem (vm + 296) 8 = word d ∧
  Preserved live old 296 m t.mem ∧ (t.regs 10 == 0) = result

/-- Returning from the loop and Execute preserves the error
interface, the post-pop depth and the live caller data. -/
theorem PushChecked.finish (h : PushChecked live m old vm ra g d result t)
    (images : Images p live old m) (read : Span p.readable (base old) 296)
    (aligned : (base old).toNat % 8 = 0) (even : ra &&& ~~~1 = ra) :
    Returns p t (PushReturned live m old vm ra g d result) := by
  obtain ⟨pc, rs, out⟩ := t
  obtain ⟨addr, top, thread, ⟨links, depth, kept⟩, reply⟩ := h
  dsimp only at addr top thread links depth kept
  subst pc
  have loop := images.loop.after kept
  have wrapper := images.wrapper.after kept
  obtain ⟨_, ⟨pc, b, mem⟩, run, _, last, back, sp', g', same, tab, obj⟩ :=
    leaveLoop loop.1 loop.2.1 top links.2.1 (by decide)
      (Spend.rvSlot read aligned (by decide) (by decide) (by decide))
  dsimp only at back sp' g' same tab obj
  subst pc mem
  rw [BitVec.add_assoc] at sp'
  obtain ⟨before, u, tail, decoded, finalStep, dest, rsp, tg, endMem, typ, val⟩ :=
    leaveWrapper wrapper.1 wrapper.2.1 sp' links.2.2 even
      (Spend.rvSlot read aligned (by decide) (by decide) (by decide))
  rw [BitVec.add_assoc, show (256 : Word) + 24 + 16 = 296 from rfl, caller] at rsp
  have err := typ.trans tab
  have ptr := val.trans obj
  refine ⟨before, u, (run.tail last).trans tail, decoded, finalStep, dest, rsp,
    tg.trans (g'.trans thread), ?_, ?_, ?_, ?_⟩
  · rw [PushReply, err, ptr, endMem]
    exact reply
  · rw [endMem, depth]
  · rw [endMem]
    exact kept
  rw [err]
  cases result
  · have failure : rs 10 = btcdRV64ErrorITabBase := by
      simp only [PushReply, Bool.false_eq_true, ↓reduceIte] at reply
      exact reply.1
    rw [failure]
    rfl
  have success : rs 10 = 0 := by
    simp only [PushReply, ↓reduceIte] at reply
    exact reply.1
  rw [success]
  rfl

/-- Execute returns through the public link after the DropN
conversion and, only on false, the ErrEvalFalse conversion. -/
def PushSequenceReturn (p : Permissions) (live : Word → Prop)
    (respond : State → Option State) (m : Memory) (old vm ra g : Word) (start : State)
    (count : Nat) (result : Bool) : Prop :=
  ∃ during before t, (∃ k, fetch before = some (.jalr 0 1 0, k)) ∧ CheckedStep p before t ∧
    PushReturned live m old vm ra g (count - 1) result t ∧
    if result then
      ViaConversion p during respond (btcdRV64DropNBase + 82) 28 0x5b0457 46 start before
    else
      ∃ finalLive, ViaErrors p during finalLive respond start before

/-- From the Boolean returned by PopBool the checked method returns
the matching public verdict. Only a reached false result needs a
response at the final error conversion. -/
theorem PoppedStack.finish
    (obs : PoppedStack heap (base old) vm (r 27) (count - 1) result t)
    (calls : SavedCalls heap (base old) vm ra) (kept : Preserved live old 296 m heap)
    (engine : Allocated p live old vm 440)
    (env : Setup p live old m) (images : Images p live old m)
    (checks : CheckImages p live old m) (drop : DropImages p live old m)
    (ctx : Parsing p live m old (r 27) (r 10) pk)
    (free : StackClear live old) (clear : Clear old vm 440) (link : ra &&& ~~~1 = ra)
    (via : ViaConversion p during respond (btcdRV64DropNBase + 82) 28 0x5b0457 46 start t)
    (reject : PoppedStack heap (base old) vm (r 27) (count - 1) false t →
      ∃ finalLive, RejectLive live finalLive old vm ∧ Runtime p respond finalLive t) :
    PushSequenceReturn p live respond m old vm ra (r 27) start count result := by
  have read := region ctx.access.layout.read env.read
  have align := aligned ctx.access.layout.read ctx.access.layout.aligned
  cases result
  · obtain ⟨finalLive, regions, runtime⟩ := reject obs
    obtain ⟨v, box, answer⟩ :=
      obs.reject calls kept engine env checks drop ctx free clear regions runtime
    obtain ⟨before, u, path, decoded, last, done⟩ := answer.finish images read align link
    refine ⟨during, before, u, decoded, last, done, ?_⟩
    exact ⟨finalLive, t, via, box.append path⟩
  obtain ⟨_, v, path, _, ret, answer⟩ :=
    obs.accept calls kept engine clear free checks read align
  obtain ⟨before, u, tail, decoded, last, done⟩ := answer.finish images read align link
  exact ⟨during, before, u, decoded, last, done, via.append ((path.tail ret).trans tail)⟩

end BtcLean.Impl.ISA.RV64.Execute
