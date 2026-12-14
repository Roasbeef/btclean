import BtcLean.Impl.ISA.RV64.ExecutePushSaved

/-!
  # Both RV64 returns from CheckErrorCondition after data pushes.

  A true Boolean takes the nil branch immediately. The false
  branch makes one further conversion for the linked error.

  Checked claims:
  * Success returns a nil error to the Execute loop.
  * Failure returns the linked error table and the boxed
    ErrEvalFalse, with the original message pointer and size.
  * Both returns leave the exact remaining depth in the engine.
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

/-- The Go error interface is nil on success. On failure the
object carries error 10 and its linked 44-byte message header. -/
def PushReply (result : Bool) (s : State) : Prop :=
  if result then s.regs 10 = 0 ∧ s.regs 11 = 0 else
    s.regs 10 = btcdRV64ErrorITabBase ∧ s.regs 11 ≠ 0 ∧
    Mapped btcdRV64ErrorITabBase btcdRV64ErrorITab s.mem ∧
    Spend.ErrorAt s.mem (s.regs 11) 10 0x5ae763 44

/-- A completed condition check returns its error interface to
the loop, preserving the caller state and exact remaining depth. -/
def PushChecked (live : Word → Prop) (m : Memory) (old vm ra g : Word)
    (d : Nat) (result : Bool) (t : State) : Prop :=
  t.pc = btcdRV64ExecuteLoopBase + 60 ∧ t.regs 2 = base old + 256 ∧ t.regs 27 = g ∧
  PushSaved live m old vm ra d t.mem ∧ PushReply result t

/-- A true pop returns nil through the condition method without
making another conversion call. -/
theorem PoppedStack.accept
    (req : PoppedStack heap (base old) vm g d true t)
    (calls : SavedCalls heap (base old) vm ra) (protectedData : Preserved live old 296 m heap)
    (engine : Allocated p live old vm 440) (clear : Clear old vm 440)
    (free : StackClear live old) (checks : CheckImages p live old m)
    (read : Span p.readable (base old) 296) (aligned : (base old).toNat % 8 = 0) :
    Returns p t (PushChecked live m old vm ra g d true) := by
  obtain ⟨pc, rs, out⟩ := t
  obtain ⟨addr, top, thread, yes, nil, _, mem⟩ := req
  dsimp only at addr top thread yes nil mem
  subst pc out
  have saved := pushSaved calls protectedData engine clear free d
  have image := checks.check.after saved.2.2
  obtain ⟨before, u, run, ret, last, dest, stack, tg, same, table, value⟩ :=
    leaveTrue image.1 image.2.1 top saved.1.1 (by decide)
      (Spend.rvSlot read aligned (by decide) (by decide) (by decide)) yes nil
  rw [BitVec.add_assoc] at stack
  exact ⟨before, u, run, ret, last, dest, stack, tg.trans thread, same.symm ▸ saved,
    by simp [PushReply, table, value]⟩

/-- A false pop constructs and converts ErrEvalFalse. The checked
condition return delivers the copied object to the caller. -/
theorem PoppedStack.reject
    (obs : PoppedStack heap (base old) vm (r 27) d false t)
    (calls : SavedCalls heap (base old) vm ra) (kept : Preserved live old 296 m heap)
    (engine : Allocated p live old vm 440)
    (env : Setup p live old m) (checks : CheckImages p live old m) (drop : DropImages p live old m)
    (ctx : Parsing p live m old (r 27) (r 10) pk)
    (free : StackClear live old) (clear : Clear old vm 440)
    (regions : RejectLive live protect old vm) (runtime : Runtime p respond protect t) :
    ∃ u, ViaConversion p protect respond (btcdRV64CheckErrorConditionBase + 340)
      10 0x5ae763 44 t u ∧ PushChecked live m old vm ra (r 27) d false u := by
  obtain ⟨pc, rs, out⟩ := t
  obtain ⟨addr, top, thread, no, nil, _, mem⟩ := obs
  dsimp only at addr top thread no nil mem
  subst pc out
  have layout := ctx.access.layout
  have read := region layout.read env.read
  have write := region layout.write env.write
  have align := aligned layout.read layout.aligned
  have access := Spend.rvSlot (off := 208) (n := 8) read align (by decide) (by decide) (by decide)
  have before := pushSaved calls kept engine clear free d
  have image := reuse free (checks.check.after before.2.2)
  have jump := reuse free (drop.jump.after before.2.2)
  obtain ⟨call, path, target, link, stack, tg, ty, src, same⟩ :=
    requestFalse image.1 image.2.1 (image.2.2.2.storeField 208 48 (by decide)) jump.1
      jump.2.1 (jump.2.2.2.storeField 208 48 (by decide)) (write.field 208 48 (by decide))
      access.1 top no nil
  have saved : PushSaved live m old vm ra d call.mem := by
    rw [same]
    exact before.stores clear free
  have box := drop.convert.after saved.2.2
  have arg : Span p.readable (call.regs 11) 24 := by
    rw [src, BitVec.add_assoc]
    exact read.field 232 24 (by decide)
  have fields : Spend.ErrorAt call.mem (call.regs 11) 10 0x5ae763 44 := by
    rw [same, src]
    exact (falseStores_fields _ _).2
  obtain ⟨⟨pc, a, mem⟩, run, dest, back, g, keep, nonzero, copy⟩ :=
    convert runtime path target box.1 box.2.1 link ty arg fields
  have final := saved.converted regions keep
  have method := checks.check.after final.2.2
  have table := drop.table.after final.2.2
  dsimp only at dest back g nonzero copy final method table
  subst pc
  obtain ⟨before, u, trace, ret, last, addr, sp, thread', same, typ, value⟩ :=
    leaveFalse method.1 method.2.1 (back.trans stack) final.1.1 (by decide) access
  rw [BitVec.add_assoc] at sp
  refine ⟨u, run.append (trace.tail last), addr, sp, thread'.trans (g.trans (tg.trans thread)),
    same.symm ▸ final, ?_⟩
  simp only [PushReply, Bool.false_eq_true, ↓reduceIte, same, value]
  exact ⟨typ, nonzero, table.1, copy⟩

end BtcLean.Impl.ISA.RV64.Execute
