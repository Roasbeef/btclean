import BtcLean.Impl.ISA.RV64.ExecuteObservePositive

/-!
  # The RV64 Execute return after a true pop

  Both Boolean results leave the same memory after the pop.
  The true branch returns nil without another conversion. The
  loop and wrapper forward that nil interface to the caller.

  Checked claims:
  * All three return addresses survive the pop and depth store.
  * The public method returns a nil error, restoring the original
    stack and goroutine and preserving the caller's live data.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer (Storage Keeps word)
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {live protect during : Word → Prop} {m heap : Memory} {r : Nat → Word}
  {old sp vm pair script cap main alt ra g : Word} {s t start : State}
  {respond : State → Option State} {buf : Word} {n : Nat} {op : UInt8} {out : Memory}

/-- The three returns can reload their links in the common post-pop
memory, before either Boolean branch has run. -/
theorem popLinks (calls : SavedCalls m sp vm ra)
    (clear : DisjointRead sp 296 vm 440) : ErrorLinks (falseMemory m sp vm) sp ra := by
  have depth := clear.flip.storeField 296 8 (by decide)
  have keep (off : Word) (used : off = 208 ∨ off = 256 ∨ off = 280) :
      readLE (falseMemory m sp vm) (sp + off) 8 = readLE (beforePop m sp) (sp + off) 8 := by
    apply popped_read
    · apply DisjointRead.atOffsets
      rcases used with rfl | rfl | rfl <;> decide
    rw [BitVec.add_assoc]
    rcases used with rfl | rfl | rfl
    · exact depth.field 208 8 (by decide)
    · exact depth.field 256 8 (by decide)
    exact depth.field 280 8 (by decide)
  have upper (off : Word) (used : off = 256 ∨ off = 280) :
      readLE (falseMemory m sp vm) (sp + off) 8 = readLE m (sp + off) 8 := by
    have safe : DisjointRead (sp + 208) 48 (sp + off) 8 := by
      apply DisjointRead.atOffsets
      rcases used with rfl | rfl <;> decide
    exact (keep off (.inr used)).trans ((safe.storeField 0 8 (by decide)).read_store _ _)
  refine ⟨?_, (upper _ (.inl rfl)).trans calls.2.1, (upper _ (.inr rfl)).trans calls.2.2.2.1⟩
  rw [keep _ (.inl rfl)]
  simp [beforePop, Scan.read_eight]

/-- The pop writes the two nested links and stack depth. The
condition prologue also saves its link. These writes miss the
original protected reads outside the caller frame. -/
theorem popKept (keep : Preserved live old 296 m heap)
    (engine : Allocated p live old vm 440) (free : StackClear live old) :
    Preserved live old 296 m (falseMemory heap (base old) vm) := by
  intro a k span sep
  have stack := (separate (free a k span sep)).1
  have depth : DisjointRead (vm + 288 + 8) 8 a k := by
    rw [BitVec.add_assoc]
    exact (engine.apart span).storeField 296 8 (by decide)
  exact (popped_read (stack.storeField 48 160 (by decide)) depth _ _).trans
    ((beforePop_framed _ _ _ _ stack).trans (keep a k span sep))

/-- The public method returns the nil error interface after the
positive push. Its result is observed through the actual first word. -/
def Accepted (live : Word → Prop) (m : Memory) (old vm ra g : Word)
    (verdict : Bool) (t : State) : Prop :=
  t.pc = ra ∧ t.regs 2 = old + 200 ∧ t.regs 27 = g ∧ t.regs 10 = 0 ∧ t.regs 11 = 0 ∧
  readLE t.mem (vm + 296) 8 = 0 ∧ Preserved live old 296 m t.mem ∧ (t.regs 10 == 0) = verdict

/-- The condition, loop and public returns write nothing after the
true pop and deliver the nil interface to the original caller. -/
theorem PoppedTrue.finishExact (req : PoppedTrue heap (base old) vm g t)
    (calls : SavedCalls heap (base old) vm ra) (protectedData : Preserved live old 296 m heap)
    (engine : Allocated p live old vm 440) (clear : Clear old vm 440)
    (free : StackClear live old) (images : Images p live old m)
    (checks : CheckImages p live old m) (read : Span p.readable (base old) 296)
    (aligned : (base old).toNat % 8 = 0) (even : ra &&& ~~~1 = ra) :
    Returns p t (fun u => Accepted live m old vm ra g true u ∧ u.mem = t.mem) := by
  obtain ⟨pc, rs, out⟩ := t
  obtain ⟨addr, top, thread, yes, nil, _, mem⟩ := req
  dsimp only at addr top thread yes nil mem
  subst pc out
  have links := popLinks calls (separate clear).1
  have kept := popKept protectedData engine free
  have method := checks.check.after kept
  have loop := images.loop.after kept
  have wrapper := images.wrapper.after kept
  obtain ⟨_, ⟨pc, a, out⟩, call, _, ret, dest, stack, tg, mem, table, value⟩ :=
    leaveTrue method.1 method.2.1 top links.1 (by decide)
      (Spend.rvSlot read aligned (by decide) (by decide) (by decide)) yes nil
  dsimp only at dest stack tg mem table value
  subst pc out
  rw [BitVec.add_assoc] at stack
  obtain ⟨_, ⟨pc, b, out⟩, run, _, last, back, sp', g', same, tab, obj⟩ :=
    leaveLoop loop.1 loop.2.1 stack links.2.1 (by decide)
      (Spend.rvSlot read aligned (by decide) (by decide) (by decide))
  dsimp only at back sp' g' same tab obj
  subst pc out
  rw [BitVec.add_assoc] at sp'
  obtain ⟨before, u, tail, decoded, finalStep, pc, rsp, goroutine, endMem, typ, val⟩ :=
    leaveWrapper wrapper.1 wrapper.2.1 sp' links.2.2 even
      (Spend.rvSlot read aligned (by decide) (by decide) (by decide))
  have result := typ.trans (tab.trans table)
  rw [BitVec.add_assoc, show (208 : Word) + 48 + 24 + 16 = 296 from rfl, caller] at rsp
  refine ⟨before, u, (call.tail ret).trans ((run.tail last).trans tail), decoded, finalStep,
    ⟨pc, rsp, goroutine.trans (g'.trans (tg.trans thread)), result, val.trans (obj.trans value),
      ?_, endMem.symm ▸ kept, by rw [result]; rfl⟩, endMem⟩
  rw [endMem]
  simp only [falseMemory, popped, nipped, BitVec.add_assoc, BitVec.reduceAdd,
    BitVec.ofNat_eq_ofNat, Scan.read_eight]

/-- A true pop followed by a nil error returns success through the
condition, loop and Execute wrapper. The final checked step retires
the public method's return to the original caller. -/
theorem PoppedTrue.finishSaved (req : PoppedTrue heap (base old) vm g t)
    (calls : SavedCalls heap (base old) vm ra) (protectedData : Preserved live old 296 m heap)
    (engine : Allocated p live old vm 440) (clear : Clear old vm 440)
    (free : StackClear live old) (images : Images p live old m)
    (checks : CheckImages p live old m) (read : Span p.readable (base old) 296)
    (aligned : (base old).toNat % 8 = 0) (even : ra &&& ~~~1 = ra) :
    Returns p t (Accepted live m old vm ra g true) := by
  obtain ⟨before, u, trace, decoded, last, accepted, _⟩ :=
    req.finishExact calls protectedData engine clear free images checks read aligned even
  exact ⟨before, u, trace, decoded, last, accepted⟩

/-- The positive-number case returns success through the condition,
loop and Execute wrapper to the original caller. -/
theorem PoppedTrue.finish (req : PoppedTrue heap (base old) vm g t)
    (data : PositiveData p live m old vm main ra buf n 2 heap)
    (engine : Allocated p live old vm 440) (clear : Clear old vm 440)
    (free : StackClear live old) (images : Images p live old m)
    (checks : CheckImages p live old m) (read : Span p.readable (base old) 296)
    (aligned : (base old).toNat % 8 = 0) (even : ra &&& ~~~1 = ra) :
    Returns p t (Accepted live m old vm ra g true) := by
  exact req.finishSaved data.calls data.kept engine clear free images checks read aligned even

end BtcLean.Impl.ISA.RV64.Execute
