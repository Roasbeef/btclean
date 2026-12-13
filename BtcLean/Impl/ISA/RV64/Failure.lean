import BtcLean.Impl.ISA.RV64.ErrorRuntime
import BtcLean.Impl.ISA.Outcome
import BtcLean.Impl.ISA.RV64.Success

/-!
  # A RV64 token read from entry to return

  The two allocations use explicit runtime contracts. The error reason,
  helper arguments, receiver changes and false return all come from
  the linked instruction trace.

  Checked claims:
  * Both flag values reach the same error conversion return, given
    a malformed push, sufficient stack and the helper contracts.
  * The combined theorem returns the token reader’s result, including
    exhaustion and malformed pushes, under the same entry conditions.
  * Every represented live cursor where Token.read fails returns false
    with a boxed error, incremented ordinal, unchanged cursor, opcode
    pointer and slice header, and restored caller state, given a disabled
    barrier, sufficient stack and the stated helper contracts.
-/

namespace BtcLean.Impl.ISA.RV64.Next

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 8192

/-- Next writes its local frame, the incoming spill slot and the receiver. -/
def writes (sp tok : Word) : Footprint := ⟨frame sp, 104, frame sp + 112, tok⟩

/-- Mappings and ownership for a call that can construct a Go error.
The gap from local SP+8 through SP+79 is available to the callee. -/
structure ErrorLayout (protect readable : Word → Prop) (m : Memory) (sp tok : Word) : Prop where
  /-- The linked tokenizer is mapped and stable. -/
  code : (writes sp tok).Image protect m btcdRV64NextBase btcdRV64Next
  /-- The first linker stub is mapped and stable. -/
  toString : (writes sp tok).Image protect m btcdRV64ConcatString4TrampolineBase
    btcdRV64ConcatString4Trampoline
  /-- The second linker stub is mapped and stable. -/
  toBox : (writes sp tok).Image protect m btcdRV64ConvTTrampolineBase btcdRV64ConvTTrampoline
  /-- The string helper is the pinned symbol. -/
  concat : (writes sp tok).Image protect m btcdRV64ConcatString4Base btcdRV64ConcatString4
  /-- The conversion helper is the pinned symbol. -/
  box : (writes sp tok).Image protect m btcdRV64ConvTBase btcdRV64ConvT
  /-- Every opcode name has the checked range. -/
  names : Names m btcdRV64OpcodesBase rvData
  /-- The opcode table stays live across calls. -/
  table : Span protect btcdRV64OpcodesBase (256 * 32)
  /-- The local stack is disjoint from the table. -/
  records : DisjointRead (frame sp) 104 btcdRV64OpcodesBase (256 * 32)
  /-- The fixed message strings and opcode names are readable. -/
  data : Permitted readable rvData
  /-- The receiver and locals cannot overlap. -/
  separate : DisjointRead (frame sp) 104 tok 88
  /-- The runtime preserves the receiver. -/
  receiver : Span protect tok 88
  /-- The saved return address stays live. -/
  link : Span protect (frame sp) 8
  /-- The receiver spill stays live. -/
  saved : Span protect (frame sp + 112) 8
  /-- The local copy occupies caller-owned memory. -/
  localArea : Span protect (frame sp + 80) 24
  /-- The conversion helper may read all three words. -/
  access : Span readable (frame sp + 80) 24
  /-- The barrier state stays fixed throughout the two calls. -/
  barrier : Span protect btcdRV64Barrier 4
  /-- The caller's stores miss the flag. -/
  flag : (writes sp tok).Away btcdRV64Barrier 4

private theorem saved_link {r : Nat → Word} {m : Memory}
    (apart : Apart (frame (r 2)) (r 10) 88) :
    readLE (store64 (advanced r m) (frame (r 2) + 112) (r 10)) (frame (r 2)) 8 = r 1 := by
  have ord : DisjointRead (r 10 + 32) 4 (frame (r 2)) 8 :=
    apart.flip.storeField 32 4 (by decide)
  have field : Apart (frame (r 2) + 112) (frame (r 2)) 8 := by
    have h : Apart (frame (r 2) + 112) (frame (r 2) + 0#64) 8 :=
      DisjointRead.atOffsets _ (by decide)
    rwa [BitVec.add_zero] at h
  unfold advanced
  rw [read_after_spill _ _ _ _ _ field, ord.read_store, readLE_store64]

private theorem preserves_to_concat {r : Nat → Word} {m : Memory} {protect : Word → Prop} :
    (writes (r 2) (r 10)).Preserves protect m
      (store64 (advanced r m) (frame (r 2) + 112) (r 10)) := by
  intro a n _ safe
  have slot : Apart (frame (r 2)) a n := fun i hi =>
    le_trans (by decide : 8 ≤ 104) (safe.1 i hi)
  exact (safe.2.1.read_store _ _).trans
    (read_advanced slot (safe.2.2.storeField 32 4 (by decide)) _ _ _)

/-- A failed read from an active cursor reaches the return from
runtime.convT with the boxed error, original receiver fields after the
ordinal increment and the saved caller words. This path is independent
of the write-barrier flag. -/
theorem box_of_failed_read (r : Nat → Word) (m : Memory) (data : Word)
    (bytes : List UInt8) (pos cap : Nat) (lt : pos < bytes.length) (bound : bytes.length < 2 ^ 31)
    (fits : bytes.length ≤ cap) (limit : cap < 2 ^ 63)
    (stack : (readLE m (r 27 + 16) 8).toNat < (r 2).toNat)
    (view : Btcd.RiscV.Tokenizer.ScriptView m (r 10) data bytes pos)
    (capacity : readLE m (r 10 + 16) 8 = word cap)
    (clear : readLE m (r 10 + 72) 8 = 0)
    (tables : LiveTables m btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase)
    (link : StackSlot (frame (r 2)) (r 10) data btcdRV64Slot btcdRV64OpcodesBase
      btcdRV64SuccessBase btcdRV64Barrier bytes.length)
    (spill : StackSlot (frame (r 2) + 112) (r 10) data btcdRV64Slot btcdRV64OpcodesBase
      btcdRV64SuccessBase btcdRV64Barrier bytes.length)
    (safe : OutsideTables (r 10) 88 data bytes.length
      btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase)
    {respond : State → Option State} {protect readable : Word → Prop}
    (layout : ErrorLayout protect readable m (r 2) (r 10))
    (runtime : ErrorRuntime respond protect readable ⟨btcdRV64NextBase, r, m⟩ (frame (r 2)) (r 27))
    (bad : Script.Token.read bytes[pos] (bytes.drop (pos + 1)) = none) :
    ∃ why s cur heap, FailedAt m data bytes[pos] pos bytes.length why ∧
      Reaches ⟨btcdRV64NextBase, r, m⟩ s ∧ s.pc = btcdRV64ConcatString4Base ∧
      ConcatArgs s.mem (frame (r 2)) (r 27) bytes[pos] why s.regs ∧
      Through step (ErrorCall respond) ⟨btcdRV64NextBase, r, m⟩
        ⟨afterBox why, cur, heap⟩ ∧
      cur 2 = frame (r 2) ∧ cur 27 = r 27 ∧
      SameReceiver (r 10) (advanced r m) heap ∧
      (writes (r 2) (r 10)).Preserves protect m heap ∧
      readLE heap (frame (r 2)) 8 = r 1 ∧
      readLE heap (frame (r 2) + 112) 8 = r 10 ∧
      PackedError protect readable heap (cur 10) (message s.mem (strings s.regs)) := by
  have sub {p : Word} {n : Nat} (h : DisjointRead (frame (r 2)) 104 p n) :
      Apart (frame (r 2)) p n := fun i hi => le_trans (by decide : 8 ≤ 104) (h i hi)
  have code := layout.code.2.2
  have jump := layout.toString.2.2
  obtain ⟨s, path, why, err, reason, atErr, _, pc, mem, args⟩ :=
    concat_of_failed_read r m data bytes pos cap lt bound fits limit layout.code.1 stack
      view capacity clear tables link spill safe (sub code.1) code.2.2
      code.2.1 layout.toString.1 (sub jump.1) jump.2.1 jump.2.2 bad
  rw [← mem] at args
  have snapshot := mem.trans atErr.2.1
  have first : (writes (r 2) (r 10)).Preserves protect m s.mem := by
    rw [snapshot]
    exact preserves_to_concat
  have names := first.names layout.names layout.table ⟨layout.records, spill.2.1.2.2.1, safe.2.2.1⟩
  obtain ⟨⟨q, cur, heap⟩, prefixPath, dest, sp, thread, kept, value⟩ :=
    box_of_concat runtime (Through.native path) pc args names layout.data
      (layout.concat.after first) (layout.code.after first) (layout.toBox.after first)
      (layout.box.after first) layout.code.2.1 layout.toBox.2.1 layout.box.2.1
      layout.localArea layout.access code.1 layout.toBox.2.2.1 layout.box.2.2.1
  dsimp only at dest sp thread kept value
  subst q
  have same : SameReceiver (r 10) (advanced r m) s.mem := by
    rw [snapshot]
    exact SameReceiver.write (fun _ _ _ => rfl) spill.1
  have old := same.across kept layout.receiver (layout.separate.storeField 80 24 (by decide))
  have all : (writes (r 2) (r 10)).Preserves protect m heap := by
    intro a n stable away
    have disjoint := away.1.storeField 80 24 (by decide : 80 + 24 ≤ 104)
    exact (kept a n stable disjoint).trans (first a n stable away)
  have ret : readLE heap (frame (r 2)) 8 = r 1 := by
    have apart : DisjointRead (frame (r 2) + 80) 24 (frame (r 2) + 0#64) 8 :=
      DisjointRead.atOffsets _ (by decide)
    rw [BitVec.add_zero] at apart
    rw [kept _ _ layout.link apart, snapshot]
    exact saved_link link.1
  have ptr : readLE heap (frame (r 2) + 112) 8 = r 10 := by
    rw [kept _ _ layout.saved (DisjointRead.atOffsets _ (by decide)), snapshot, readLE_store64]
  exact ⟨why, s, cur, heap, reason, path, pc, args, prefixPath, sp, thread,
    old, all, ret, ptr, value⟩

/-- When Token.read fails at a live cursor, the forked Next returns
false and publishes a boxed error with the selected message. The opcode
pointer, payload slice header and protected reads outside the writes survive. -/
theorem returns_of_failed_read (r : Nat → Word) (m : Memory) (data : Word)
    (bytes : List UInt8) (pos cap : Nat) (lt : pos < bytes.length) (bound : bytes.length < 2 ^ 31)
    (fits : bytes.length ≤ cap) (limit : cap < 2 ^ 63)
    (stack : (readLE m (r 27 + 16) 8).toNat < (r 2).toNat)
    (aligned : r 1 &&& ~~~1 = r 1)
    (input : Input m (r 10) data btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase
      btcdRV64Barrier bytes pos cap)
    (link : StackSlot (frame (r 2)) (r 10) data btcdRV64Slot btcdRV64OpcodesBase
      btcdRV64SuccessBase btcdRV64Barrier bytes.length)
    (spill : StackSlot (frame (r 2) + 112) (r 10) data btcdRV64Slot btcdRV64OpcodesBase
      btcdRV64SuccessBase btcdRV64Barrier bytes.length)
    (safe : OutsideTables (r 10) 88 data bytes.length
      btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase)
    {respond : State → Option State} {protect readable : Word → Prop}
    (layout : ErrorLayout protect readable m (r 2) (r 10))
    (runtime : ErrorRuntime respond protect readable ⟨btcdRV64NextBase, r, m⟩ (frame (r 2)) (r 27))
    (bad : Script.Token.read bytes[pos] (bytes.drop (pos + 1)) = none) :
    Run (ErrorCall respond) ⟨btcdRV64NextBase, r, m⟩ (fun t =>
      t.pc = r 1 ∧ t.regs 1 = r 1 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 10 = 0 ∧
      (writes (r 2) (r 10)).Preserves protect m t.mem ∧
      ∃ why s, FailedAt m data bytes[pos] pos bytes.length why ∧
        Reaches ⟨btcdRV64NextBase, r, m⟩ s ∧ s.pc = btcdRV64ConcatString4Base ∧
        ConcatArgs s.mem (frame (r 2)) (r 27) bytes[pos] why s.regs ∧
        Rejected protect readable m t.mem (r 10) btcdRV64ErrorITabBase
          (message s.mem (strings s.regs))) := by
  have code := layout.code.2.2
  obtain ⟨why, s, cur, heap, reason, path, pc, args, prefixPath, sp, thread,
    old, all, ret, ptr, value⟩ :=
    box_of_failed_read r m data bytes pos cap lt bound fits limit stack
      input.view input.capacity input.clear input.live link spill safe layout runtime bad
  have off := (all _ _ layout.barrier layout.flag).trans input.disabled
  apply WithCalls.prepend prefixPath
  apply run_of_finishes
  obtain ⟨before, t, tail, dec, last, ra, out, rsp, g, no, memory, installed⟩ :=
    returns_error cur heap why (r 10) (r 1) (r 2) (layout.code.after all) code.2.2
      link.1.flip sp ret aligned ptr layout.flag.2.2 off
  refine ⟨before, t, tail, dec, last, ra, out, rsp, g.trans thread, no, ?_,
    why, s, reason, path, pc, args, ?_⟩
  · intro a n stable away
    rw [memory]
    exact (setError_framed _ _ _ _ _ _ away.2.2).trans (all a n stable away)
  · have bump : Attempted (r 10) m (advanced r m) :=
      attempted _ _ _ _ _ link.1 (advanced_ordinal r m)
    exact bump.reject old layout.receiver value memory installed

/-- On a represented tokenizer with a clear error field, Next returns
the result of the independent token reader. Exhaustion leaves the
receiver intact and malformed pushes install an error. The barrier
must remain disabled and the stack check must succeed. -/
theorem returns_next (r : Nat → Word) (m : Memory) (data : Word)
    (bytes : List UInt8) (pos cap : Nat) (bound : bytes.length < 2 ^ 31)
    (fits : bytes.length ≤ cap) (limit : cap < 2 ^ 63)
    (stack : (readLE m (r 27 + 16) 8).toNat < (r 2).toNat)
    (aligned : r 1 &&& ~~~1 = r 1)
    (input : Input m (r 10) data btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase
      btcdRV64Barrier bytes pos cap)
    (link : StackSlot (frame (r 2)) (r 10) data btcdRV64Slot btcdRV64OpcodesBase
      btcdRV64SuccessBase btcdRV64Barrier bytes.length)
    (spill : StackSlot (frame (r 2) + 112) (r 10) data btcdRV64Slot btcdRV64OpcodesBase
      btcdRV64SuccessBase btcdRV64Barrier bytes.length)
    (safe : OutsideTables (r 10) 88 data bytes.length
      btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase)
    {respond : State → Option State} {protect readable : Word → Prop}
    (layout : ErrorLayout protect readable m (r 2) (r 10))
    (runtime : ErrorRuntime respond protect readable
      ⟨btcdRV64NextBase, r, m⟩ (frame (r 2)) (r 27)) :
    Run (ErrorCall respond) ⟨btcdRV64NextBase, r, m⟩ (fun t =>
      t.pc = r 1 ∧ t.regs 1 = r 1 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      (writes (r 2) (r 10)).Preserves protect m t.mem ∧
      Outcome protect readable m t.mem (r 10) data btcdRV64Slot btcdRV64OpcodesBase
        btcdRV64SuccessBase btcdRV64Barrier btcdRV64ErrorITabBase bytes pos cap (t.regs 10)) := by
  have code := layout.code.2.2
  have slot {a : Word} {n : Nat} (safe : DisjointRead (frame (r 2)) 104 a n) :
      Apart (frame (r 2)) a n := fun i hi => le_trans (by decide : 8 ≤ 104) (safe i hi)
  by_cases lt : pos < bytes.length
  · cases parsed : Script.Token.read bytes[pos] (bytes.drop (pos + 1)) with
    | none =>
      apply WithCalls.map (returns_of_failed_read r m data bytes pos cap lt bound fits limit
        stack aligned input link spill safe layout runtime parsed)
      rintro t ⟨pc, ra, sp, g, no, keep, _, _, _, _, _, _, bad⟩
      refine ⟨pc, ra, sp, g, keep, ?_⟩
      rw [Outcome, read_at lt, parsed, ite_eq_left lt]
      exact ⟨no, _, bad⟩
    | some pair =>
      obtain ⟨token, rest⟩ := pair
      apply WithCalls.map (run_of_finishes (returns_of_read r m data bytes pos cap lt bound
        fits limit layout.code.1 stack aligned input link spill safe layout.flag.2.2
        (slot code.1) code.2.2 code.2.1 parsed))
      rintro t ⟨pc, ra, sp, g, yes, keep, pub⟩
      refine ⟨pc, ra, sp, g, ?_, ?_⟩
      · exact fun a n _ away => keep a n away.2.2 (slot away.1) away.2.1
      · rw [Outcome, read_at lt, parsed]
        exact ⟨yes, pub⟩
  · have done := Nat.le_of_not_gt lt
    apply WithCalls.map (run_of_finishes (returns_false_of_stopped r m layout.code.1 stack
      (slot code.1) link.1 aligned (stopped_at_end input.view bound done)))
    rintro t ⟨pc, ra, sp, g, no, mem⟩
    refine ⟨pc, ra, sp, g, ?_, ?_⟩
    · rw [mem]
      exact fun _ _ _ away => (slot away.1).read_store _ _
    · rw [Outcome, List.drop_eq_nil_of_le done, ISA.Scan.read, ite_eq_right lt, mem]
      exact ⟨no, SameReceiver.write (fun _ _ _ => rfl) link.1⟩

end BtcLean.Impl.ISA.RV64.Next
