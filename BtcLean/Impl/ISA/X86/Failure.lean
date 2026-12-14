import BtcLean.Impl.ISA.X86.ErrorRuntime
import BtcLean.Impl.ISA.Outcome
import BtcLean.Impl.ISA.X86.Success

/-!
  # A x86-64 token read from entry to return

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

namespace BtcLean.Impl.ISA.X86.Next

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE store64 readLE_store64 Apart DisjointRead)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 8192

/-- Next writes its local frame, the incoming spill slot and the receiver. -/
def writes (sp tok : Word) : Footprint := ⟨frame sp - 8, 120, frame sp + 120, tok⟩

/-- Mappings and ownership for a call that can construct a Go error.
The gap from local RSP through RSP+79 is available to the callee. -/
structure ErrorLayout (protect readable : Word → Prop) (m : Memory) (sp tok : Word) : Prop where
  /-- The linked tokenizer is mapped and stable. -/
  code : (writes sp tok).Image protect m btcdAMD64NextBase btcdAMD64Next
  /-- The string helper is the pinned symbol. -/
  concat : (writes sp tok).Image protect m btcdAMD64ConcatString4Base btcdAMD64ConcatString4
  /-- The conversion helper is the pinned symbol. -/
  box : (writes sp tok).Image protect m btcdAMD64ConvTBase btcdAMD64ConvT
  /-- Every opcode name has the checked range. -/
  names : Names m btcdAMD64OpcodesBase amdData
  /-- The opcode table stays live across calls. -/
  table : Span protect btcdAMD64OpcodesBase (256 * 32)
  /-- The local stack is disjoint from the table. -/
  records : DisjointRead (frame sp - 8) 120 btcdAMD64OpcodesBase (256 * 32)
  /-- The fixed message strings and opcode names are readable. -/
  data : Permitted readable amdData
  /-- The receiver and locals cannot overlap. -/
  separate : DisjointRead (frame sp - 8) 120 tok 88
  /-- The runtime preserves the receiver. -/
  receiver : Span protect tok 88
  /-- The caller's return address stays live. -/
  caller : Span protect sp 8
  /-- The receiver cannot overwrite the caller's return address. -/
  ret : DisjointRead tok 88 sp 8
  /-- The saved RBP stays live. -/
  link : Span protect (sp - 8) 8
  /-- The return slot reserved for CALL is outside allocations. -/
  nested : Span protect (frame sp - 8) 8
  /-- The receiver spill stays live. -/
  saved : Span protect (frame sp + 120) 8
  /-- The local copy occupies caller-owned memory. -/
  localArea : Span protect (frame sp + 80) 24
  /-- The conversion helper may read all three words. -/
  access : Span readable (frame sp + 80) 24
  /-- The barrier state stays fixed throughout the two calls. -/
  barrier : Span protect btcdAMD64Barrier 4
  /-- The caller's stores miss the flag. -/
  flag : (writes sp tok).Away btcdAMD64Barrier 4

private theorem rel (sp off : Word) : frame sp - 8 + off = frame sp + (-8 + off) := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]

private theorem bpAt (sp : Word) : frame sp - 8 + 112 = sp - 8 := by
  rw [rel, show -(8 : Word) + 112 = 104 by decide, frame, BitVec.sub_add_cancel]

private theorem atBP {sp a : Word} {n : Nat} (h : DisjointRead (frame sp - 8) 120 a n) :
    Apart (sp - 8) a n := by
  rw [← bpAt sp]
  exact h.storeField 112 8 (by decide)

private theorem atRecord {sp a : Word} {n : Nat} (h : DisjointRead (frame sp - 8) 120 a n) :
    Apart (frame sp + 72) a n := by
  have field := h.storeField 80 8 (by decide)
  rw [rel] at field
  exact field

private theorem atStack {sp a : Word} {n : Nat} (h : DisjointRead (frame sp - 8) 120 a n) :
    DisjointRead (frame sp) 104 a n := by
  have field := h.storeField 8 104 (by decide)
  rw [rel, show -(8 : Word) + BitVec.ofNat 64 8 = 0#64 by decide, BitVec.add_zero] at field
  exact field

private theorem atCall {sp a : Word} {n : Nat} (h : DisjointRead (frame sp - 8) 120 a n) :
    Apart (frame sp - 8) a n := fun i hi => le_trans (by decide : 8 ≤ 120) (h i hi)

/-- The tokenizer frame and receiver spill miss the caller return PC.
Only separation from the receiver remains to be supplied. -/
theorem caller_away {sp tok : Word} (ret : DisjointRead tok 88 sp 8) :
    (writes sp tok).Away sp 8 := by
  have ra : frame sp - 8 + 120 = sp := by
    rw [rel, show -(8 : Word) + 120 = 104 + 8 by decide, ← BitVec.add_assoc, frame,
      BitVec.sub_add_cancel, BitVec.sub_add_cancel]
  have spill : frame sp - 8 + 128 = frame sp + 120 := by rw [rel]; rfl
  refine ⟨?_, ?_, ret⟩
  · have h : DisjointRead (frame sp - 8 + 0#64) 120 (frame sp - 8 + 120) 8 :=
      DisjointRead.atOffsets _ (by decide)
    rw [BitVec.add_zero, ra] at h
    exact h
  · have h : Apart (frame sp - 8 + 128) (frame sp - 8 + 120) 8 :=
      DisjointRead.atOffsets _ (by decide)
    rw [spill, ra] at h
    exact h

private theorem before_concat {r : Nat → Word} {m : Memory} {fs : Word} {op : UInt8}
    {why : PushFailure} {err : State} (bad : AtError r m fs op why err) :
    Framed (store64 (advanced r m) (frame (r 4) + 120) (r 0)) err.mem (frame (r 4) + 72) 8 := by
  rw [bad.2.1]
  intro p n safe
  cases why
  · rfl
  · exact safe.read_store _ _
  · exact safe.read_store _ _

private theorem preserves_to_error {r : Nat → Word} {m : Memory} {fs : Word} {op : UInt8}
    {protect : Word → Prop} {why : PushFailure} {err : State} (bad : AtError r m fs op why err) :
    (writes (r 4) (r 0)).Preserves protect m err.mem := by
  intro a n _ safe
  have localPart : DisjointRead (frame (r 4) - 8) 120 a n := safe.1
  exact (before_concat bad a n (atRecord localPart)).trans
    ((safe.2.1.read_store _ _).trans
      (read_advanced (atBP localPart) (safe.2.2.storeField 32 4 (by decide)) _ _ _))

private theorem caller_fields {r : Nat → Word} {m : Memory} {fs : Word} {op : UInt8}
    {why : PushFailure} {err : State} (bad : AtError r m fs op why err)
    (apart : Apart (r 4 - 8) (r 0) 88) :
    readLE err.mem (r 4 - 8) 8 = r 5 ∧ readLE err.mem (frame (r 4) + 120) 8 = r 0 := by
  have saved : frame (r 4) + 104 = r 4 - 8 := BitVec.sub_add_cancel _ _
  have a : Apart (frame (r 4) + 72) (frame (r 4) + 104) 8 :=
    DisjointRead.atOffsets _ (by decide)
  have b : Apart (frame (r 4) + 120) (frame (r 4) + 104) 8 :=
    DisjointRead.atOffsets _ (by decide)
  rw [saved] at a b
  have ord : DisjointRead (r 0 + 32) 4 (r 4 - 8) 8 :=
    apart.flip.storeField 32 4 (by decide)
  constructor
  · rw [before_concat bad _ _ a]
    unfold advanced store64
    rw [b.read_store, ord.read_store]
    exact readLE_store64 ..
  · rw [before_concat bad _ _ (DisjointRead.atOffsets _ (by decide)), readLE_store64]

private theorem across_call {protect : Word → Prop} {sp ra : Word} {entry heap : Memory}
    (kept : Outside protect (frame sp - 8) 112
      (store64 entry (frame sp - 8) ra) heap) :
    Outside protect (frame sp - 8) 112 entry heap := by
  intro a n safe gap
  have slot : Apart (frame sp - 8) a n := fun i hi => le_trans (by decide : 8 ≤ 112) (gap i hi)
  exact (kept a n safe gap).trans (slot.read_store _ _)

private theorem before_spill (sp : Word) :
    DisjointRead (frame sp - 8) 112 (frame sp + 120) 8 := by
  have h : DisjointRead (frame sp - 8 + 0#64) 112 (frame sp - 8 + 128) 8 :=
    DisjointRead.atOffsets _ (by decide)
  rw [BitVec.add_zero, rel] at h
  exact h

private theorem before_link (sp : Word) :
    DisjointRead (frame sp - 8) 112 (sp - 8) 8 := by
  have h : DisjointRead (frame sp - 8 + 0#64) 112 (frame sp - 8 + 112) 8 :=
    DisjointRead.atOffsets _ (by decide)
  rw [BitVec.add_zero, bpAt] at h
  exact h

/-- The entry to the string helper preserves the opcode names,
the live images and the separation needed to box the error. -/
theorem ErrorLayout.atConcat {r : Nat → Word} {m : Memory} {fs : Word} {op : UInt8}
    {protect readable : Word → Prop} {why : PushFailure} {err s : State}
    (layout : ErrorLayout protect readable m (r 4) (r 0))
    (atErr : AtError r m fs op why err)
    (mem : s.mem = store64 err.mem (frame (r 4) - 8) (afterConcat why))
    (spill : Apart (frame (r 4) + 120) btcdAMD64OpcodesBase (256 * 32))
    (safe : DisjointRead (r 0) 88 btcdAMD64OpcodesBase (256 * 32)) :
    (writes (r 4) (r 0)).Preserves protect m s.mem ∧
    Names err.mem btcdAMD64OpcodesBase amdData ∧
    DisjointRead (frame (r 4)) 104 btcdAMD64NextBase btcdAMD64Next.size ∧
    DisjointRead (frame (r 4) - 8) 112 btcdAMD64ConvTBase btcdAMD64ConvT.size := by
  have early : (writes (r 4) (r 0)).Preserves protect m err.mem := preserves_to_error atErr
  refine ⟨?_, early.names layout.names layout.table ⟨layout.records, spill, safe⟩,
    atStack layout.code.2.2.1, ?_⟩
  · rw [mem]
    exact early.write (fun _ _ away => atCall away.1)
  · exact fun j hj => le_trans (by decide : 112 ≤ 120) (layout.box.2.2.1 j hj)

/-- The protected reads at the conversion return include the saved
receiver, its fields after the ordinal change and the caller frame. -/
theorem ErrorLayout.afterConversion {r : Nat → Word} {m heap : Memory} {fs : Word} {op : UInt8}
    {protect readable : Word → Prop} {why : PushFailure} {err : State}
    (layout : ErrorLayout protect readable m (r 4) (r 0))
    (atErr : AtError r m fs op why err)
    (keep : Outside protect (frame (r 4) - 8) 112
      (store64 err.mem (frame (r 4) - 8) (afterConcat why)) heap)
    (link : Apart (r 4 - 8) (r 0) 88)
    (spill : Apart (frame (r 4) + 120) (r 0) 88)
    (recordSlot : Apart (frame (r 4) + 72) (r 0) 88) :
    SameReceiver (r 0) (advanced r m) heap ∧
    (writes (r 4) (r 0)).Preserves protect m heap ∧
    readLE heap (r 4 - 8) 8 = r 5 ∧ readLE heap (frame (r 4) + 120) 8 = r 0 := by
  have sub {p : Word} {n : Nat} (h : DisjointRead (frame (r 4) - 8) 120 p n) :
      DisjointRead (frame (r 4) - 8) 112 p n :=
    fun i hi => le_trans (by decide : 112 ≤ 120) (h i hi)
  have early : (writes (r 4) (r 0)).Preserves protect m err.mem := preserves_to_error atErr
  have kept := across_call keep
  have same : SameReceiver (r 0) (advanced r m) err.mem := by
    intro off width fits'
    exact (before_concat atErr _ _ (recordSlot.field off width fits')).trans
      ((spill.field off width fits').read_store _ _)
  have old := same.across kept layout.receiver (sub layout.separate)
  have all : (writes (r 4) (r 0)).Preserves protect m heap := by
    intro a n stable away
    exact (kept a n stable (sub away.1)).trans (early a n stable away)
  obtain ⟨bp, saved⟩ := caller_fields atErr link
  have back := (kept _ _ layout.link (before_link _)).trans bp
  have ptr := (kept _ _ layout.saved (before_spill _)).trans saved
  exact ⟨old, all, back, ptr⟩

/-- A failed read from an active cursor reaches the return from
runtime.convT with the boxed error, original receiver fields after the
ordinal increment and the saved caller words. This path is independent
of the write-barrier flag. -/
theorem box_of_failed_read (r : Nat → Word) (f : Flags) (m : Memory) (fs data : Word)
    (bytes : List UInt8) (pos cap : Nat) (lt : pos < bytes.length) (bound : bytes.length < 2 ^ 31)
    (fits : bytes.length ≤ cap) (limit : cap < 2 ^ 63)
    (stack : (readLE m (r 14 + 16) 8).toNat < (r 4).toNat)
    (low : r 46 = 0) (high : r 47 = 0)
    (view : Btcd.RiscV.Tokenizer.ScriptView m (r 0) data bytes pos)
    (capacity : readLE m (r 0 + 16) 8 = word cap)
    (clear : readLE m (r 0 + 72) 8 = 0)
    (tables : LiveTables m btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase)
    (link : StackSlot (r 4 - 8) (r 0) data btcdAMD64Slot btcdAMD64OpcodesBase
      btcdAMD64SuccessBase btcdAMD64Barrier bytes.length)
    (spill : StackSlot (frame (r 4) + 120) (r 0) data btcdAMD64Slot btcdAMD64OpcodesBase
      btcdAMD64SuccessBase btcdAMD64Barrier bytes.length)
    (recordSlot : StackSlot (frame (r 4) + 72) (r 0) data btcdAMD64Slot btcdAMD64OpcodesBase
      btcdAMD64SuccessBase btcdAMD64Barrier bytes.length)
    (safe : OutsideTables (r 0) 88 data bytes.length
      btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase)
    {respond : State → Option State} {protect readable : Word → Prop}
    (layout : ErrorLayout protect readable m (r 4) (r 0))
    (runtime : ErrorRuntime respond protect readable ⟨btcdAMD64NextBase, r, f, m, fs⟩
      (frame (r 4)) (r 4 - 8) (r 14) fs)
    (bad : Script.Token.read bytes[pos] (bytes.drop (pos + 1)) = none) :
    ∃ why s entry cur cc heap, FailedAt m data bytes[pos] pos bytes.length why ∧
      Reaches ⟨btcdAMD64NextBase, r, f, m, fs⟩ s ∧ s.pc = btcdAMD64ConcatString4Base ∧
      s.mem = store64 entry (frame (r 4) - 8) (afterConcat why) ∧
      ConcatArgs entry (frame (r 4)) (r 4 - 8) (r 14) 0 0 bytes[pos] why s.regs ∧
      Through step (ErrorCall respond) ⟨btcdAMD64NextBase, r, f, m, fs⟩
        ⟨afterBox why, cur, cc, heap, fs⟩ ∧
      cur 4 = frame (r 4) ∧ cur 14 = r 14 ∧ cur 46 = 0 ∧ cur 47 = 0 ∧
      SameReceiver (r 0) (advanced r m) heap ∧
      (writes (r 4) (r 0)).Preserves protect m heap ∧
      readLE heap (r 4 - 8) 8 = r 5 ∧
      readLE heap (frame (r 4) + 120) 8 = r 0 ∧
      PackedError protect readable heap (cur 0) (message s.mem (strings s.regs)) := by
  have code := layout.code.2.2
  obtain ⟨s, path, why, err, reason, atErr, _, pc, seg, mem, args⟩ :=
    concat_of_failed_read r f m fs data bytes pos cap lt bound fits limit layout.code.1 stack
      view capacity clear tables link spill safe (atBP code.1) code.2.2
      code.2.1 recordSlot (atRecord code.1) bad
  rw [low, high] at args
  obtain ⟨first, names, text, boxSafe⟩ :=
    layout.atConcat atErr mem spill.2.1.2.2.1 safe.2.2.1
  obtain ⟨⟨q, cur, cc, heap, segment⟩, prefixPath, dest, sp, _, thread, segEq, l, h, keep, value⟩ :=
    box_of_concat runtime (Through.native path) pc seg mem args names layout.data
      (layout.concat.after first) (layout.code.after first) (layout.box.after first)
      layout.code.2.1 layout.box.2.1 layout.localArea layout.access layout.nested
      text boxSafe
  dsimp only at dest sp thread segEq l h keep value
  subst q segment
  rw [mem] at keep
  obtain ⟨old, all, back, ptr⟩ :=
    layout.afterConversion atErr keep link.1 spill.1 recordSlot.1
  exact ⟨why, s, err.mem, cur, cc, heap, reason, path, pc, mem, args,
    prefixPath, sp, thread, l, h,
    old, all, back, ptr, value⟩

/-- When Token.read fails at a live cursor, the forked Next returns
false and publishes a boxed error with the selected message. The opcode
pointer, payload slice header and protected reads outside the writes survive. -/
theorem returns_of_failed_read (r : Nat → Word) (f : Flags) (m : Memory) (fs data : Word)
    (bytes : List UInt8) (pos cap : Nat) (lt : pos < bytes.length) (bound : bytes.length < 2 ^ 31)
    (fits : bytes.length ≤ cap) (limit : cap < 2 ^ 63)
    (stack : (readLE m (r 14 + 16) 8).toNat < (r 4).toNat)
    (low : r 46 = 0) (high : r 47 = 0)
    (input : Input m (r 0) data btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase
      btcdAMD64Barrier bytes pos cap)
    (link : StackSlot (r 4 - 8) (r 0) data btcdAMD64Slot btcdAMD64OpcodesBase
      btcdAMD64SuccessBase btcdAMD64Barrier bytes.length)
    (spill : StackSlot (frame (r 4) + 120) (r 0) data btcdAMD64Slot btcdAMD64OpcodesBase
      btcdAMD64SuccessBase btcdAMD64Barrier bytes.length)
    (recordSlot : StackSlot (frame (r 4) + 72) (r 0) data btcdAMD64Slot btcdAMD64OpcodesBase
      btcdAMD64SuccessBase btcdAMD64Barrier bytes.length)
    (safe : OutsideTables (r 0) 88 data bytes.length
      btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase)
    {respond : State → Option State} {protect readable : Word → Prop}
    (layout : ErrorLayout protect readable m (r 4) (r 0))
    (runtime : ErrorRuntime respond protect readable ⟨btcdAMD64NextBase, r, f, m, fs⟩
      (frame (r 4)) (r 4 - 8) (r 14) fs)
    (bad : Script.Token.read bytes[pos] (bytes.drop (pos + 1)) = none) :
    Run (ErrorCall respond) ⟨btcdAMD64NextBase, r, f, m, fs⟩ (fun t =>
      t.pc = readLE m (r 4) 8 ∧ t.regs 4 = r 4 + 8 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧
      t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 0 = 0 ∧
      (writes (r 4) (r 0)).Preserves protect m t.mem ∧
      ∃ why s entry, FailedAt m data bytes[pos] pos bytes.length why ∧
        Reaches ⟨btcdAMD64NextBase, r, f, m, fs⟩ s ∧ s.pc = btcdAMD64ConcatString4Base ∧
        s.mem = store64 entry (frame (r 4) - 8) (afterConcat why) ∧
        ConcatArgs entry (frame (r 4)) (r 4 - 8) (r 14) 0 0 bytes[pos] why s.regs ∧
        Rejected protect readable m t.mem (r 0) btcdAMD64ErrorITabBase
          (message s.mem (strings s.regs))) := by
  have code := layout.code.2.2
  obtain ⟨why, s, entry, cur, cc, heap, reason, path, pc, mem, args,
    prefixPath, sp, thread, l, h,
    old, all, back, ptr, value⟩ :=
    box_of_failed_read r f m fs data bytes pos cap lt bound fits limit stack low high
      input.view input.capacity input.clear input.live link spill recordSlot safe layout runtime bad
  have off := (all _ _ layout.barrier layout.flag).trans input.disabled
  apply WithCalls.prepend prefixPath
  apply run_of_finishes
  obtain ⟨before, t, tail, dec, last, ra, rsp, out, g, base, ll, hh, no, memory, installed⟩ :=
    returns_error cur cc heap fs why (r 0) (readLE m (r 4) 8) (r 4) (r 5)
      (layout.code.after all) code.2.2 link.1.flip layout.ret sp back
      (all _ _ layout.caller (caller_away layout.ret)) ptr layout.flag.2.2 off
  refine ⟨before, t, tail, dec, last, ra, rsp, out, g.trans thread, base,
    ll.trans (l.trans low.symm), hh.trans (h.trans high.symm), no, ?_,
    why, s, entry, reason, path, pc, mem, args, ?_⟩
  · intro a n stable away
    rw [memory]
    exact (setError_framed _ _ _ _ _ _ away.2.2).trans (all a n stable away)
  · have bump : Attempted (r 0) m (advanced r m) :=
      attempted _ _ _ _ _ link.1 (advanced_ordinal r m)
    exact bump.reject old layout.receiver value memory installed

/-- On a represented tokenizer with a clear error field, Next returns
the result of the independent token reader. Exhaustion leaves the
receiver intact and malformed pushes install an error. The barrier
must remain disabled and the stack check must succeed. -/
theorem returns_next (r : Nat → Word) (f : Flags) (m : Memory) (fs data : Word)
    (bytes : List UInt8) (pos cap : Nat) (bound : bytes.length < 2 ^ 31)
    (fits : bytes.length ≤ cap) (limit : cap < 2 ^ 63)
    (stack : (readLE m (r 14 + 16) 8).toNat < (r 4).toNat)
    (low : r 46 = 0) (high : r 47 = 0)
    (input : Input m (r 0) data btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase
      btcdAMD64Barrier bytes pos cap)
    (link : StackSlot (r 4 - 8) (r 0) data btcdAMD64Slot btcdAMD64OpcodesBase
      btcdAMD64SuccessBase btcdAMD64Barrier bytes.length)
    (spill : StackSlot (frame (r 4) + 120) (r 0) data btcdAMD64Slot btcdAMD64OpcodesBase
      btcdAMD64SuccessBase btcdAMD64Barrier bytes.length)
    (recordSlot : StackSlot (frame (r 4) + 72) (r 0) data btcdAMD64Slot btcdAMD64OpcodesBase
      btcdAMD64SuccessBase btcdAMD64Barrier bytes.length)
    (safe : OutsideTables (r 0) 88 data bytes.length
      btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase)
    {respond : State → Option State} {protect readable : Word → Prop}
    (layout : ErrorLayout protect readable m (r 4) (r 0))
    (runtime : ErrorRuntime respond protect readable ⟨btcdAMD64NextBase, r, f, m, fs⟩
      (frame (r 4)) (r 4 - 8) (r 14) fs) :
    Run (ErrorCall respond) ⟨btcdAMD64NextBase, r, f, m, fs⟩ (fun t =>
      t.pc = readLE m (r 4) 8 ∧ t.regs 4 = r 4 + 8 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧
      t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      (writes (r 4) (r 0)).Preserves protect m t.mem ∧
      Outcome protect readable m t.mem (r 0) data btcdAMD64Slot btcdAMD64OpcodesBase
        btcdAMD64SuccessBase btcdAMD64Barrier btcdAMD64ErrorITabBase bytes pos cap (t.regs 0)) := by
  have code := layout.code.2.2
  by_cases lt : pos < bytes.length
  · cases parsed : Script.Token.read bytes[pos] (bytes.drop (pos + 1)) with
    | none =>
      apply WithCalls.map (returns_of_failed_read r f m fs data bytes pos cap lt bound fits
        limit stack low high input link spill recordSlot safe layout runtime parsed)
      rintro t ⟨pc, sp, bp, g, seg, l, h, no, keep, _, _, _, _, _, _, _, _, bad⟩
      refine ⟨pc, sp, bp, g, seg, l, h, keep, ?_⟩
      rw [Outcome, read_at lt, parsed, ite_eq_left lt]
      exact ⟨no, _, bad⟩
    | some pair =>
      obtain ⟨token, rest⟩ := pair
      apply WithCalls.map (run_of_finishes (returns_of_read r f m fs data bytes pos cap lt
        bound fits limit layout.code.1 stack layout.ret input link spill safe layout.flag.2.2
        (atBP code.1) code.2.2 code.2.1 recordSlot (atRecord code.1) low high parsed))
      rintro t ⟨pc, sp, bp, g, seg, l, h, yes, keep, pub⟩
      refine ⟨pc, sp, bp, g, seg, l, h, ?_, ?_⟩
      · exact fun a n _ away =>
          keep a n away.2.2 (atBP away.1) away.2.1 (atRecord away.1)
      · rw [Outcome, read_at lt, parsed]
        exact ⟨yes, pub⟩
  · have done := Nat.le_of_not_gt lt
    apply WithCalls.map (run_of_finishes (returns_false_of_stopped r f m fs layout.code.1
      stack (atBP code.1) link.1 (stopped_at_end input.view bound done)))
    rintro t ⟨pc, sp, bp, g, seg, l, h, no, mem⟩
    refine ⟨pc, sp, bp, g, seg, l, h, ?_, ?_⟩
    · rw [mem]
      exact fun _ _ _ away => (atBP away.1).read_store _ _
    · rw [Outcome, List.drop_eq_nil_of_le done, ISA.Scan.read, ite_eq_right lt, mem]
      exact ⟨no, SameReceiver.write (fun _ _ _ => rfl) link.1⟩

end BtcLean.Impl.ISA.X86.Next
