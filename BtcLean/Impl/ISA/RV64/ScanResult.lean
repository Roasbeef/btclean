import BtcLean.Impl.ISA.RV64.ScanEntry
import BtcLean.Impl.ISA.RV64.Failure
import BtcLean.Impl.ISA.ScanMemory
import BtcLean.Impl.ISA.RV64.EnabledResult
import BtcLean.Impl.ISA.LiveStart

/-!
  # The linked RV64 ScriptHasOpSuccess return

  SP denotes the scanner's stack pointer after allocation. Next uses
  the 104 bytes immediately below it, the receiver spill at SP+8 and
  the tokenizer at SP+16. The scanner itself saves its link at SP.

  Checked claims:
  * The scanner and Next use 224 bytes of stack together. The barrier
    buffer and runtime helper frames are separate.
  * The nested call leaves the scanner's saved link outside its writes.
  * Protected reads outside the region restore the code and tables
    needed to establish the next tokenizer precondition.
  * Each actual call discharges the loop invariant. With sufficient
    stack, a disabled barrier and the two stated runtime contracts,
    the scanner returns one exactly when the Lean scan finds OP_SUCCESS.
  * With the barrier enabled the same equivalence holds. Each
    successful Next call leaves its processor cursor in bounds.
-/

namespace BtcLean.Impl.ISA.RV64.Scan

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Scan (found)
open BtcLean.Impl.ISA.Barrier (Chain InRange)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 8192

/-- A read misses the scanner and the entire stack area written by Next. -/
def Clear (sp a : Word) (n : Nat) : Prop := DisjointRead (Next.frame sp) 224 a n

/-- The caller can rely on every protected read outside both frames. -/
def Keep (protect : Word → Prop) (sp : Word) (m out : Memory) : Prop :=
  Outside protect (Next.frame sp) 224 m out

/-- A scanner entry supplies the runtime layout, separate stack space,
protected caller bytes, code mappings and live opcode tables. -/
structure Layout (protect readable : Word → Prop) (m : Memory) (sp data g : Word)
    (len : Nat) : Prop where
  /-- Required mappings and separation at each call to Next. -/
  next : Next.ErrorLayout protect readable m sp (sp + 16)
  /-- The full call tree misses the script and opcode tables. -/
  safe : OutsideTables (Next.frame sp) 224 data len
    btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase
  /-- The stack misses the write-barrier flag. -/
  flag : Clear sp btcdRV64Barrier 4
  /-- The scanner code is mapped. -/
  scan : Text.Mapped btcdRV64ScanBase btcdRV64Scan m
  /-- The scanner code is stable across runtime calls. -/
  protectedScan : Span protect btcdRV64ScanBase btcdRV64Scan.size
  /-- The entire stack misses the scanner code. -/
  scanText : Clear sp btcdRV64ScanBase btcdRV64Scan.size
  /-- The entire stack misses the tokenizer code. -/
  tokenizer : Clear sp btcdRV64NextBase btcdRV64Next.size
  /-- The stack misses the string trampoline. -/
  toString : Clear sp btcdRV64ConcatString4TrampolineBase btcdRV64ConcatString4Trampoline.size
  /-- The stack misses the conversion trampoline. -/
  toBox : Clear sp btcdRV64ConvTTrampolineBase btcdRV64ConvTTrampoline.size
  /-- The stack misses the string routine. -/
  concat : Clear sp btcdRV64ConcatString4Base btcdRV64ConcatString4.size
  /-- The stack misses the conversion routine. -/
  box : Clear sp btcdRV64ConvTBase btcdRV64ConvT.size
  /-- The initialized table pointer selects the pinned records. -/
  pointer : readLE m btcdRV64Slot 8 = btcdRV64OpcodesBase
  /-- Each opcode record matches its linked bytes. -/
  records : RecordsMapped btcdRV64OpcodesBase btcdRV64Opcodes m
  /-- Each success flag matches its linked byte. -/
  hits : Text.Mapped btcdRV64SuccessBase btcdRV64Success m
  /-- The initialized pointer is stable. -/
  slot : Span protect btcdRV64Slot 8
  /-- The OP_SUCCESS table is stable. -/
  flags : Span protect btcdRV64SuccessBase 256
  /-- The input bytes are protected from the runtime. -/
  script : Span protect data len
  /-- The caller's saved link is protected. -/
  caller : Span protect sp 8
  /-- The stack guard is protected. -/
  guard : Span protect (g + 16) 8
  /-- The full stack misses the stack guard. -/
  guardSafe : Clear sp (g + 16) 8
  /-- Every nested call has enough stack. -/
  stack : (readLE m (g + 16) 8).toNat < sp.toNat

variable {protect readable : Word → Prop} {m heap : Memory} {sp data g a : Word}
  {len n : Nat}

private theorem origin (sp : Word) : Next.frame sp + 104 = sp := by
  unfold Next.frame
  rw [BitVec.add_assoc]
  exact BitVec.add_zero _

/-- The scanner's 120-byte write area lies within the combined footprint. -/
theorem Clear.outer (h : Clear sp a n) : DisjointRead sp 120 a n := by
  have field : DisjointRead (Next.frame sp + 104) 120 a n :=
    DisjointRead.storeField h 104 120 (by decide)
  rwa [origin] at field

/-- The callee's entire footprint is disjoint from each outside read. -/
theorem Clear.nested (h : Clear sp a n) : (Next.writes sp (sp + 16)).Away a n :=
  ⟨fun i hi => le_trans (by decide : 104 ≤ 224) (h i hi),
    DisjointRead.storeField h 112 8 (by decide), h.outer.storeField 16 88 (by decide)⟩

/-- The saved caller link is between the local frame and receiver spill. -/
theorem caller_away (sp : Word) : (Next.writes sp (sp + 16)).Away sp 8 := by
  have fst : DisjointRead (Next.frame sp + 0#64) 104 (Next.frame sp + 104) 8 :=
    DisjointRead.atOffsets _ (by decide)
  have snd : Apart (Next.frame sp + 112) (Next.frame sp + 104) 8 :=
    DisjointRead.atOffsets _ (by decide)
  have last : DisjointRead (sp + 16) 88 (sp + 0#64) 8 :=
    DisjointRead.atOffsets _ (by decide)
  rw [BitVec.add_zero, origin] at fst
  rw [origin] at snd
  rw [BitVec.add_zero] at last
  exact ⟨fst, snd, last⟩

/-- The protected opcode records are still mapped after any number of calls. -/
theorem Layout.records_after (layout : Layout protect readable m sp data g len)
    (keep : Keep protect sp m heap) :
    RecordsMapped btcdRV64OpcodesBase btcdRV64Opcodes heap :=
  Outside.records keep layout.next.table layout.safe.2.2.1 layout.records (by decide +kernel)

/-- The initialized pointer, all opcode widths and all success bytes survive. -/
theorem Layout.live (layout : Layout protect readable m sp data g len)
    (keep : Keep protect sp m heap) :
    LiveTables heap btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase := by
  apply live_rv64 ((keep _ _ layout.slot layout.safe.2.1).trans layout.pointer)
    (layout.records_after keep)
  exact Outside.mapped keep layout.flags layout.safe.2.2.2 layout.hits

/-- The code and name requirements of Next hold in the current heap. -/
theorem Layout.current (layout : Layout protect readable m sp data g len)
    (keep : Keep protect sp m heap) :
    Next.ErrorLayout protect readable heap sp (sp + 16) :=
  { layout.next with
    code := layout.next.code.refresh keep layout.tokenizer
    toString := layout.next.toString.refresh keep layout.toString
    toBox := layout.next.toBox.refresh keep layout.toBox
    concat := layout.next.concat.refresh keep layout.concat
    box := layout.next.box.refresh keep layout.box
    names := names_rv64 (layout.records_after keep) }

/-- The scanner's represented suffix, saved link and protected caller
bytes at the beginning of an iteration. -/
def Ready (protect : Word → Prop) (sp ra data : Word) (bytes : List UInt8)
    (cap : Nat) (m : Memory) (suffix : List UInt8) (heap : Memory) : Prop :=
  Keep protect sp m heap ∧ readLE heap sp 8 = ra ∧
  ∃ pos, pos ≤ bytes.length ∧ suffix = bytes.drop pos ∧
    Input heap (sp + 16) data btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase
      btcdRV64Barrier bytes pos cap

/-- The two allocation contracts must hold at every Next entry matching
the calling convention and Ready, including cursors the scan may skip. -/
def Runtime (respond : State → Option State) (protect readable : Word → Prop)
    (sp ra data g : Word) (bytes : List UInt8) (cap : Nat) (m : Memory) : Prop :=
  ∀ suffix (r : Nat → Word) heap,
    r 1 = btcdRV64ScanBase + 112 → r 2 = sp → r 10 = sp + 16 → r 27 = g →
    Ready protect sp ra data bytes cap m suffix heap →
    Next.ErrorRuntime respond protect readable ⟨btcdRV64NextBase, r, heap⟩ (Next.frame sp) g

private theorem outerTables (layout : Layout protect readable m sp data g len) :
    OutsideTables sp 120 data len btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase := by
  have h : OutsideTables (Next.frame sp + 104) 120 data len
      btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase :=
    layout.safe.field 104 120 (by decide)
  rwa [origin] at h

/-- Each actual Next call returns the low byte and opcode required by the
scanner, and on success preserves the invariant for the remaining suffix. -/
theorem next_returns {respond : State → Option State} {ra : Word}
    {bytes : List UInt8} {cap : Nat}
    (layout : Layout protect readable m sp data g bytes.length)
    (bound : bytes.length < 2 ^ 31) (fits : bytes.length ≤ cap) (limit : cap < 2 ^ 63)
    (runtime : Runtime respond protect readable sp ra data g bytes cap m) :
    NextWith (Run (Next.ErrorCall respond)) sp ra g
      (Ready protect sp ra data bytes cap m) (Keep protect sp m) := by
  intro suffix r current link stack tok thread ready
  have service := runtime suffix r current link stack tok thread ready
  obtain ⟨keep, saved, pos, _, rfl, input⟩ := ready
  have stackOK := layout.stack
  rw [← keep _ _ layout.guard layout.guardSafe] at stackOK
  have first := layout.safe.field 0 8 (by decide)
  rw [show Next.frame sp + BitVec.ofNat 64 0 = Next.frame sp by exact BitVec.add_zero _] at first
  have callee : StackSlot (Next.frame sp) (sp + 16) data btcdRV64Slot btcdRV64OpcodesBase
      btcdRV64SuccessBase btcdRV64Barrier bytes.length :=
    ⟨fun i hi => le_trans (by decide : 8 ≤ 104) (layout.next.separate i hi), first,
      fun i hi => le_trans (by decide : 8 ≤ 224) (layout.flag i hi)⟩
  have spill : StackSlot (Next.frame sp + 112) (sp + 16) data btcdRV64Slot btcdRV64OpcodesBase
      btcdRV64SuccessBase btcdRV64Barrier bytes.length := by
    have pos8 : Next.frame sp + 112 = sp + 8 := by
      rw [show (112 : Word) = 104 + 8 by decide, ← BitVec.add_assoc, origin]
    refine ⟨?_, layout.safe.field 112 8 (by decide), layout.next.flag.2.1⟩
    rw [pos8]
    exact DisjointRead.atOffsets _ (by decide)
  have step := Next.returns_next (respond := respond) (protect := protect)
    (readable := readable) r current data bytes pos cap bound fits limit
    (by rw [thread, stack]; exact stackOK) (by rw [link]; decide)
    (by rw [tok]; exact input) (by rw [stack, tok]; exact callee)
    (by rw [stack, tok]; exact spill)
    (by rw [tok]; exact (outerTables layout).field 16 88 (by decide))
    (by rw [stack, tok]; exact layout.current keep) (by rw [stack, thread]; exact service)
  apply WithCalls.map step
  rintro t ⟨pc, _, rsp, tg, nested, result⟩
  rw [stack, tok] at nested
  rw [tok] at result
  have stable : Keep protect sp m t.mem :=
    Outside.next keep nested (fun _ _ safe => Clear.nested safe)
  have caller := (nested _ _ layout.caller (caller_away sp)).trans saved
  refine ⟨pc.trans link, rsp.trans stack, tg.trans thread, caller, stable,
    Outside.mapped stable layout.protectedScan layout.scanText layout.scan,
    layout.live stable, ?_⟩
  rw [show sp + 56 = sp + 16 + 40 by rw [BitVec.add_assoc]; rfl]
  apply result.report
  intro n le next
  exact ⟨stable, caller, n, le, rfl, next⟩

/-- For any represented script on sufficient stack, with the barrier
disabled and the two stated runtime contracts, the linked scanner
returns one iff the Lean scan finds OP_SUCCESS. It restores the caller
and preserves all protected reads outside the combined frame. -/
theorem returns_scan (r : Nat → Word) (m : Memory) (bytes : List UInt8) (cap : Nat)
    (bound : bytes.length < 2 ^ 31) (fits : bytes.length ≤ cap) (limit : cap < 2 ^ 63)
    (len : r 11 = word bytes.length) (capacity : r 12 = word cap)
    (stack : (readLE m (r 27 + 16) 8).toNat < (r 2).toNat)
    (aligned : r 1 &&& ~~~1 = r 1)
    (disabled : readLE m btcdRV64Barrier 4 = 0)
    (contents : ∀ i, ∀ hi : i < bytes.length, m (r 10 + word i) = bytes[i].toBitVec)
    {respond : State → Option State}
    (layout : Layout protect readable m (r 2 + (-104)) (r 10) (r 27) bytes.length)
    (runtime : Runtime respond protect readable (r 2 + (-104)) (r 1) (r 10) (r 27) bytes cap m) :
    Run (Next.ErrorCall respond) ⟨btcdRV64ScanBase, r, m⟩ (fun t =>
      t.pc = r 1 ∧ t.regs 1 = r 1 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.regs 10 = (if found bytes then 1 else 0) ∧
      (t.regs 10 = 1 ↔ Script.OpSuccessScan.scan bytes = .found) ∧
      Keep protect (r 2 + (-104)) m t.mem ∧
      ∀ i, ∀ hi : i < bytes.length, t.mem (r 10 + word i) = bytes[i].toBitVec) := by
  let sp := r 2 + (-104)
  have init : Ready protect sp (r 1) (r 10) bytes cap m bytes (initMemory sp r m) := by
    refine ⟨Outside.initial (framed sp r m) (fun _ _ h => Clear.outer h),
      saved_caller sp r m, 0, Nat.zero_le _, rfl, ?_⟩
    exact initial_input sp r m bytes cap len capacity (outerTables layout)
      layout.flag.outer disabled contents (layout.live (fun _ _ _ _ => rfl))
  have run := run_of_next r m bytes _ _ layout.scan stack layout.scanText.outer aligned init
    (next_returns layout bound fits limit runtime)
  apply WithCalls.map run
  rintro t ⟨pc, rsp, link, thread, value, keep⟩
  have restored : sp + 104 = r 2 := origin (r 2)
  refine ⟨pc, link, rsp.trans restored, thread, value, ?_, keep, ?_⟩
  · rw [value, found]
    by_cases hit : Script.OpSuccessScan.scan bytes = .found <;> simp [hit]
  · intro i hi
    exact (Outside.byte keep layout.script layout.safe.1 hi).trans (contents i hi)

/-! ## Enabled write barrier -/

/-- The saved words, represented suffix and current free cursor at a
scanner iteration. The cursor may change at every iteration. -/
def LiveReady (protect : Word → Prop) (sp ra data p stop : Word) (bytes : List UInt8)
    (cap : Nat) (m : Memory) (suffix : List UInt8) (heap : Memory) : Prop :=
  InRange heap p stop ∧
  Keep protect sp m heap ∧ readLE heap sp 8 = ra ∧
  ∃ pos, pos ≤ bytes.length ∧ suffix = bytes.drop pos ∧
    LiveCursor heap (sp + 16) data btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase
      btcdRV64Barrier bytes pos cap

/-- For a live scanner state the runtime provides the allocation
contracts and the reservations selected by the current width. The
processor cursor is already known to be in range before this request. -/
def EnabledRuntime (respond : State → Option State) (protect readable : Word → Prop)
    (sp ra data g p stop : Word) (bytes : List UInt8) (cap : Nat) (m : Memory) : Prop :=
  ∀ suffix (r : Nat → Word) heap,
    r 1 = btcdRV64ScanBase + 112 → r 2 = sp → r 10 = sp + 16 → r 27 = g →
    LiveReady protect sp ra data p stop bytes cap m suffix heap →
    ∀ pos, pos ≤ bytes.length → suffix = bytes.drop pos →
    Next.ErrorRuntime respond protect readable ⟨btcdRV64NextBase, r, heap⟩
      (Next.frame sp) g ∧
    (Next.writes sp (sp + 16)).Image protect heap btcdRV64GCWriteBarrier2TrampolineBase
      btcdRV64GCWriteBarrier2Trampoline ∧
    Next.ErrorBarrier respond protect readable ⟨btcdRV64NextBase, r, heap⟩
      sp g (sp + 16) ∧
    Next.ReadBarrier respond protect r heap data bytes pos cap

/-- Each successful read advances the script and leaves a valid
reservation cursor for the next iteration, including after a flush. -/
theorem next_enabled {respond : State → Option State} {ra : Word}
    {machine p stop : Word} {bytes : List UInt8} {cap : Nat}
    (layout : Layout protect readable m sp data g bytes.length)
    (bound : bytes.length < 2 ^ 31) (fits : bytes.length ≤ cap) (limit : cap < 2 ^ 63)
    (chain : Chain (fun a => Span protect a 8 ∧ Clear sp a 8) m g machine p stop)
    (runtime : EnabledRuntime respond protect readable sp ra data g p stop bytes cap m) :
    NextWith (Run (Next.Helper respond)) sp ra g
      (LiveReady protect sp ra data p stop bytes cap m) (Keep protect sp m) := by
  intro suffix r current link stack tok thread ready
  have service := runtime suffix r current link stack tok thread ready
  obtain ⟨_, keep, saved, pos, le, rfl, input⟩ := ready
  obtain ⟨alloc, jump, error, reads⟩ := service pos le rfl
  have stackOK := layout.stack
  rw [← keep _ _ layout.guard layout.guardSafe] at stackOK
  have first := layout.safe.field 0 8 (by decide)
  rw [show Next.frame sp + BitVec.ofNat 64 0 = Next.frame sp by exact BitVec.add_zero _] at first
  have callee : StackSlot (Next.frame sp) (sp + 16) data btcdRV64Slot btcdRV64OpcodesBase
      btcdRV64SuccessBase btcdRV64Barrier bytes.length :=
    ⟨fun i hi => le_trans (by decide : 8 ≤ 104) (layout.next.separate i hi), first,
      fun i hi => le_trans (by decide : 8 ≤ 224) (layout.flag i hi)⟩
  have spill : StackSlot (Next.frame sp + 112) (sp + 16) data btcdRV64Slot btcdRV64OpcodesBase
      btcdRV64SuccessBase btcdRV64Barrier bytes.length := by
    have pos8 : Next.frame sp + 112 = sp + 8 := by
      rw [show (112 : Word) = 104 + 8 by decide, ← BitVec.add_assoc, origin]
    refine ⟨?_, layout.safe.field 112 8 (by decide), layout.next.flag.2.1⟩
    rw [pos8]
    exact DisjointRead.atOffsets _ (by decide)
  have step := Next.returns_next_enabled_cursor (respond := respond) (protect := protect)
    (readable := readable) r current data bytes pos cap bound fits limit
    (by rw [thread, stack]; exact stackOK) (by rw [link]; decide)
    (by rw [tok]; exact input) (by rw [stack, tok]; exact callee)
    (by rw [stack, tok]; exact spill)
    (by rw [tok]; exact (outerTables layout).field 16 88 (by decide))
    (by rw [stack, tok]; exact layout.current keep) (by rw [stack, thread]; exact alloc)
    (by rw [stack, tok]; exact jump)
    (by rw [stack, thread, tok]; exact error) reads
  apply WithCalls.map step
  rintro t ⟨⟨pc, _, rsp, tg, nested, result⟩, inRange⟩
  rw [stack, tok] at nested
  rw [stack, tok, thread] at inRange
  rw [tok] at result
  have stable : Keep protect sp m t.mem :=
    Outside.next keep nested (fun _ _ safe => Clear.nested safe)
  have caller := (nested _ _ layout.caller (caller_away sp)).trans saved
  refine ⟨pc.trans link, rsp.trans stack, tg.trans thread, caller, stable,
    Outside.mapped stable layout.protectedScan layout.scanText layout.scan,
    layout.live stable, ?_⟩
  rw [show sp + 56 = sp + 16 + 40 by rw [BitVec.add_assoc]; rfl]
  apply result.report_success
  intro yes n le next
  have valid : InRange t.mem p stop := by
    apply inRange yes machine
    apply chain.transport
    exact fun a h => ⟨⟨h.1, h.2.nested⟩, keep a 8 h.1 h.2⟩
  exact ⟨valid, stable, caller, n, le, rfl, next⟩

/-- With the barrier enabled, the linked scanner returns one iff the
Lean scan finds OP_SUCCESS. The runtime supplies reservations only at
live states with an in-range cursor. The caller is restored on both
outcomes, given sufficient stack and the stated memory layout. -/
theorem returns_scan_enabled (r : Nat → Word) (m : Memory) (bytes : List UInt8) (cap : Nat)
    (bound : bytes.length < 2 ^ 31) (fits : bytes.length ≤ cap) (limit : cap < 2 ^ 63)
    (len : r 11 = word bytes.length) (capacity : r 12 = word cap)
    (stack : (readLE m (r 27 + 16) 8).toNat < (r 2).toNat)
    (aligned : r 1 &&& ~~~1 = r 1)
    (enabled : readLE m btcdRV64Barrier 4 ≠ 0)
    (contents : ∀ i, ∀ hi : i < bytes.length, m (r 10 + word i) = bytes[i].toBitVec)
    {respond : State → Option State}
    (layout : Layout protect readable m (r 2 + (-104)) (r 10) (r 27) bytes.length)
    {machine p stop : Word}
    (chain : Chain (fun a => Span protect a 8 ∧ Clear (r 2 + (-104)) a 8)
      m (r 27) machine p stop)
    (cursor : Clear (r 2 + (-104)) (p + 0x2550) 8)
    (valid : InRange m p stop)
    (runtime : EnabledRuntime respond protect readable (r 2 + (-104))
      (r 1) (r 10) (r 27) p stop bytes cap m) :
    Run (Next.Helper respond) ⟨btcdRV64ScanBase, r, m⟩ (fun t =>
      t.pc = r 1 ∧ t.regs 1 = r 1 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.regs 10 = (if found bytes then 1 else 0) ∧
      (t.regs 10 = 1 ↔ Script.OpSuccessScan.scan bytes = .found) ∧
      Keep protect (r 2 + (-104)) m t.mem ∧
      ∀ i, ∀ hi : i < bytes.length, t.mem (r 10 + word i) = bytes[i].toBitVec) := by
  let sp := r 2 + (-104)
  have init : LiveReady protect sp (r 1) (r 10) p stop bytes cap m bytes (initMemory sp r m) := by
    refine ⟨(framed sp r m).cursor cursor.outer valid,
      Outside.initial (framed sp r m) (fun _ _ h => Clear.outer h),
      saved_caller sp r m, 0, Nat.zero_le _, rfl, ?_⟩
    have new := fresh sp r m
    rw [len, capacity] at new
    exact new.enabled (framed sp r m) (outerTables layout)
      layout.flag.outer enabled contents (layout.live (fun _ _ _ _ => rfl))
  have run := run_of_next r m bytes _ _ layout.scan stack layout.scanText.outer aligned init
    (next_enabled layout bound fits limit chain runtime)
  apply WithCalls.map run
  rintro t ⟨pc, rsp, link, thread, value, keep⟩
  have restored : sp + 104 = r 2 := origin (r 2)
  refine ⟨pc, link, rsp.trans restored, thread, value, ?_, keep, ?_⟩
  · rw [value, found]
    by_cases hit : Script.OpSuccessScan.scan bytes = .found <;> simp [hit]
  · intro i hi
    exact (Outside.byte keep layout.script layout.safe.1 hi).trans (contents i hi)

end BtcLean.Impl.ISA.RV64.Scan
