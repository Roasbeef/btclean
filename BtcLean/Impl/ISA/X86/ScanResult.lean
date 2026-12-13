import BtcLean.Impl.ISA.X86.ScanEntry
import BtcLean.Impl.ISA.X86.Failure
import BtcLean.Impl.ISA.ScanMemory
import BtcLean.Impl.ISA.X86.EnabledResult
import BtcLean.Impl.ISA.LiveStart

/-!
  # The linked x86-64 ScriptHasOpSuccess return

  SP is the scanner's stack pointer after allocation. CALL writes at
  SP-8. Next uses the 120 bytes below that slot, spills the receiver at
  SP and writes the tokenizer at SP+8. The scanner saves RBP at SP+96
  and the caller PC is at SP+104.

  Checked claims:
  * The scanner and Next use 248 bytes of stack together. The barrier
    buffer and runtime helper frames are separate.
  * The nested call leaves both saved words outside its writes.
  * Protected reads outside the region restore the code and tables
    needed to establish the next tokenizer precondition.
  * Each actual call discharges the loop invariant. With sufficient
    stack, a disabled barrier and the two stated runtime contracts,
    the scanner returns one exactly when the Lean scan finds OP_SUCCESS.
  * With the barrier enabled the same equivalence holds. Each
    successful Next call leaves its processor cursor in bounds.
-/

namespace BtcLean.Impl.ISA.X86.Scan

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE store64 readLE_store64 DisjointRead Apart)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Scan (found)
open BtcLean.Impl.ISA.Barrier (Chain InRange)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 8192

/-- The low end of the combined frame includes the runtime CALL slot. -/
def bottom (sp : Word) : Word := Next.frame (sp - 8) - 8

/-- A read misses the scanner and the entire stack area written by Next. -/
def Clear (sp a : Word) (n : Nat) : Prop := DisjointRead (bottom sp) 248 a n

/-- The caller can rely on every protected read outside both frames. -/
def Keep (protect : Word → Prop) (sp : Word) (m out : Memory) : Prop :=
  Outside protect (bottom sp) 248 m out

/-- A scanner entry supplies the runtime layout, separate stack space,
protected caller bytes, code mappings and live opcode tables. -/
structure Layout (protect readable : Word → Prop) (m : Memory) (sp data g : Word)
    (len : Nat) : Prop where
  /-- Required mappings and separation at each call to Next. -/
  next : Next.ErrorLayout protect readable m (sp - 8) (sp + 8)
  /-- The full call tree misses the script and opcode tables. -/
  safe : OutsideTables (bottom sp) 248 data len
    btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase
  /-- The stack misses the write-barrier flag. -/
  flag : Clear sp btcdAMD64Barrier 4
  /-- The scanner code is mapped. -/
  scan : Mapped btcdAMD64ScanBase btcdAMD64Scan m
  /-- The scanner code is stable across runtime calls. -/
  protectedScan : Span protect btcdAMD64ScanBase btcdAMD64Scan.size
  /-- The entire stack misses the scanner code. -/
  scanText : Clear sp btcdAMD64ScanBase btcdAMD64Scan.size
  /-- The entire stack misses the tokenizer code. -/
  tokenizer : Clear sp btcdAMD64NextBase btcdAMD64Next.size
  /-- The stack misses the string routine. -/
  concat : Clear sp btcdAMD64ConcatString4Base btcdAMD64ConcatString4.size
  /-- The stack misses the conversion routine. -/
  box : Clear sp btcdAMD64ConvTBase btcdAMD64ConvT.size
  /-- The initialized table pointer selects the pinned records. -/
  pointer : readLE m btcdAMD64Slot 8 = btcdAMD64OpcodesBase
  /-- Each opcode record matches its linked bytes. -/
  records : RecordsMapped btcdAMD64OpcodesBase btcdAMD64Opcodes m
  /-- Each success flag matches its linked byte. -/
  hits : Mapped btcdAMD64SuccessBase btcdAMD64Success m
  /-- The initialized pointer is stable. -/
  slot : Span protect btcdAMD64Slot 8
  /-- The OP_SUCCESS table is stable. -/
  flags : Span protect btcdAMD64SuccessBase 256
  /-- The input bytes are protected from the runtime. -/
  script : Span protect data len
  /-- The saved RBP is protected. -/
  basePtr : Span protect (sp + 96) 8
  /-- The return address is protected. -/
  caller : Span protect (sp + 104) 8
  /-- The stack guard is protected. -/
  guard : Span protect (g + 16) 8
  /-- The full stack misses the stack guard. -/
  guardSafe : Clear sp (g + 16) 8
  /-- Every nested call has enough stack. -/
  stack : (readLE m (g + 16) 8).toNat < (sp - 8).toNat

variable {protect readable : Word → Prop} {m heap : Memory} {sp data g a : Word}
  {len n : Nat}

private theorem origin (sp : Word) : bottom sp + 128 = sp := by
  unfold bottom Next.frame
  bv_decide

private theorem callAt (sp : Word) : bottom sp + 120 = sp - 8 := by
  unfold bottom Next.frame
  bv_decide

private theorem spillAt (sp : Word) : Next.frame (sp - 8) + 120 = sp := by
  unfold Next.frame
  bv_decide

/-- The scanner's outer stack region is disjoint from every outside read. -/
theorem Clear.outer (h : Clear sp a n) : DisjointRead sp 120 a n := by
  have field : DisjointRead (bottom sp + 128) 120 a n :=
    DisjointRead.storeField h 128 120 (by decide)
  rwa [origin] at field

/-- The CALL stack slot is in the combined write region. -/
theorem Clear.call (h : Clear sp a n) : Apart (sp - 8) a n := by
  have field : Apart (bottom sp + 120) a n := DisjointRead.storeField h 120 8 (by decide)
  rwa [callAt] at field

/-- The callee's entire footprint is disjoint from each outside read. -/
theorem Clear.nested (h : Clear sp a n) : (Next.writes (sp - 8) (sp + 8)).Away a n := by
  refine ⟨fun i hi => le_trans (by decide : 120 ≤ 248) (h i hi), ?_,
    h.outer.storeField 8 88 (by decide)⟩
  change Apart (Next.frame (sp - 8) + 120) a n
  rw [spillAt]
  exact fun i hi => le_trans (by decide : 8 ≤ 120) (h.outer i hi)

private theorem saved_away (sp off : Word) (which : off = 96 ∨ off = 104) :
    (Next.writes (sp - 8) (sp + 8)).Away (sp + off) 8 ∧ Apart (sp - 8) (sp + off) 8 := by
  have head : DisjointRead (bottom sp + 0#64) 120 (bottom sp + (128 + off)) 8 :=
    DisjointRead.atOffsets _ (by rcases which with rfl | rfl <;> decide)
  rw [BitVec.add_zero, ← BitVec.add_assoc, origin] at head
  have spill : Apart (sp + 0#64) (sp + off) 8 :=
    DisjointRead.atOffsets _ (by rcases which with rfl | rfl <;> decide)
  rw [BitVec.add_zero] at spill
  have obj : DisjointRead (sp + 8) 88 (sp + off) 8 :=
    DisjointRead.atOffsets _ (by rcases which with rfl | rfl <;> decide)
  have slot : Apart (sp + -8) (sp + off) 8 :=
    DisjointRead.atOffsets _ (by rcases which with rfl | rfl <;> decide)
  rw [← BitVec.sub_eq_add_neg] at slot
  refine ⟨⟨head, ?_, obj⟩, slot⟩
  change Apart (Next.frame (sp - 8) + 120) (sp + off) 8
  rwa [spillAt]

/-- The protected opcode records are still mapped after any number of calls. -/
theorem Layout.records_after (layout : Layout protect readable m sp data g len)
    (keep : Keep protect sp m heap) :
    RecordsMapped btcdAMD64OpcodesBase btcdAMD64Opcodes heap :=
  Outside.records keep layout.next.table layout.safe.2.2.1 layout.records (by decide +kernel)

/-- The initialized pointer, all opcode widths and all success bytes survive. -/
theorem Layout.live (layout : Layout protect readable m sp data g len)
    (keep : Keep protect sp m heap) :
    LiveTables heap btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase := by
  apply live_amd64 ((keep _ _ layout.slot layout.safe.2.1).trans layout.pointer)
    (layout.records_after keep)
  exact Outside.mapped keep layout.flags layout.safe.2.2.2 layout.hits

/-- The code and name requirements of Next hold in the current heap. -/
theorem Layout.current (layout : Layout protect readable m sp data g len)
    (keep : Keep protect sp m heap) :
    Next.ErrorLayout protect readable heap (sp - 8) (sp + 8) :=
  { layout.next with
    code := layout.next.code.refresh keep layout.tokenizer
    concat := layout.next.concat.refresh keep layout.concat
    box := layout.next.box.refresh keep layout.box
    names := names_amd64 (layout.records_after keep) }

/-- The scanner's represented suffix, saved words and protected caller
bytes immediately before the scanner executes CALL. -/
def Ready (protect : Word → Prop) (sp ra bp data : Word) (bytes : List UInt8)
    (cap : Nat) (m : Memory) (suffix : List UInt8) (heap : Memory) : Prop :=
  Keep protect sp m heap ∧ readLE heap (sp + 96) 8 = bp ∧ readLE heap (sp + 104) 8 = ra ∧
  ∃ pos, pos ≤ bytes.length ∧ suffix = bytes.drop pos ∧
    Input heap (sp + 8) data btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase
      btcdAMD64Barrier bytes pos cap

/-- The two allocation contracts must hold at every Next entry matching
the calling convention and Ready, including cursors the scan may skip. -/
def Runtime (respond : State → Option State) (protect readable : Word → Prop)
    (sp ra bp data g fs : Word) (bytes : List UInt8) (cap : Nat) (m : Memory) : Prop :=
  ∀ suffix (r : Nat → Word) f heap,
    r 4 = sp - 8 → r 0 = sp + 8 → r 14 = g → r 46 = 0 → r 47 = 0 →
    Ready protect sp ra bp data bytes cap m suffix heap →
    Next.ErrorRuntime respond protect readable
      ⟨btcdAMD64NextBase, r, f, store64 heap (sp - 8) (btcdAMD64ScanBase + 95), fs⟩
      (Next.frame (sp - 8)) (sp - 8 - 8) g fs

private theorem outerTables (layout : Layout protect readable m sp data g len) :
    OutsideTables sp 120 data len btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase := by
  have h : OutsideTables (bottom sp + 128) 120 data len
      btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase :=
    layout.safe.field 128 120 (by decide)
  rwa [origin] at h

private theorem slot (layout : Layout protect readable m sp data g len)
    (off : Nat) (whereAt : off = 80 ∨ off = 112 ∨ off = 120 ∨ off = 128) :
    StackSlot (bottom sp + word off) (sp + 8) data btcdAMD64Slot btcdAMD64OpcodesBase
      btcdAMD64SuccessBase btcdAMD64Barrier len := by
  have fits : off + 8 ≤ 248 := by omega
  refine ⟨?_, layout.safe.field off 8 fits, DisjointRead.storeField layout.flag off 8 fits⟩
  have apart : Apart (bottom sp + word off) (bottom sp + (128 + 8)) 88 :=
    DisjointRead.atOffsets _ (by rcases whereAt with rfl | rfl | rfl | rfl <;> decide)
  rwa [← BitVec.add_assoc, origin] at apart

/-- The saved words are untouched by the return-address push and Next's
local writes. -/
theorem saved_after {ret off : Word}
    (nested : (Next.writes (sp - 8) (sp + 8)).Preserves protect
      (store64 m (sp - 8) ret) heap)
    (safe : Span protect (sp + off) 8) (which : off = 96 ∨ off = 104) :
    readLE heap (sp + off) 8 = readLE m (sp + off) 8 := by
  obtain ⟨away, call⟩ := saved_away sp off which
  exact (nested _ _ safe away).trans (call.read_store _ _)

private theorem offsets (sp : Word) :
    bottom sp + word 112 = sp - 8 - 8 ∧ bottom sp + word 80 = Next.frame (sp - 8) + 72 := by
  unfold bottom Next.frame word
  bv_decide

/-- Each actual Next call returns the low byte and opcode required by the
scanner, and on success preserves the invariant for the remaining suffix. -/
theorem next_returns {respond : State → Option State} {ra bp fs : Word}
    {bytes : List UInt8} {cap : Nat}
    (layout : Layout protect readable m sp data g bytes.length)
    (bound : bytes.length < 2 ^ 31) (fits : bytes.length ≤ cap) (limit : cap < 2 ^ 63)
    (runtime : Runtime respond protect readable sp ra bp data g fs bytes cap m) :
    NextWith (Run (Next.ErrorCall respond)) sp ra bp g fs
      (Ready protect sp ra bp data bytes cap m) (Keep protect sp m) := by
  intro suffix r f current stack tok thread low high ready
  have service := runtime suffix r f current stack tok thread low high ready
  obtain ⟨keep, savedBP, savedPC, pos, _, rfl, input⟩ := ready
  let pushed := store64 current (sp - 8) (btcdAMD64ScanBase + 95)
  have first : Keep protect sp m pushed := Outside.push keep (fun _ _ h => Clear.call h)
  have stackOK := layout.stack
  rw [← first _ _ layout.guard layout.guardSafe] at stackOK
  have call := slot layout 120 (by decide)
  have callee := slot layout 112 (by decide)
  have spill := slot layout 128 (by decide)
  have recordSlot := slot layout 80 (by decide)
  obtain ⟨bpAt, opAt⟩ := offsets sp
  erw [callAt] at call
  rw [bpAt] at callee
  erw [origin] at spill
  rw [opAt] at recordSlot
  have step := Next.returns_next (respond := respond) (protect := protect)
    (readable := readable) r f pushed fs data bytes pos cap bound fits limit
    (by rw [thread, stack]; exact stackOK) low high
    (by rw [tok]; exact input.spill call _) (by rw [stack, tok]; exact callee)
    (by rw [stack, tok, spillAt]; exact spill)
    (by rw [stack, tok]; exact recordSlot)
    (by rw [tok]; exact (outerTables layout).field 8 88 (by decide))
    (by rw [stack, tok]; exact layout.current first) (by rw [stack, thread]; exact service)
  apply WithCalls.map step
  rintro t ⟨pc, rsp, _, tg, seg, l, h, nested, result⟩
  rw [stack, tok] at nested
  rw [tok] at result
  unfold pushed at pc
  rw [stack, readLE_store64] at pc
  rw [stack, BitVec.sub_add_cancel] at rsp
  have stable : Keep protect sp m t.mem :=
    Outside.next first nested (fun _ _ safe => Clear.nested safe)
  have base := (saved_after nested layout.basePtr (.inl rfl)).trans savedBP
  have caller := (saved_after nested layout.caller (.inr rfl)).trans savedPC
  refine ⟨pc, rsp, tg.trans thread, seg, l.trans low, h.trans high, base, caller, stable,
    Outside.mapped stable layout.protectedScan layout.scanText layout.scan,
    layout.live stable, ?_⟩
  rw [show sp + 48 = sp + 8 + 40 by rw [BitVec.add_assoc]; rfl]
  apply result.report
  intro n le next
  exact ⟨stable, base, caller, n, le, rfl, next⟩

/-- For any represented script on sufficient stack, with the barrier
disabled and the two stated runtime contracts, the linked scanner
returns one iff the Lean scan finds OP_SUCCESS. It restores the caller
and preserves all protected reads outside the combined frame. -/
theorem returns_scan (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word)
    (bytes : List UInt8) (cap : Nat)
    (bound : bytes.length < 2 ^ 31) (fits : bytes.length ≤ cap) (limit : cap < 2 ^ 63)
    (len : r 3 = word bytes.length) (capacity : r 1 = word cap)
    (stack : (readLE m (r 14 + 16) 8).toNat < (r 4).toNat)
    (low : r 46 = 0) (high : r 47 = 0)
    (disabled : readLE m btcdAMD64Barrier 4 = 0)
    (contents : ∀ i, ∀ hi : i < bytes.length, m (r 0 + word i) = bytes[i].toBitVec)
    {respond : State → Option State}
    (layout : Layout protect readable m (frame (r 4)) (r 0) (r 14) bytes.length)
    (runtime : Runtime respond protect readable (frame (r 4))
      (readLE m (r 4) 8) (r 5) (r 0) (r 14) fs bytes cap m) :
    Run (Next.ErrorCall respond) ⟨btcdAMD64ScanBase, r, f, m, fs⟩ (fun t =>
      t.pc = readLE m (r 4) 8 ∧ t.regs 4 = r 4 + 8 ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 0 = (if found bytes then 1 else 0) ∧
      (t.regs 0 = 1 ↔ Script.OpSuccessScan.scan bytes = .found) ∧
      Keep protect (frame (r 4)) m t.mem ∧
      ∀ i, ∀ hi : i < bytes.length, t.mem (r 0 + word i) = bytes[i].toBitVec) := by
  let sp := frame (r 4)
  have init : Ready protect sp (readLE m (r 4) 8) (r 5) (r 0) bytes cap m bytes
      (initMemory r m) := by
    obtain ⟨base, caller⟩ := saved_caller r m
    refine ⟨Outside.initial (framed r m) (fun _ _ h => Clear.outer h),
      base, caller, 0, Nat.zero_le _, rfl, ?_⟩
    exact initial_input r m bytes cap len capacity (outerTables layout)
      layout.flag.outer disabled contents (layout.live (fun _ _ _ _ => rfl))
  have run := run_of_next r f m fs bytes _ _ layout.scan stack low high layout.scanText.outer init
    (next_returns layout bound fits limit runtime)
  apply WithCalls.map run
  rintro t ⟨pc, rsp, bp, thread, seg, value, keep⟩
  have restored : sp + 112 = r 4 + 8 := by unfold sp frame; bv_decide
  refine ⟨pc, rsp.trans restored, bp, thread, seg, value, ?_, keep, ?_⟩
  · rw [value, found]
    by_cases hit : Script.OpSuccessScan.scan bytes = .found <;> simp [hit]
  · intro i hi
    exact (Outside.byte keep layout.script layout.safe.1 hi).trans (contents i hi)

/-! ## Enabled write barrier -/

/-- The saved words, represented suffix and current free cursor at a
scanner iteration. The cursor may change at every iteration. -/
def LiveReady (protect : Word → Prop) (sp ra bp data p stop : Word) (bytes : List UInt8)
    (cap : Nat) (m : Memory) (suffix : List UInt8) (heap : Memory) : Prop :=
  InRange heap p stop ∧
  Keep protect sp m heap ∧ readLE heap (sp + 96) 8 = bp ∧ readLE heap (sp + 104) 8 = ra ∧
  ∃ pos, pos ≤ bytes.length ∧ suffix = bytes.drop pos ∧
    LiveCursor heap (sp + 8) data btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase
      btcdAMD64Barrier bytes pos cap

/-- For a live scanner state the runtime provides the allocation
contracts and the reservations selected by the current width. The
processor cursor is already known to be in range before this request. -/
def EnabledRuntime (respond : State → Option State) (protect readable : Word → Prop)
    (sp ra bp data g fs p stop : Word) (bytes : List UInt8) (cap : Nat) (m : Memory) : Prop :=
  ∀ suffix (r : Nat → Word) f heap,
    r 4 = sp - 8 → r 0 = sp + 8 → r 14 = g → r 46 = 0 → r 47 = 0 →
    LiveReady protect sp ra bp data p stop bytes cap m suffix heap →
    ∀ pos, pos ≤ bytes.length → suffix = bytes.drop pos →
    let entry := (store64 heap (sp - 8) (btcdAMD64ScanBase + 95))
    Next.ErrorRuntime respond protect readable ⟨btcdAMD64NextBase, r, f, entry, fs⟩
      (Next.frame (sp - 8)) (sp - 8 - 8) g fs ∧
    Next.ErrorBarrier respond protect readable ⟨btcdAMD64NextBase, r, f, entry, fs⟩
      (sp - 8) g (sp + 8) fs ∧
    Next.ReadBarrier respond protect r entry fs data bytes pos cap

/-- Each successful read advances the script and leaves a valid
reservation cursor for the next iteration, including after a flush. -/
theorem next_enabled {respond : State → Option State} {ra bp fs : Word}
    {machine p stop : Word} {bytes : List UInt8} {cap : Nat}
    (layout : Layout protect readable m sp data g bytes.length)
    (bound : bytes.length < 2 ^ 31) (fits : bytes.length ≤ cap) (limit : cap < 2 ^ 63)
    (chain : Chain (fun a => Span protect a 8 ∧ Clear sp a 8) m g machine p stop)
    (runtime : EnabledRuntime respond protect readable sp ra bp data g fs p stop bytes cap m) :
    NextWith (Run (Next.Helper respond)) sp ra bp g fs
      (LiveReady protect sp ra bp data p stop bytes cap m) (Keep protect sp m) := by
  intro suffix r f current stack tok thread low high ready
  have service := runtime suffix r f current stack tok thread low high ready
  obtain ⟨_, keep, savedBP, savedPC, pos, le, rfl, input⟩ := ready
  obtain ⟨alloc, error, reads⟩ := service pos le rfl
  let pushed := store64 current (sp - 8) (btcdAMD64ScanBase + 95)
  have first : Keep protect sp m pushed := Outside.push keep (fun _ _ h => Clear.call h)
  have stackOK := layout.stack
  rw [← first _ _ layout.guard layout.guardSafe] at stackOK
  have call := slot layout 120 (by decide)
  have callee := slot layout 112 (by decide)
  have spill := slot layout 128 (by decide)
  have recordSlot := slot layout 80 (by decide)
  obtain ⟨bpAt, opAt⟩ := offsets sp
  erw [callAt] at call
  rw [bpAt] at callee
  erw [origin] at spill
  rw [opAt] at recordSlot
  have step := Next.returns_next_enabled_cursor (respond := respond) (protect := protect)
    (readable := readable) r f pushed fs data bytes pos cap bound fits limit
    (by rw [thread, stack]; exact stackOK) low high
    (by rw [tok]; exact input.spill call _) (by rw [stack, tok]; exact callee)
    (by rw [stack, tok, spillAt]; exact spill)
    (by rw [stack, tok]; exact recordSlot)
    (by rw [tok]; exact (outerTables layout).field 8 88 (by decide))
    (by rw [stack, tok]; exact layout.current first) (by rw [stack, thread]; exact alloc)
    (by rw [stack, thread, tok]; exact error) reads
  apply WithCalls.map step
  rintro t ⟨⟨pc, rsp, _, tg, seg, l, h, nested, result⟩, inRange⟩
  rw [stack, tok] at nested
  rw [stack, tok, thread] at inRange
  rw [tok] at result
  unfold pushed at pc
  rw [stack, readLE_store64] at pc
  rw [stack, BitVec.sub_add_cancel] at rsp
  have stable : Keep protect sp m t.mem :=
    Outside.next first nested (fun _ _ safe => Clear.nested safe)
  have base := (saved_after nested layout.basePtr (.inl rfl)).trans savedBP
  have caller := (saved_after nested layout.caller (.inr rfl)).trans savedPC
  refine ⟨pc, rsp, tg.trans thread, seg, l.trans low, h.trans high, base, caller, stable,
    Outside.mapped stable layout.protectedScan layout.scanText layout.scan,
    layout.live stable, ?_⟩
  rw [show sp + 48 = sp + 8 + 40 by rw [BitVec.add_assoc]; rfl]
  apply result.report_success
  intro yes n le next
  have valid : InRange t.mem p stop := by
    apply inRange yes machine
    apply chain.transport
    exact fun a h => ⟨⟨h.1, h.2.nested⟩, first a 8 h.1 h.2⟩
  exact ⟨valid, stable, base, caller, n, le, rfl, next⟩

/-- With the barrier enabled, the linked scanner returns one iff the
Lean scan finds OP_SUCCESS. The runtime supplies reservations only at
live states with an in-range cursor. The caller is restored on both
outcomes, given sufficient stack and the stated memory layout. -/
theorem returns_scan_enabled (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word)
    (bytes : List UInt8) (cap : Nat)
    (bound : bytes.length < 2 ^ 31) (fits : bytes.length ≤ cap) (limit : cap < 2 ^ 63)
    (len : r 3 = word bytes.length) (capacity : r 1 = word cap)
    (stack : (readLE m (r 14 + 16) 8).toNat < (r 4).toNat)
    (low : r 46 = 0) (high : r 47 = 0)
    (enabled : readLE m btcdAMD64Barrier 4 ≠ 0)
    (contents : ∀ i, ∀ hi : i < bytes.length, m (r 0 + word i) = bytes[i].toBitVec)
    {respond : State → Option State}
    (layout : Layout protect readable m (frame (r 4)) (r 0) (r 14) bytes.length)
    {machine p stop : Word}
    (chain : Chain (fun a => Span protect a 8 ∧ Clear (frame (r 4)) a 8)
      m (r 14) machine p stop)
    (cursor : Clear (frame (r 4)) (p + 0x2550) 8)
    (valid : InRange m p stop)
    (runtime : EnabledRuntime respond protect readable (frame (r 4))
      (readLE m (r 4) 8) (r 5) (r 0) (r 14) fs p stop bytes cap m) :
    Run (Next.Helper respond) ⟨btcdAMD64ScanBase, r, f, m, fs⟩ (fun t =>
      t.pc = readLE m (r 4) 8 ∧ t.regs 4 = r 4 + 8 ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 0 = (if found bytes then 1 else 0) ∧
      (t.regs 0 = 1 ↔ Script.OpSuccessScan.scan bytes = .found) ∧
      Keep protect (frame (r 4)) m t.mem ∧
      ∀ i, ∀ hi : i < bytes.length, t.mem (r 0 + word i) = bytes[i].toBitVec) := by
  let sp := frame (r 4)
  have init : LiveReady protect sp (readLE m (r 4) 8) (r 5) (r 0) p stop bytes cap m bytes
      (initMemory r m) := by
    obtain ⟨base, caller⟩ := saved_caller r m
    refine ⟨(framed r m).cursor cursor.outer valid,
      Outside.initial (framed r m) (fun _ _ h => Clear.outer h),
      base, caller, 0, Nat.zero_le _, rfl, ?_⟩
    have new := fresh r m
    rw [len, capacity] at new
    exact new.enabled (framed r m) (outerTables layout)
      layout.flag.outer enabled contents (layout.live (fun _ _ _ _ => rfl))
  have run := run_of_next r f m fs bytes _ _ layout.scan stack low high layout.scanText.outer init
    (next_enabled layout bound fits limit chain runtime)
  apply WithCalls.map run
  rintro t ⟨pc, rsp, bp, thread, seg, value, keep⟩
  have restored : sp + 112 = r 4 + 8 := by unfold sp frame; bv_decide
  refine ⟨pc, rsp.trans restored, bp, thread, seg, value, ?_, keep, ?_⟩
  · rw [value, found]
    by_cases hit : Script.OpSuccessScan.scan bytes = .found <;> simp [hit]
  · intro i hi
    exact (Outside.byte keep layout.script layout.safe.1 hi).trans (contents i hi)

end BtcLean.Impl.ISA.X86.Scan
