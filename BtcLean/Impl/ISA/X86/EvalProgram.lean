import BtcLean.Impl.ISA.X86.EvalFirst

/-!
  # The first decoded token from the linked x86-64 interpreter entry

  Initialization writes a pending status and two execution fields.
  The first reader call then borrows 96 bytes below the interpreter
  frame and updates its two output references.

  Checked claims:
  * The first reader preserves all four saved CHECKSIG inputs.
  * The initial external writes preserve a separate prevector and script.
  * Reading a one-byte token preserves the interpreter's exit frame.
  * The opcode, cursor, empty vector, zero count and active state
    at the dispatch test follow from the script at entry.
-/

namespace BtcLean.Impl.ISA.X86.Eval

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {base sp data stop canary fs ret err a : Word} {r : Nat → Word}
  {m heap out : Memory} {p : Permissions} {n : Nat} {f : Flags} {op : UInt8} {tail : List UInt8}

/-- Every subrange of a read outside the interpreter outputs also
avoids those writes. -/
theorem Outside.field (h : Outside err data a n) (i k : Nat) (fits : i + k ≤ n) :
    Outside err data (a + word i) k :=
  ⟨h.1.field i k fits, h.2.1.field i k fits, fun nz => (h.2.2 nz).field i k fits⟩

/-- The initial frame and output writes preserve disjoint script bytes. -/
theorem scriptAfter (frame : Framed (pending err (r 9) m) heap sp 1848)
    (space : DisjointRead sp 1848 data n) (apart : Outside err (r 9) data n)
    (i : Nat) (hi : i < n) : heap (data + word i) = m (data + word i) := by
  have same := (frame _ _ (space.field i 1 (by omega))).trans
    (pending_read m (apart.field i 1 (by omega)))
  rw [readByte, readByte] at same
  simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) same

/-- The script header retains its represented inline or external storage mode. -/
theorem storageAfter (frame : Framed (pending err (r 9) m) heap sp 1848)
    (space : DisjointRead sp 1848 (r 6) 32) (apart : Outside err (r 9) (r 6) 32)
    (layout : Storage m (r 6) data n) : Storage heap (r 6) data n := by
  have ptr : readLE (pending err (r 9) m) (r 6) 8 = readLE m (r 6) 8 := by
    simpa [word] using pending_read m (apart.field 0 8 (by decide))
  apply Storage.after _ frame space
  unfold Storage
  erw [ptr, pending_read m (apart.field 28 4 (by decide))]
  exact layout

private theorem readerSlot (keep : (slots sp).Preserved 96 heap out)
    (off : Word) (j : Nat) (hi : off.toNat + j ≤ 1856)
    (gap : off.toNat + j ≤ 180 ∨ 192 ≤ off.toNat) :
    readLE out (sp + off) j = readLE heap (sp + off) j := by
  apply keep
  refine ⟨?_, ?_, ?_⟩
  · simpa [slots] using (belowReader sp).field off.toNat j hi
  · apply DisjointRead.atOffsets
    intro i
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    change 8 ≤ (2 ^ 64 - 184 + (off.toNat + i.val % 2 ^ 64) % 2 ^ 64) % 2 ^ 64
    omega
  · apply DisjointRead.atOffsets
    intro i
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    change 4 ≤ (2 ^ 64 - 180 + (off.toNat + i.val % 2 ^ 64) % 2 ^ 64) % 2 ^ 64
    omega

/-- Reads outside the interpreter and reader frames avoid both references. -/
theorem clearSlots (child : DisjointRead (sp - 96) 96 a n)
    (parent : DisjointRead sp 1848 a n) : (slots sp).Clear 96 a n :=
  ⟨child, parent.storeField 184 8 (by decide), parent.storeField 180 4 (by decide)⟩

/-- The linked call preserves the return address, the thread canary,
all six saved registers and the fields read by the last iteration. -/
theorem ExitFrame.afterReader (frame : ExitFrame p heap base sp fs ret err r)
    (keep : (slots sp).Preserved 96 heap out)
    (key : (slots sp).Clear 96 (fs + 40) 8)
    (image : Text.Mapped base coreAMD64EvalScript out) :
    ExitFrame p out base sp fs ret err r := by
  have same := readerSlot keep
  refine ⟨image, frame.exec, frame.access, frame.write, frame.stack, ?_, frame.safe, frame.out,
    frame.apart, (same _ _ (by decide) (by decide)).trans frame.slot,
    (same _ _ (by decide) (by decide)).trans frame.one,
    (same _ _ (by decide) (by decide)).trans frame.empty,
    (same _ _ (by decide) (by decide)).trans frame.alt,
    (same _ _ (by decide) (by decide)).trans frame.last⟩
  apply frame.kept.after _ (keep _ _ key) (same _ _ (by decide) (by decide))
  intro off lo hi
  exact same _ _ (by omega) (by omega)

/-- The caller supplies an initialized interpreter, a base script and
the resources for the reader. The input survives initialization of
the execution data and optional status field. -/
structure Program (p : Permissions) (m : Memory) (base sp fs err canary ret : Word)
    (r : Nat → Word) (data stop : Word) (bytes : List UInt8) : Prop where
  /-- The linked interpreter is executable and its static guards are warm. -/
  ready : Warm p m base sp
  /-- The interpreter can read its private frame. -/
  access : UserSpan p.readable sp 1848
  /-- The interpreter can spill to its frame. -/
  write : UserSpan p.writable sp 1848
  /-- The frame supports aligned vector stores. -/
  aligned : sp.toNat % 16 = 0
  /-- RSP points to the caller's link above the private frame. -/
  stack : r 4 = sp + 1848
  /-- The requested signature version is BASE. -/
  version : (r 8).truncate 32 = 0
  /-- The seventh argument on the stack is readable. -/
  arg : UserSpan p.readable (sp + 1856#64) 8
  /-- The seventh argument is the optional status pointer. -/
  slot : readLE m (sp + 1856#64) 8 = err
  /-- The caller supplies the canary and return word. -/
  caller : Caller p m sp fs err (r 9) canary ret
  /-- The caller supplies writable execution data and optional status. -/
  outputs : Outputs p sp err (r 9)
  /-- The prevector size field is readable. -/
  size : UserSpan p.readable (r 6 + 28) 4
  /-- The prevector permits a pointer load. -/
  ptr : UserSpan p.readable (r 6) 8
  /-- Initialization cannot overwrite the script header. -/
  object : DisjointRead sp 1848 (r 6) 32 ∧ Outside err (r 9) (r 6) 32
  /-- Initialization cannot overwrite the script bytes. -/
  script : DisjointRead sp 1848 data bytes.length ∧ Outside err (r 9) data bytes.length
  /-- The prevector represents the script in either storage mode. -/
  storage : Storage m (r 6) data bytes.length
  /-- The bytes occupy the indicated nonwrapping address range. -/
  view : ScriptRange m data stop bytes
  /-- The reader is loaded and its private stack and outputs are safe. -/
  reader : Reader p m base sp fs data bytes.length

/-- Outside the reader and interpreter frames only the initial writes
to execution data and the optional status field are visible. -/
def AfterRead (r : Nat → Word) (m heap : Memory) (sp err : Word) : Prop :=
  ∀ a n, DisjointRead (sp - 96) 96 a n → DisjointRead sp 1848 a n →
    readLE heap a n = readLE (pending err (r 9) m) a n

/-- The reader has published the opcode and advanced the cursor. The
interpreter is active with its initial stack, version and push mode. -/
def Decoded (base sp fs data stop : Word) (op : UInt8) (r : Nat → Word) (t : State) : Prop :=
  t.pc = base + 533 ∧ t.fsBase = fs ∧ Live sp (r 6) t.regs ∧ t.regs 0 = 1 ∧
  readLE t.mem (sp + 184#64) 8 = data + 1 ∧ readLE t.mem (sp + 180#64) 4 = word op.toNat ∧
  Core.Output.Header t.mem (sp + 288#64) 0 0 0 ∧
  (readLE t.mem (sp + 96#64) 4).truncate 32 = 0 ∧
  (readLE t.mem (sp + 112#64) 4).truncate 32 = -1 ∧
  (readLE t.mem (sp + 68#64) 4).truncate 32 = (r 2).truncate 32 &&& 64 ∧
  readLE t.mem (sp + 144#64) 8 = stop ∧ readLE t.mem (sp + 160#64) 8 = r 7 ∧
  (readLE t.mem (sp + 168#64) 4).truncate 32 = 0 ∧ References t.mem sp

private theorem readInitial {u : State}
    (prog : Program p m base sp fs err canary ret r data stop (op :: tail))
    (kind : op = 0 ∨ 78 < op.toNat)
    (init : CheckedTrace p ⟨base, r, f, m, fs⟩ u)
    (first : First base sp fs err data stop r u)
    (saved : Retained p u.mem sp fs ret r)
    (frame : Framed (pending err (r 9) m) u.mem sp 1848) :
    ∃ t, CheckedTrace p ⟨base, r, f, m, fs⟩ t ∧
      Decoded base sp fs data stop op r t ∧ AfterRead r m t.mem sp err ∧
      ExitFrame p t.mem base sp fs ret err r ∧ (slots sp).Preserved 96 u.mem t.mem := by
  obtain ⟨pc, rs, flags, mem, seg⟩ := u
  obtain ⟨atLoop, thread, live, refs, depth, active, minimal, cursor, last, slot, stack, ver, yes,
    empty, alt, endAlt⟩ := first
  dsimp only at atLoop thread live refs depth active minimal cursor last slot stack ver yes empty
  dsimp only at alt endAlt saved frame
  subst pc seg
  obtain ⟨top, bp, script⟩ := live
  have view := prog.view.after (scriptAfter frame prog.script.1 prog.script.2)
  have layout := storageAfter frame prog.object.1 prog.object.2 prog.storage
  have image := preserve init prog.ready.text prog.ready.exec
  have fits : 0 + 2048 ≤ coreAMD64EvalScript.size := by decide +kernel
  have code := region_mapped image 0 2048
  have fetch := region_span prog.ready.exec fits
  rw [BitVec.add_zero, ← body_eq] at code fetch
  have h := prog.reader
  have reader : Reader p mem base sp fs data (op :: tail).length :=
    ⟨preserve init h.code h.exec, h.exec, h.safe, h.script, h.byte, h.read, h.write, h.key⟩
  obtain ⟨_, t, run, addr, tls, restored, keep, next, opcode, ok, vec⟩ :=
    readOne (f := flags) code prog.access prog.write top bp refs
      (by rw [script]; exact layout.endAt view) (by rw [script]; exact prog.size)
      (by rw [script]; exact prog.ptr) fetch reader view cursor kind empty
  rw [script] at restored
  have same := readerSlot keep
  obtain ⟨_, safe, key, _, _, link, _⟩ := prog.caller
  have exit : ExitFrame p mem base sp fs ret err r :=
    ⟨image, prog.ready.exec, prog.access, prog.write, prog.stack, saved, safe, prog.outputs.2.2,
      fun nz => ⟨key.2.2 nz, link.2.2 nz⟩, slot, yes, empty.1, alt, endAlt⟩
  refine ⟨t, init.trans run, ⟨addr, tls, restored, ok, next, opcode, vec, ?_, ?_, ?_,
    (same _ _ (by decide) (by decide)).trans last, (same _ _ (by decide) (by decide)).trans stack,
    ?_, ?_⟩, ?_, exit.afterReader keep h.key.2 (preserve run image prog.ready.exec), keep⟩
  · rw [same _ _ (by decide) (by decide), depth]
  · rw [same _ _ (by decide) (by decide), active]
  · rw [same _ _ (by decide) (by decide), minimal]
  · rw [same _ _ (by decide) (by decide), ver]
  · simp (disch := decide) only [References, same]
    exact refs
  · intro a n child parent
    exact (keep _ _ (clearSlots child parent)).trans (frame a n parent)

/-- The linked interpreter returns from its first reader call with the
exact opcode and cursor on OP_0 or any opcode above OP_PUSHDATA4.
The rest of the script can be arbitrary within the base size limit. -/
theorem firstToken (prog : Program p m base sp fs err canary ret r data stop (op :: tail))
    (small : (op :: tail).length ≤ 10000) (kind : op = 0 ∨ 78 < op.toNat) :
    CheckedArrives p ⟨base, r, f, m, fs⟩ (fun t =>
      Decoded base sp fs data stop op r t ∧ AfterRead r m t.mem sp err ∧
      ExitFrame p t.mem base sp fs ret err r) := by
  obtain ⟨valid, u, init, first, saved, frame⟩ :=
    firstIteration (f := f) prog.ready prog.access prog.write prog.aligned prog.stack prog.version
      prog.arg prog.slot prog.caller prog.outputs prog.size prog.ptr prog.storage prog.object.1
      small (by rw [← prog.view.distance, BitVec.add_comm, BitVec.sub_add_cancel]) prog.view.live
  obtain ⟨t, path, decoded, after, exit, _⟩ := readInitial prog kind init first saved frame
  exact ⟨valid, t, path, decoded, after, exit⟩

/-- The initial width-one read leaves the operation count at zero.
The original program and caller data outside the two frames survive. -/
theorem firstTokenCount
    (prog : Program p m base sp fs err canary ret r data stop (op :: tail))
    (small : (op :: tail).length ≤ 10000) (kind : op = 0 ∨ 78 < op.toNat)
    (carry : Bool := false) :
    CheckedArrives p ⟨base, r, f, m, fs⟩ (fun t =>
      Decoded base sp fs data stop op r t ∧ AfterRead r m t.mem sp err ∧
      ExitFrame p t.mem base sp fs ret err r ∧
      WithInputs carry ((readLE t.mem (sp + 100#64) 4).truncate 32 = 0)
        (InputSlots t.mem sp data (r 1) r)) := by
  obtain ⟨valid, u, init, first, count, saved, frame, inputs⟩ :=
    firstIterationCount (f := f) prog.ready prog.access prog.write prog.aligned prog.stack
      prog.version prog.arg prog.slot prog.caller prog.outputs prog.size prog.ptr prog.storage
      prog.object.1
      small (by rw [← prog.view.distance, BitVec.add_comm, BitVec.sub_add_cancel]) prog.view.live
      true
  obtain ⟨t, path, decoded, after, exit, keep⟩ := readInitial prog kind init first saved frame
  refine ⟨valid, t, path, decoded, after, exit, WithInputs.intro ?_ ?_⟩
  · rw [readerSlot keep _ _ (by decide) (by decide), count]
  simp (disch := decide) only [InputSlots, readerSlot keep]
  exact inputs

end BtcLean.Impl.ISA.X86.Eval
