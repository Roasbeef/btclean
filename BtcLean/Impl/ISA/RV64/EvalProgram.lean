import BtcLean.Impl.ISA.RV64.EvalFirst

/-!
  # The first decoded token from the linked RV64 interpreter entry

  Initialization writes a pending status and two execution fields.
  The first reader call then borrows 112 bytes below the interpreter
  frame and updates its two output references.

  Checked claims:
  * The initial external writes preserve a separate prevector and script.
  * The reader preserves s5 and all four saved signature arguments.
  * Every first call sees the original bytes and end pointer.
  * Reading a one-byte token preserves the interpreter's exit frame.
  * The reader preserves the position, operation count and mask at SP + 64.
  * The opcode, cursor, empty vector and active execution state at the
    dispatch test follow from the script at entry.
-/

namespace BtcLean.Impl.ISA.RV64.Eval

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {base sp data stop canary guard a : Word} {r regs : Nat → Word}
  {m heap out : Memory} {p : Permissions} {n : Nat} {op : UInt8} {tail : List UInt8}

/-- Every subrange of a read outside the interpreter outputs also
avoids those writes. -/
theorem Outside.field (h : Outside r a n) (i k : Nat) (fits : i + k ≤ n) :
    Outside r (a + word i) k :=
  ⟨h.1.field i k fits, h.2.1.field i k fits, fun nz => (h.2.2 nz).field i k fits⟩

private theorem scriptAfter (frame : Framed (pending r m) heap sp 1744)
    (space : DisjointRead sp 1744 data n) (apart : Outside r data n)
    (i : Nat) (hi : i < n) : heap (data + word i) = m (data + word i) := by
  have same := (frame _ _ (space.field i 1 (by omega))).trans
    (pending_read m (apart.field i 1 (by omega)))
  rw [readByte, readByte] at same
  simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) same

private theorem storageAfter (frame : Framed (pending r m) heap sp 1744)
    (space : DisjointRead sp 1744 (r 11) 32) (apart : Outside r (r 11) 32)
    (layout : Storage m (r 11) data n) : Storage heap (r 11) data n := by
  have ptr : readLE (pending r m) (r 11) 8 = readLE m (r 11) 8 := by
    simpa [word] using pending_read m (apart.field 0 8 (by decide))
  apply Storage.after _ frame space
  unfold Storage
  erw [ptr, pending_read m (apart.field 28 4 (by decide))]
  exact layout

private theorem readerSlot (keep : (slots sp).Preserved 112 heap out)
    (off : Word) (hi : off.toNat + 8 ≤ 1744)
    (gap : off.toNat + 8 ≤ 204 ∨ 216 ≤ off.toNat) :
    readLE out (sp + off) 8 = readLE heap (sp + off) 8 := by
  apply keep
  refine ⟨?_, ?_, ?_⟩
  · simpa [slots] using (belowReader sp).field off.toNat 8 hi
  · apply DisjointRead.atOffsets
    intro i
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    change 8 ≤ (2 ^ 64 - 208 + (off.toNat + i.val % 2 ^ 64) % 2 ^ 64) % 2 ^ 64
    omega
  · apply DisjointRead.atOffsets
    intro i
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    change 4 ≤ (2 ^ 64 - 204 + (off.toNat + i.val % 2 ^ 64) % 2 ^ 64) % 2 ^ 64
    omega

/-- Reads outside the interpreter and reader frames avoid both references. -/
theorem clearSlots (child : DisjointRead (sp + -112) 112 a n)
    (parent : DisjointRead sp 1744 a n) : (slots sp).Clear 112 a n :=
  ⟨child, parent.storeField 208 8 (by decide), parent.storeField 204 4 (by decide)⟩

/-- The reader call preserves the guard and the saved interpreter state. -/
theorem ExitFrame.afterReader (frame : ExitFrame p m heap base sp guard canary r)
    (keep : (slots sp).Preserved 112 heap out)
    (cell : DisjointRead (sp + -112) 112 (base + 0x6bba48#64) 8)
    (key : (slots sp).Clear 112 guard 8)
    (image : Text.Mapped base coreRV64EvalScript out) :
    ExitFrame p m out base sp guard canary r := by
  obtain ⟨read, ptr, gap, sep, valid, value, outside, away⟩ := frame.check
  have same := readerSlot keep
  refine ⟨image, frame.exec, frame.access, frame.aligned, frame.stack, frame.link,
    ⟨read, (keep _ _ (clearSlots cell gap)).trans ptr, gap, sep, valid,
      (keep _ _ key).trans value, outside, away⟩,
    frame.saved, ?_, frame.out, ?_, ?_, ?_⟩
  · intro off lo hi
    exact (same off hi (by omega)).trans (frame.kept off lo hi)
  · exact (same _ (by decide) (by decide)).trans frame.alt
  · exact (same _ (by decide) (by decide)).trans frame.last
  · exact (same _ (by decide) (by decide)).trans frame.empty

/-- The caller supplies the initialized interpreter, a base-version
script and the reader's code and workspace. The script and its header
must avoid execution-data and status stores as well as stack writes. -/
structure Program (p : Permissions) (m : Memory) (base sp guard canary : Word)
    (r : Nat → Word) (data stop : Word) (bytes : List UInt8) : Prop where
  /-- All four static guards are initialized. -/
  ready : Warm p m base sp
  /-- The interpreter may load its frame. -/
  access : Span p.readable sp 1744
  /-- The interpreter may spill to its frame. -/
  write : Span p.writable sp 1744
  /-- The frame supports aligned word access. -/
  aligned : sp.toNat % 8 = 0
  /-- The private frame ends at the entry stack pointer. -/
  stack : r 2 = sp + 1744
  /-- The return link is even. -/
  link : r 1 &&& ~~~1 = r 1
  /-- The requested signature version is BASE. -/
  version : (r 14).truncate 32 = 0
  /-- The guard and its pointer are readable and separate from writes. -/
  check : Canary p m base sp guard canary r
  /-- The caller supplies writable execution data and optional status. -/
  outputs : Outputs p sp r
  /-- The prevector size field is readable. -/
  size : DataAccess p.readable (r 11 + 28) 4
  /-- The prevector permits an aligned external pointer load. -/
  ptr : DataAccess p.readable (r 11) 8
  /-- Initialization cannot overwrite the script header. -/
  object : DisjointRead sp 1744 (r 11) 32 ∧ Outside r (r 11) 32
  /-- Initialization cannot overwrite the script bytes. -/
  script : DisjointRead sp 1744 data bytes.length ∧ Outside r data bytes.length
  /-- The prevector represents the script in either storage mode. -/
  storage : Storage m (r 11) data bytes.length
  /-- The bytes occupy the indicated nonwrapping address range. -/
  view : ScriptRange m data stop bytes
  /-- The reader is loaded and its private stack and outputs are safe. -/
  reader : Reader p m base sp guard data bytes.length

/-- Reads outside the reader and interpreter frames agree with the
pending execution data and status writes. -/
def AfterRead (r : Nat → Word) (m heap : Memory) (sp : Word) : Prop :=
  ∀ a n, DisjointRead (sp + -112) 112 a n → DisjointRead sp 1744 a n →
    readLE heap a n = readLE (pending r m) a n

/-- A successful read in an active base script with an empty data
vector and the original position and operation count. -/
def DecodedAt (base sp data stop : Word) (pos count : Nat) (op : UInt8)
    (r : Nat → Word) (t : State) : Prop :=
  t.pc = base + 400 ∧ Live r sp t.regs ∧ t.regs 10 = 1 ∧ t.regs 22 = 0 ∧
  t.regs 23 = word pos ∧ t.regs 24 = -1 ∧ t.regs 27 = stop ∧ References t.mem sp ∧
  readLE t.mem (sp + 96) 8 = 0 ∧ readLE t.mem (sp + 72) 8 = word count ∧
  readLE t.mem (sp + 112) 8 = r 12 &&& 64 ∧ readLE t.mem (sp + 208) 8 = data + 1 ∧
  readLE t.mem (sp + 204) 4 = word op.toNat ∧ Core.Output.Header t.mem (sp + 312) 0 0 0

/-- The linked reader has published the first opcode. The interpreter
is active and its work vectors and depth are still empty. -/
def Decoded (base sp data stop : Word) (op : UInt8) (r : Nat → Word) (t : State) : Prop :=
  DecodedAt base sp data stop 0 0 op r t

/-- An active iteration reads a one-byte token, preserves every
range outside the reader writes and retains its exit frame and signature arguments. -/
theorem readTokenFrame {pos count : Nat} {t : State} {saved : Memory}
    (waiting : Waiting base sp data stop pos count r t)
    (exit : ExitFrame p saved t.mem base sp guard canary r)
    (write : Span p.writable sp 1744)
    (size : DataAccess p.readable (r 11 + 28) 4) (ptr : DataAccess p.readable (r 11) 8)
    (reader : Reader p t.mem base sp guard data (op :: tail).length)
    (atEnd : EndAt t.mem (r 11) stop)
    (view : ScriptRange t.mem data stop (op :: tail))
    (kind : op = 0 ∨ 78 < op.toNat) (carry : Bool := false) :
    CheckedArrives p t (fun u =>
      DecodedAt base sp data stop pos count op r u ∧ (slots sp).Preserved 112 t.mem u.mem ∧
      WithInputs carry (readLE u.mem (sp + 64) 8 = readLE t.mem (sp + 64) 8)
        (u.regs 21 = t.regs 21 ∧ SigKept sp t.mem u.mem) ∧
      ExitFrame p saved u.mem base sp guard canary r) := by
  obtain ⟨pc, rs, mem⟩ := t
  obtain ⟨atLoop, live, ver, position, active, last, refs, depth, countReg,
    minimal, cursor, empty, _, _⟩ := waiting
  dsimp only at atLoop live ver position active last refs depth countReg minimal cursor empty
  dsimp only at exit
  subst pc
  have stack := live.1
  have script := live.2.2.2.2.1
  have fits : 0 + 1408 ≤ coreRV64EvalScript.size := by decide +kernel
  have code := region_mapped exit.image 0 1408
  have fetch := region_span exit.exec.2 fits
  rw [BitVec.add_zero] at code fetch
  have ex : TextAccess p base body.size := ⟨exit.exec.1, fetch⟩
  obtain ⟨t, run, addr, restored, keep, next, opcode, ok, vec⟩ :=
    readOne (r := rs) code (stack.symm ▸ exit.access) (stack.symm ▸ write)
      (stack.symm ▸ exit.aligned) (stack.symm ▸ refs) (by rw [script, last]; exact atEnd)
      (script.symm ▸ size) (script.symm ▸ ptr) ex
      (stack.symm ▸ reader) (last.symm ▸ view) (stack.symm ▸ cursor) kind (stack.symm ▸ empty)
  rw [stack] at keep next opcode vec
  have same := readerSlot keep
  simp (config := { decide := true }) only [GetOp.Restored, put_apply, ↓reduceIte] at restored
  obtain ⟨_, top, gp, tp, _, stk, obj, err, _, s5, version, index, flag, _, _, endReg⟩ := restored
  obtain ⟨_, gp0, tp0, stk0, _, err0⟩ := live
  refine ⟨t, run, ⟨addr, ⟨top.trans stack, gp.trans gp0, tp.trans tp0, stk.trans stk0,
    obj.trans script, err.trans err0⟩, ok, version.trans ver, index.trans position,
    flag.trans active, endReg.trans last, ?_, (same _ (by decide) (by decide)).trans depth,
    (same _ (by decide) (by decide)).trans countReg, (same _ (by decide) (by decide)).trans minimal,
    next, opcode, vec⟩, keep,
    WithInputs.intro (same 64 (by decide) (by decide)) ⟨s5, ?_⟩, ?_⟩
  · simp (disch := decide) only [References, same]
    exact refs
  · exact ⟨same 48 (by decide) (by decide), same 56 (by decide) (by decide),
      same 80 (by decide) (by decide), same 88 (by decide) (by decide)⟩
  · exact exit.afterReader keep reader.cell.2.2 reader.key.2 (run.mapped exit.image exit.exec.2)

/-- At any loop position, reading OP_0 or a byte above OP_PUSHDATA4
advances the cursor and leaves the counts, caller, mask and external state intact. -/
theorem readTokenKeeping {pos count : Nat} {t : State} {saved : Memory}
    (waiting : Waiting base sp data stop pos count r t)
    (frame : AfterRead r m t.mem sp)
    (exit : ExitFrame p saved t.mem base sp guard canary r)
    (write : Span p.writable sp 1744)
    (size : DataAccess p.readable (r 11 + 28) 4) (ptr : DataAccess p.readable (r 11) 8)
    (reader : Reader p t.mem base sp guard data (op :: tail).length)
    (atEnd : EndAt t.mem (r 11) stop)
    (view : ScriptRange t.mem data stop (op :: tail))
    (kind : op = 0 ∨ 78 < op.toNat) (carry : Bool := false) :
    CheckedArrives p t (fun u =>
      DecodedAt base sp data stop pos count op r u ∧ AfterRead r m u.mem sp ∧
      WithInputs carry (readLE u.mem (sp + 64) 8 = readLE t.mem (sp + 64) 8)
        (u.regs 21 = t.regs 21 ∧ SigKept sp t.mem u.mem) ∧
      ExitFrame p saved u.mem base sp guard canary r) := by
  obtain ⟨u, path, parsed, keep, mask, ready⟩ :=
    readTokenFrame waiting exit write size ptr reader atEnd view kind carry
  exact ⟨u, path, parsed, fun a n child parent =>
    (keep _ _ (clearSlots child parent)).trans (frame a n child parent), mask, ready⟩

/-- At any loop position, reading OP_0 or a byte above OP_PUSHDATA4
advances the cursor and leaves the counts, caller and external state intact. -/
theorem readToken {pos count : Nat} {t : State} {saved : Memory}
    (waiting : Waiting base sp data stop pos count r t)
    (frame : AfterRead r m t.mem sp)
    (exit : ExitFrame p saved t.mem base sp guard canary r)
    (write : Span p.writable sp 1744)
    (size : DataAccess p.readable (r 11 + 28) 4) (ptr : DataAccess p.readable (r 11) 8)
    (reader : Reader p t.mem base sp guard data (op :: tail).length)
    (atEnd : EndAt t.mem (r 11) stop)
    (view : ScriptRange t.mem data stop (op :: tail))
    (kind : op = 0 ∨ 78 < op.toNat) :
    CheckedArrives p t (fun u =>
      DecodedAt base sp data stop pos count op r u ∧ AfterRead r m u.mem sp ∧
      ExitFrame p saved u.mem base sp guard canary r) := by
  obtain ⟨u, path, decoded, kept, _, out⟩ :=
    readTokenKeeping waiting frame exit write size ptr reader atEnd view kind
  exact ⟨u, path, decoded, kept, out⟩

/-- The first call sees the original script and prevector end, a safe
reader frame and the interpreter's initialized execution fields. -/
theorem firstReader (prog : Program p m base sp guard canary r data stop (op :: tail))
    (small : (op :: tail).length ≤ 10000) (carry : Bool := false) :
    CheckedArrives p ⟨base, r, m⟩ (fun t =>
      WithInputs carry (First base sp data stop r t) (SigInputs r sp data t) ∧
      AfterRead r m t.mem sp ∧
      Reader p t.mem base sp guard data (op :: tail).length ∧
      EndAt t.mem (r 11) stop ∧ ScriptRange t.mem data stop (op :: tail) ∧
      ∃ saved, ExitFrame p saved t.mem base sp guard canary r) := by
  obtain ⟨t, init, waiting, frame, saved, exit⟩ :=
    firstIteration prog.ready prog.access prog.write prog.aligned prog.stack prog.link
      prog.version prog.check prog.outputs prog.size prog.ptr prog.object.1 prog.storage
      prog.view small carry
  have view := prog.view.after (scriptAfter frame prog.script.1 prog.script.2)
  have layout := storageAfter frame prog.object.1 prog.object.2 prog.storage
  have atEnd := layout.endAt view
  have h := prog.reader
  have reader : Reader p t.mem base sp guard data (op :: tail).length :=
    ⟨init.mapped h.code h.exec.2, h.exec, h.safe, h.script, h.byte, h.read, h.write,
      ⟨h.cell.1, exit.check.2.1, h.cell.2.2⟩, h.key⟩
  exact ⟨t, init, waiting, fun a k _ => frame a k, reader, atEnd, view, saved, exit⟩

/-- For a base program within the size limit, the linked interpreter
executes through the first reader return on OP_0 and any byte above
OP_PUSHDATA4. The mask and signature arguments survive the call. -/
theorem firstTokenWithMask (prog : Program p m base sp guard canary r data stop (op :: tail))
    (small : (op :: tail).length ≤ 10000) (kind : op = 0 ∨ 78 < op.toNat)
    (carry : Bool := false) :
    CheckedArrives p ⟨base, r, m⟩ (fun t =>
      Decoded base sp data stop op r t ∧ AfterRead r m t.mem sp ∧
      WithInputs carry (readLE t.mem (sp + 64) 8 = enabledMask) (SigInputs r sp data t) ∧
      ∃ saved, ExitFrame p saved t.mem base sp guard canary r) := by
  obtain ⟨t, init, ⟨waiting, s5, args⟩, frame, reader, atEnd, view, saved, exit⟩ :=
    firstReader prog small true
  obtain ⟨u, run, next, safe, ⟨same, ver, keep⟩, out⟩ :=
    readTokenKeeping waiting.1 frame exit prog.write prog.size prog.ptr reader atEnd view kind true
  exact ⟨u, init.trans run, next, safe,
    WithInputs.intro (same.trans waiting.2) ⟨ver.trans s5, args.after keep⟩, saved, out⟩

/-- For a base program within the size limit, the linked interpreter
executes through the first reader return on OP_0 and any byte above
OP_PUSHDATA4. The remaining script can be arbitrary. -/
theorem firstToken (prog : Program p m base sp guard canary r data stop (op :: tail))
    (small : (op :: tail).length ≤ 10000) (kind : op = 0 ∨ 78 < op.toNat) :
    CheckedArrives p ⟨base, r, m⟩ (fun t =>
      Decoded base sp data stop op r t ∧ AfterRead r m t.mem sp ∧
      ∃ saved, ExitFrame p saved t.mem base sp guard canary r) := by
  obtain ⟨u, path, decoded, frame, _, out⟩ := firstTokenWithMask prog small kind
  exact ⟨u, path, decoded, frame, out⟩

end BtcLean.Impl.ISA.RV64.Eval
