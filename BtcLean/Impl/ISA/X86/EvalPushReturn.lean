import BtcLean.Impl.ISA.X86.EvalSuccess
import BtcLean.Impl.ISA.X86.EvalNumeric
import BtcLean.Impl.ISA.RV64.EvalPushFrame

/-!
  # Returning from x86-64 EvalScript after a final number push

  Both callees use space below the interpreter. The only temporary
  they change inside it is a 24-byte vector starting at offset 352.
  The caller's result stack is a separate object.

  Checked claims:
  * Every other live interpreter field survives both helper calls.
  * The counter and status writes preserve the new vector and its byte.
  * From positive constant dispatch, both helpers and the interpreter
    return with a singleton stack and the original caller registers.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Numeric

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.RV64 (Span Permissions)

set_option maxRecDepth 65536

variable {live : Word → Prop} {p : Permissions} {r : Nat → Word} {m out : Memory}
  {base low sp stack fs ret buf fresh err : Word} {n : Nat}

/-- The reserved regions include the whole frame, its incoming link
and the interpreter image. A supplied status word is also live. -/
structure LiveExit (live : Word → Prop) (base sp stack err : Word) : Prop where
  /-- All interpreter bytes belong to the live image. -/
  image : Span live base coreAMD64EvalScript.size
  /-- The frame and incoming return slot remain live. -/
  frame : Span live sp 1856
  /-- The caller's stack object lies outside that frame and link. -/
  away : DisjointRead stack 24 sp 1856
  /-- The optional status slot lies outside the stack object. -/
  status : err ≠ 0 → Span live err 4 ∧ DisjointRead err 4 stack 24

/-- The caller keeps every live read outside the active helper space,
the temporary header and the caller's stack object. -/
def Preserved (live : Word → Prop) (low sp stack : Word) (m out : Memory) : Prop :=
  ∀ a j, Outside live low (sp + 352#64) a j → DisjointRead stack 24 a j →
    readLE out a j = readLE m a j

/-- A field within the interpreter frame outside the 24-byte temporary
survives the combined allocation and insertion. -/
theorem Preserved.slot (keep : Preserved live low sp stack m out)
    (reserved : LiveExit live base sp stack err) (top : sp = low + 136)
    (off : Word) (j : Nat) (fits : off.toNat + j ≤ 1856)
    (apart : off.toNat + j ≤ 352 ∨ 376 ≤ off.toNat) :
    readLE out (sp + off) j = readLE m (sp + off) j := by
  apply keep
  · refine ⟨by simpa using reserved.frame.field off.toNat j fits, ?_, ?_⟩
    · intro i hi
      rw [top, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_comm low, BitVec.add_sub_cancel,
        BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat]
      change 136 ≤ (136 + (off.toNat + i % 2 ^ 64) % 2 ^ 64) % 2 ^ 64
      omega
    · apply DisjointRead.atOffsets
      intro i
      rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
      change 24 ≤ (2 ^ 64 - 352 + (off.toNat + i.val % 2 ^ 64) % 2 ^ 64) % 2 ^ 64
      omega
  · simpa using reserved.away.field off.toNat j fits

/-- The saved registers, return address, canary and work vectors remain
available at the limit test after the two calls. -/
theorem transfer (frame : ExitFrame p m base sp fs ret err r)
    (reserved : LiveExit live base sp stack err) (top : sp = low + 136)
    (key : Outside live low (sp + 352#64) (fs + 40) 8)
    (gap : DisjointRead stack 24 (fs + 40) 8)
    (image : Mapped base coreAMD64EvalScript out)
    (keep : Preserved live low sp stack m out) :
    ExitFrame p out base sp fs ret err r := by
  have slot := keep.slot reserved top
  refine ⟨image, frame.exec, frame.access, frame.write, frame.stack,
    frame.kept.after ?_ (keep _ _ key gap) (slot _ 8 (by decide) (by decide)),
    frame.safe, frame.out, frame.apart,
    (slot _ 8 (by decide) (by decide)).trans frame.slot,
    (slot _ 1 (by decide) (by decide)).trans frame.one,
    (slot _ 8 (by decide) (by decide)).trans frame.empty,
    (slot _ 8 (by decide) (by decide)).trans frame.alt,
    (slot _ 8 (by decide) (by decide)).trans frame.last⟩
  intro off lo hi
  exact slot off 8 (by omega) (by omega)

/-- The stack object, fresh element and serialized byte survive both the
position increment and the optional success write. -/
theorem clearNumber (pos : 0 < n) (bound : n ≤ 16)
    (reserved : LiveExit live base sp stack err)
    (byte : Number.Allocation live p buf)
    (element : StackMove.Allocation (owned live buf) p fresh)
    (header : Output.Header m stack fresh (fresh + 24) (fresh + 24))
    (item : Output.Holds m fresh buf (buf + 1) (Script.ScriptNum.encode n)) :
    Output.Header (reportSuccess (increment m sp) err) stack fresh (fresh + 24) (fresh + 24) ∧
    Output.Holds (reportSuccess (increment m sp) err) fresh buf (buf + 1)
      (Script.ScriptNum.encode n) := by
  have len : (Script.ScriptNum.encode n).length = 1 := by
    rw [RV64.Eval.Numeric.encode_positive pos bound]
    rfl
  have fr : Scan.Framed m (increment m sp) (sp + 108#64) 4 :=
    fun _ _ gap => gap.read_store _ _
  have cnt := reserved.frame.field 108 4 (by decide)
  have st := reserved.away.flip.storeField 108 4 (by decide)
  have vec := (element.apart (cnt.mono (fun _ h => .inl h))).flip
  have payload : DisjointRead (sp + 108#64) 4 buf (Script.ScriptNum.encode n).length := by
    rw [len]
    exact (byte.apart cnt).flip
  refine RV64.Eval.Numeric.clearStack (m := increment m sp) (err := err)
    (header.after (fun i hi => fr _ _ (st.field i 8 hi)))
    ⟨item.1.after (fun i hi => fr _ _ (vec.field i 8 hi)),
      fun i hi => (fr.byte payload hi).trans (item.2 i hi)⟩ ?_
  intro present
  obtain ⟨span, gap⟩ := reserved.status present
  rw [len]
  exact ⟨gap, (element.apart (span.mono (fun _ h => .inl h))).flip, (byte.apart span).flip⟩

/-- The caller recovers its registers and receives true. The only stack
element holds the one-byte encoding and both fresh allocations remain
live. The counter and status updates follow the two helper calls. -/
def Returned (p : Permissions) (live : Word → Prop) (low sp stack fs ret err : Word)
    (r : Nat → Word) (m : Memory) (n : Nat) (buf fresh : Word) (t : State) : Prop :=
  t.pc = ret ∧ t.fsBase = fs ∧ GetOp.Restored r t.regs ∧ t.regs 0 = 1 ∧
  Number.Allocation live p buf ∧ StackMove.Allocation (owned live buf) p fresh ∧
  Output.Header t.mem stack fresh (fresh + 24) (fresh + 24) ∧
  Output.Holds t.mem fresh buf (buf + 1) (Script.ScriptNum.encode n) ∧
  ∃ out, Preserved live low sp stack m out ∧ t.mem = reportSuccess (increment out sp) err

/-- Positive dispatch reaches the stack limit check with a singleton
and all other live fields outside the helper frames preserved. -/
theorem pushAtLimit {regs : Nat → Word} {f : Flags} {canary : Word}
    {response : State → Option State} (pos : 0 < n) (bound : n ≤ 16)
    (frame : ExitFrame p m base sp fs ret err r)
    (reserved : LiveExit live base sp stack err)
    (top : regs 4 = sp) (bp : regs 5 = sp + 1840)
    (op : regs 6 = BitVec.ofNat 64 (80 + n))
    (tab : Mapped (base + 1094 + 0x45e312#64) coreAMD64EvalDispatch m)
    (read : UserSpan p.readable
      (base + 1094 + 0x45e312#64 + BitVec.ofNat 64 (4 * (n + 1))) 4)
    (depth : sp = low + 136) (write : UserSpan p.writable (sp - 8) 8)
    (number : Number.Inputs p (serializerLive live low) (pushLink m low (base + 1094 + 1159))
      (arguments regs low (sp + 352#64) (BitVec.ofNat 64 n)) (base + 1094 + -0x726) low fs canary)
    (safe : Stable live (base + 1094) low (sp + 352#64) stack fs (sp + 160#64))
    (move : StackMove.Inputs p live (pushLink m low (base + 1094 + 1174))
      (arguments regs low stack (sp + 352#64)) (base + 1094 + -0x1f76) (low + 32) fs canary)
    (empty : Output.Header m stack 0 0 0) (ptr : readLE m (sp + 160#64) 8 = stack)
    (first : Number.Runtime p (serializerLive live low) response (base + 1094 + -0x726) low
      ⟨base + 1094, regs, f, m, fs⟩)
    (second : SecondRuntime p live response (base + 1094) low ⟨base + 1094, regs, f, m, fs⟩) :
    ∃ rs flags out buf fresh,
      Both p live response (base + 1094) low buf fresh ⟨base + 1094, regs, f, m, fs⟩
        ⟨base + 638, rs, flags, out, fs⟩ ∧
      Registers regs rs ∧ Number.Allocation live p buf ∧
      StackMove.Allocation (owned live buf) p fresh ∧
      Output.Header out stack fresh (fresh + 24) (fresh + 24) ∧
      Output.Holds out fresh buf (buf + 1) (Script.ScriptNum.encode n) ∧
      Preserved live low sp stack m out ∧ ExitFrame p out base sp fs ret err r := by
  have fits : 1094 + 1190 ≤ coreAMD64EvalScript.size := by decide +kernel
  have code := region_mapped frame.image 1094 1190
  have ex := region_span frame.exec fits
  have span := region_span reserved.image fits
  rw [← handler_eq] at code ex span
  have tmp : regs 5 + -1488 = sp + 352#64 := by rw [bp, BitVec.add_assoc]; rfl
  have arg : regs 5 + -1680 = sp + 160#64 := by rw [bp, BitVec.add_assoc]; rfl
  have atLimit : base + BitVec.ofNat 64 1094 + -456 = base + 638 := by
    rw [BitVec.add_assoc]
    rfl
  have target := (frame.exec.2 638 (by decide +kernel)).1
  have access : UserSpan p.readable (sp + 160#64) 8 := Spend.xSlot frame.access (by decide)
  obtain ⟨⟨pc, rs, flags, out, seg⟩, buf, fresh, path, placed, _⟩ :=
    push (f := f) (response := response) pos bound op code ex tab read (top.trans depth)
      (by rw [top]; exact write)
      (by rw [tmp]; exact number) span (by rw [tmp, arg]; exact safe)
      (by rw [tmp]; exact move) empty (by rw [arg]; exact access) (by rw [arg]; exact ptr)
      (by rw [atLimit]; exact target) (by rw [VectorFrame.addZero]; exact first)
      (by rw [VectorFrame.addZero]; exact second)
  obtain ⟨dest, same, saved, byte, element, _, header, item, kept⟩ := placed
  dsimp only at dest same saved header item kept
  rw [tmp] at kept
  rw [atLimit] at dest
  subst pc seg
  rw [VectorFrame.addZero] at path
  have keep : Preserved live low sp stack m out := kept
  have exit := transfer frame reserved depth safe.key move.key.2.2.2.2.1
    (path.mapped frame.image frame.exec reserved.image) keep
  exact ⟨rs, flags, out, buf, fresh, path, saved, byte, element, header, item, keep, exit⟩

/-- Starting at the final positive constant's dispatch, an empty stack
receives the encoded number. Both helpers and the interpreter execute
their linked returns with a balanced conditional stack. -/
theorem returns_push {regs : Nat → Word} {f : Flags} {canary : Word}
    {response : State → Option State} (pos : 0 < n) (bound : n ≤ 16)
    (frame : ExitFrame p m base sp fs ret err r)
    (reserved : LiveExit live base sp stack err)
    (top : regs 4 = sp) (bp : regs 5 = sp + 1840)
    (final : readLE m (sp + 184#64) 8 = readLE m (sp + 144#64) 8)
    (balanced : (readLE m (sp + 96#64) 4).truncate 32 = 0)
    (op : regs 6 = BitVec.ofNat 64 (80 + n))
    (tab : Mapped (base + 1094 + 0x45e312#64) coreAMD64EvalDispatch m)
    (read : UserSpan p.readable
      (base + 1094 + 0x45e312#64 + BitVec.ofNat 64 (4 * (n + 1))) 4)
    (depth : sp = low + 136) (write : UserSpan p.writable (sp - 8) 8)
    (number : Number.Inputs p (serializerLive live low) (pushLink m low (base + 1094 + 1159))
      (arguments regs low (sp + 352#64) (BitVec.ofNat 64 n)) (base + 1094 + -0x726) low fs canary)
    (safe : Stable live (base + 1094) low (sp + 352#64) stack fs (sp + 160#64))
    (move : StackMove.Inputs p live (pushLink m low (base + 1094 + 1174))
      (arguments regs low stack (sp + 352#64)) (base + 1094 + -0x1f76) (low + 32) fs canary)
    (empty : Output.Header m stack 0 0 0) (ptr : readLE m (sp + 160#64) 8 = stack)
    (first : Number.Runtime p (serializerLive live low) response (base + 1094 + -0x726) low
      ⟨base + 1094, regs, f, m, fs⟩)
    (second : SecondRuntime p live response (base + 1094) low ⟨base + 1094, regs, f, m, fs⟩) :
    ∃ before after buf fresh,
      Both p live response (base + 1094) low buf fresh ⟨base + 1094, regs, f, m, fs⟩ before ∧
      firstDecode (parcels before.mem before.pc) 15 = some (.ret, 1) ∧
      CheckedStep p before after ∧
      Returned p live low sp stack fs ret err r m n buf fresh after := by
  obtain ⟨rs, flags, out, buf, fresh, path, saved, byte, element, header, item, keep, exit⟩ :=
    pushAtLimit pos bound frame reserved top bp op tab read depth write number safe move
      empty ptr first second
  have slot := keep.slot reserved depth
  have done := (slot 184#64 8 (by decide) (by decide)).trans
    (final.trans (slot 144#64 8 (by decide) (by decide)).symm)
  have zero := congrArg (BitVec.truncate 32) (slot 96#64 4 (by decide) (by decide))
  have readable : UserSpan p.readable stack 24 := move.output.2.1
  obtain ⟨before, after, run, dec, step, addr, thread, restored, ok, mem⟩ :=
    returns_last (n := 1) (f := flags) exit (saved.2.1.trans top) (saved.2.2.1.trans bp)
      readable ((slot _ 8 (by decide) (by decide)).trans ptr) header.1 header.2.1
      (by decide) done (zero.trans balanced)
  obtain ⟨result, holds⟩ := clearNumber pos bound reserved byte element header item
  exact ⟨before, after, buf, fresh, path.append run, dec, step, addr, thread, restored, ok,
    byte, element, mem.symm ▸ result, mem.symm ▸ holds, out, keep, mem⟩

end BtcLean.Impl.ISA.X86.Eval.Numeric
