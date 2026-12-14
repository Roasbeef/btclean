import BtcLean.Impl.ISA.X86.GetOpNull
import BtcLean.Impl.ISA.X86.SigOpEnd
import BtcLean.Impl.ISA.Core.CounterFrame

/-!
  # The x86-64 signature counter's reader call

  The linked call sets both output references inside the caller's
  frame and requests no payload copy. Its target is the same relocated
  function as in the reader proof.

  Checked claims:
  * Calling the linked reader returns to the actual result test with
    the token result, saved count and previous opcode.
  * The nested frame and the two output references fit below the
    caller's guard. Disjoint reads retain their original values.
  * With a map the call, reader and return to the result test use checked steps.
-/

namespace BtcLean.Impl.ISA.X86.SigOps

open BtcLean.Script BtcLean.Impl.ISA.Core.Count
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE store64 DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word extend_small word_sub)
open BtcLean.Impl.ISA.RV64 (Permissions)

set_option maxRecDepth 8192

variable {p stop base sp fs : Word} {m : Memory} {op prev : UInt8} {acc : Nat}
  {r initial : Nat → Word} {accurate : Bool}

/-- The linked displacement reaches the relocated opcode reader. -/
abbrev target (base : Word) := base + (-688)

/-- The caller reserves eight bytes for the return PC below RSP.
The opcode reader then allocates another 88 bytes. -/
abbrev Live (base sp fs : Word) (initial : Nat → Word) (m : Memory) (stop : Word) : Prop :=
  Site sp 96 m base coreAMD64SigOps (target base) coreAMD64GetOp (initial 7) stop (fs + 40)

/-- Every call returns at the Boolean test with the counter registers
intact and the output fields specified by the reader. -/
def ReadBack (base sp fs : Word) (initial : Nat → Word) (accurate : Bool)
    (m : Memory) (p : Word) (bytes : List UInt8) (prev : UInt8) (acc : Nat) (t : State) : Prop :=
  t.pc = base + 103 ∧ Held sp initial accurate t.regs ∧ t.fsBase = fs ∧
    t.regs 5 = word prev.toNat ∧ t.regs 3 = zx (word acc) ∧ Changes sp 96 m t.mem ∧
    ReadResult bytes p (readLE t.mem (sp + 16) 8) (readLE t.mem (sp + 12) 4) (t.regs 0)

variable {bytes : List UInt8}

/-- The counter may inspect the prevector and use the two stack frames,
the thread guard and both linked images. -/
structure Access (perm : Permissions) (base sp fs obj : Word) : Prop where
  /-- The counter is executable. -/
  text : UserSpan perm.executable base coreAMD64SigOps.size
  /-- The target of CALL is the executable opcode reader. -/
  reader : UserSpan perm.executable (target base) coreAMD64GetOp.size
  /-- The TLS guard is readable. -/
  tls : UserSpan perm.readable (fs + 40) 8
  /-- External storage uses the first word as a data pointer. -/
  pointer : UserSpan perm.readable obj 8
  /-- Both storage modes use the four-byte size discriminator. -/
  tag : UserSpan perm.readable (obj + 28) 4
  /-- The counter can read its frame and the caller's return address. -/
  read : UserSpan perm.readable sp 80
  /-- The counter owns its 72-byte frame. -/
  write : UserSpan perm.writable sp 72
  /-- The reader can read the 88 bytes below its return address and the address itself. -/
  below : UserSpan perm.readable (sp - word 96) 96
  /-- CALL and the reader can write the 96 bytes immediately below the counter. -/
  save : UserSpan perm.writable (sp - word 96) 96

/-- The reader's own frame and the two output fields lie inside the
writable stack space. The return slot and guard are readable. -/
theorem Access.callee {perm : Permissions} {obj : Word}
    (access : Access perm base sp fs obj)
    (script : UserSpan perm.readable p bytes.length) (area : GetOp.area r = outputs sp 96) :
    GetOp.ReaderAccess perm (target base) fs r p bytes.length := by
  refine ⟨access.reader, access.tls, ?_, ?_, ?_⟩
  · rw [area]
    exact access.below
  · rw [area]
    simpa [outputs] using access.save.field 0 88 (by decide)
  · rw [area]
    exact ⟨script, access.read.field 16 8 (by decide), access.write.field 16 8 (by decide),
      access.write.field 12 4 (by decide)⟩

private theorem linkOffset (sp : Word) :
    sp - word 96 + 88 = sp - 8 := by
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  exact congrArg (sp + ·) (by decide +kernel)

private theorem returnSlot (sp : Word) : (outputs sp 96).Clear 88 (sp - 8) 8 := by
  unfold Area.Clear outputs
  simp only [BitVec.sub_eq_add_neg]
  exact ⟨DisjointRead.atOffsets sp (by decide), DisjointRead.atOffsets sp (by decide),
    DisjointRead.atOffsets sp (by decide)⟩

private theorem invoke {mode : Option Permissions}
    (access : Need mode (fun a => Access a base sp fs (initial 7) ∧
      UserSpan a.readable p bytes.length))
    (r : Nat → Word) (f : Flags)
    (live : Live base sp fs initial m stop)
    (keep : Held sp initial accurate (put r 4 sp))
    (old : r 5 = word prev.toNat) (count : r 3 = zx (word acc))
    (view : ScriptRange m p stop bytes) (data : Outside sp 96 p bytes.length)
    (pos : readLE m (sp + 16) 8 = p) (slot : r 4 = sp - 8) (it : r 7 = sp + 16)
    (last : r 6 = stop) (dst : r 2 = sp + 12) (null : r 1 = 0) :
    ArrivesWith mode ⟨target base, r, f, store64 m (sp - 8) (base + 103), fs⟩
      (ReadBack base sp fs initial accurate m p bytes prev acc) := by
  let pushed := store64 m (sp - 8) (base + 103)
  have frame : Changes sp 96 m pushed := by
    intro a n safe
    have sep := safe.storeField 88 8 (by decide)
    erw [linkOffset] at sep
    exact sep.read_store m _
  have area : GetOp.area r = outputs sp 96 := by
    unfold GetOp.area outputs
    rw [slot, it, dst, ← linkOffset, BitVec.add_sub_cancel]
  have cursor : readLE pushed (sp + 16) 8 = p := by
    have sep : DisjointRead (sp - 8) 8 (sp + 16) 8 := by
      rw [BitVec.sub_eq_add_neg]
      exact DisjointRead.atOffsets sp (by decide)
    exact (sep.read_store m _).trans pos
  have input := view.after (out := pushed) (fun _ => frame.byte data)
  have site := live.after frame
  have entry : (GetOp.area r).Entry 88 (target base) coreAMD64GetOp pushed p (r 6) bytes := by
    rw [area, last]
    exact site.entry (by decide) input data cursor
  have guard : (GetOp.area r).Clear 88 (fs + 40) 8 := by
    rw [area]
    exact Count.clear site.canary (by decide)
  have caller : (GetOp.area r).Clear 88 (r 4) 8 := by
    rw [area, slot]
    exact returnSlot sp
  have link : readLE pushed (r 4) 8 = base + 103 := by rw [slot]; exact Scan.read_eight ..
  have returned : ArrivesWith mode ⟨target base, r, f, pushed, fs⟩
      (GetOp.Returned r fs pushed p bytes) := by
    cases mode with
    | none =>
      have atTarget : base - coreAMD64SigOpsBase + coreAMD64GetOpBase = target base := by
        rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
        exact congrArg (base + ·) (by decide +kernel)
      have reader := GetOp.returns_getScriptOp (base - coreAMD64SigOpsBase) r fs f pushed p bytes
      rw [atTarget] at reader
      obtain ⟨_, after, path, _, ret, result⟩ := reader entry guard caller null
      exact ⟨after, path.tail ret, result⟩
    | some perm =>
      obtain ⟨frameAccess, script⟩ := access perm rfl
      have canonical : (readLE pushed (r 4) 8).toNat < 2 ^ 47 := by
        rw [link]
        exact (frameAccess.text.2 103 (by decide +kernel)).1
      have run := GetOp.checked_getScriptOp (f := f) entry guard caller
        (frameAccess.callee script area) canonical null
      obtain ⟨_, after, path, _, ret, result⟩ := id run
      exact ⟨run.pc, after, path.tail ret, result⟩
  apply returned.mono
  rintro after ⟨pc, seg, regs, same, result⟩
  rw [link] at pc
  rw [it, dst] at result
  rw [area] at same
  obtain ⟨stack, bx, bp, r12, r13, r14, r15⟩ := regs
  rw [slot, BitVec.sub_add_cancel] at stack
  refine ⟨pc, ?_, seg, bp.trans old, bx.trans count,
    Count.join frame (changes same (by decide)), result⟩
  unfold Held
  rw [stack, r12, r13, r14, r15]
  exact keep

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

/-- CALL pushes the actual return PC, runs the relocated reader on
the current suffix and resumes at the Boolean test. A supplied map
checks every fetch, load, store and control transfer. -/
theorem callWithAccess {mode : Option Permissions}
    (access : Need mode (fun a => Access a base sp fs (initial 7) ∧
      UserSpan a.readable p bytes.length))
    (f : Flags) (live : Live base sp fs initial m stop)
    (keep : Held sp initial accurate r)
    (old : r 5 = word prev.toNat) (count : r 3 = zx (word acc))
    (view : ScriptRange m p stop bytes) (data : Outside sp 96 p bytes.length)
    (pos : readLE m (sp + 16) 8 = p) (last : r 6 = stop) :
    ArrivesWith mode ⟨base + 88, r, f, m, fs⟩
      (ReadBack base sp fs initial accurate m p bytes prev acc) := by
  have ex : Need mode (fun a => UserSpan a.executable base coreAMD64SigOps.size) :=
    fun a h => (access a h).1.text
  have hm := live.counter
  x86_block hm
  simp only [zeroAdd, keep.1, keep.2.1]
  refine ⟨?_, ?_⟩
  · intro a h
    have link := (access a h).1.save.field 88 8 (by decide)
    erw [linkOffset] at link
    exact link
  refine invoke access _ _ live ?_ ?_ ?_ view data pos ?_ ?_ ?_ ?_ ?_
  · exact ⟨rfl, keep.2⟩
  · exact old
  · exact count
  · rfl
  · rfl
  · exact last
  · rfl
  · rfl

/-- The counter sets the arguments, pushes the return PC and reaches
the result test through the linked reader with the exact output fields. -/
theorem call (f : Flags) (live : Live base sp fs initial m stop)
    (keep : Held sp initial accurate r)
    (old : r 5 = word prev.toNat) (count : r 3 = zx (word acc))
    (view : ScriptRange m p stop bytes) (data : Outside sp 96 p bytes.length)
    (pos : readLE m (sp + 16) 8 = p) (last : r 6 = stop) :
    Arrives ⟨base + 88, r, f, m, fs⟩ (ReadBack base sp fs initial accurate m p bytes prev acc) :=
  callWithAccess (mode := none) (by simp [Need]) f live keep old count view data pos last

end BtcLean.Impl.ISA.X86.SigOps
