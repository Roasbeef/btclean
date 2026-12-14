import BtcLean.Impl.ISA.X86.EvalDupDispatch
import BtcLean.Impl.ISA.X86.EvalNopAccess
import BtcLean.Impl.ISA.X86.EvalPositive

/-!
  # Entering the x86-64 OP_DUP handler

  A locking script starting with OP_DUP has its own reader and operation
  counter. The inherited main stack remains external to both
  frames and the interpreter's initial output writes.

  Checked claims:
  * The OP_DUP charge leaves the saved CHECKSIG inputs intact.
  * The physical reader and dispatch reach the OP_DUP handler
    with the next cursor, one charge and no open conditionals.
  * Disjoint caller memory and the interpreter exit frame survive.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Dup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap out : Memory} {r regs : Nat → Word} {f : Flags}
  {base bias fn sp low fs err ret data stop canary old ptr buf array fresh : Word}
  {live : Word → Prop} {response : State → Option State} {s t u : State}
  {bytes : List UInt8} {n : Nat}

/-- The OP_DUP handler starts with one charge, the next cursor,
the original script end and a null reader allocation. -/
def AtCursor (p : Permissions) (m : Memory) (r : Nat → Word)
    (base sp fs err ret cursor stop : Word) (t : State) : Prop :=
  t.pc = base + 6656 ∧ t.fsBase = fs ∧ Live sp (r 6) t.regs ∧
    ExitFrame p t.mem base sp fs ret err r ∧ AfterRead r m t.mem sp err ∧
    readLE t.mem (sp + 184#64) 8 = cursor ∧ readLE t.mem (sp + 144#64) 8 = stop ∧
    readLE t.mem (sp + 160#64) 8 = r 7 ∧
    (readLE t.mem (sp + 96#64) 4).truncate 32 = 0 ∧
    (readLE t.mem (sp + 100#64) 4).truncate 32 = 1 ∧
    Output.Header t.mem (sp + 288#64) 0 0 0

/-- The single OP_DUP has exhausted the script. -/
def Entered (p : Permissions) (m : Memory) (r : Nat → Word)
    (base sp fs err ret stop : Word) (t : State) : Prop :=
  AtCursor p m r base sp fs err ret stop stop t

/-- A subsequent iteration uses the same reader addresses, policy,
active branch and base-script version. -/
def LoopData (r : Nat → Word) (m : Memory) (sp : Word) : Prop :=
  References m sp ∧
    (readLE m (sp + 68#64) 4).truncate 32 = (r 2).truncate 32 &&& 64 ∧
    (readLE m (sp + 112#64) 4).truncate 32 = -1 ∧
    (readLE m (sp + 168#64) 4).truncate 32 = 0

/-- Reading OP_DUP at the head advances the cursor by one, charges
one operation and follows the actual dispatch table to the handler. -/
theorem enterPrefix {tail : List UInt8}
    (prog : Program p m base sp fs err canary ret r data stop (0x76 :: tail))
    (small : (0x76 :: tail).length ≤ 10000)
    (table : Mapped (base + 1094 + 0x45e312#64) coreAMD64EvalDispatch m)
    (apart : Numeric.SeparateData r sp err (base + 1094 + 0x45e312#64)
      coreAMD64EvalDispatch.size)
    (child : DisjointRead (sp - 96) 96 (base + 1094 + 0x45e312#64)
      coreAMD64EvalDispatch.size)
    (read : UserSpan p.readable (base + 1094 + 0x45e312#64 + 156#64) 4)
    (carry : Bool := false) :
    CheckedArrives p ⟨base, r, f, m, fs⟩ (fun t =>
      AtCursor p m r base sp fs err ret (data + 1) stop t ∧
      WithInputs carry (LoopData r t.mem sp) (InputSlots t.mem sp data (r 1) r)) := by
  obtain ⟨valid, ⟨pc, rs, flags, mem, seg⟩, path, decoded, after, exit, old, inputs⟩ :=
    firstTokenCount (f := f) prog small (by decide) true
  obtain ⟨site, tls, ⟨top, bp, script⟩, ok, next, op, empty, depth, active, minimal, last,
    stack, version, refs⟩ := decoded
  dsimp only at site tls top bp script ok next op empty depth active minimal last stack version refs
  dsimp only at after exit old
  subst pc seg
  have lookup := Numeric.mappedAfterRead after child apart table
  obtain ⟨_, t, run, addr, thread, same, count, rsp, fp, saved⟩ :=
    route (n := 0) (f := flags) exit top bp ok version active op empty old
      (by decide) lookup apart.1 read
  refine ⟨valid, t, path.trans run, ⟨addr, thread, ⟨rsp, fp, saved.trans script⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, count, ?_⟩, WithInputs.intro ?_ ?_⟩
  · have image := preserve run exit.image exit.exec
    rw [same] at image ⊢
    exact (Copy.NopWrites.count sp mem).exit exit prog.reader.key.2.1 image
  · intro a k lo hi
    rw [same]
    exact ((Copy.NopWrites.count sp mem).externalRead lo hi).trans (after a k lo hi)
  · simp (disch := decide) only [same, charge, DisjointRead.read_field, next]
  · simp (disch := decide) only [same, charge, DisjointRead.read_field, last]
  · simp (disch := decide) only [same, charge, DisjointRead.read_field, stack]
  · simp (disch := decide) only [same, charge, DisjointRead.read_field, depth]
  · simp only [Output.Header, BitVec.add_assoc, BitVec.reduceAdd] at empty ⊢
    simp (disch := decide) only [same, charge, DisjointRead.read_field]
    exact empty
  · simp (disch := decide) only [LoopData, References, same, charge, DisjointRead.read_field]
    exact ⟨refs, minimal, active, version⟩
  simp (disch := decide) only [InputSlots, same, charge, DisjointRead.read_field]
  exact inputs

/-- The interpreter reads the only opcode from the supplied bytes
and follows the linked table to OP_DUP, preserving the caller frame. -/
theorem enter (prog : Program p m base sp fs err canary ret r data stop [0x76])
    (table : Mapped (base + 1094 + 0x45e312#64) coreAMD64EvalDispatch m)
    (apart : Numeric.SeparateData r sp err (base + 1094 + 0x45e312#64)
      coreAMD64EvalDispatch.size)
    (child : DisjointRead (sp - 96) 96 (base + 1094 + 0x45e312#64)
      coreAMD64EvalDispatch.size)
    (read : UserSpan p.readable (base + 1094 + 0x45e312#64 + 156#64) 4) :
    CheckedArrives p ⟨base, r, f, m, fs⟩ (Entered p m r base sp fs err ret stop) := by
  obtain ⟨ok, t, run, state, _⟩ := enterPrefix (f := f) prog (by decide) table apart child read
  rw [show (1 : Word) = stop - data from prog.view.distance.symm,
    BitVec.add_comm data, BitVec.sub_add_cancel] at state
  exact ⟨ok, t, run, state⟩

end BtcLean.Impl.ISA.X86.Eval.Dup
