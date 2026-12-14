import BtcLean.Impl.ISA.X86.VerifyWitness

/-!
  # x86-64 VerifyScript calls to the linked interpreter

  The verifier initializes both stack headers before the first
  call. It passes the main stack to each interpreter call and
  keeps the saved stack in its own frame.
  Each execution data object is initialized in place by byte stores
  and four unaligned SSE stores.

  Checked claims:
  * Both calls use the pinned target and the expected stack layout.
  * The script pointer, flags, checker, version and execution data match
    the corresponding verifier inputs.
  * Both calls preserve the selected witness. The second also keeps
    the P2SH bit saved after the first call.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Core.Output (Header)

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {f : Flags} {m heap : Memory}
  {base sp fs canary err : Word}

/-- The loaded direct call displacement reaches the same interpreter
after applying the common image bias. -/
theorem eval_location (bias : Word) :
    bias + coreAMD64VerifyScriptBase + -27984 = bias + coreAMD64EvalScriptBase := by
  rw [BitVec.add_assoc]
  rfl

/-- The pointer to the main vector and both three-word headers. -/
def Stacks (sp : Word) (m : Memory) : Prop :=
  readLE m (sp + 1920#64) 8 = sp + 1984#64 ∧
  readLE m (sp + 1984#64) 8 = 0 ∧ readLE m (sp + 1992#64) 8 = 0 ∧
  readLE m (sp + 2000#64) 8 = 0 ∧ readLE m (sp + 2016#64) 8 = 0 ∧
  readLE m (sp + 2024#64) 8 = 0 ∧ readLE m (sp + 2032#64) 8 = 0

/-- Register arguments and the stack words for the seventh argument and return PC. -/
def EvalCall (base sp fs : Word) (r : Nat → Word) (link script data : Word) (t : State) : Prop :=
  t.pc = base + -27984 ∧ t.fsBase = fs ∧ t.regs 4 = sp + 1848 ∧ t.regs 5 = sp + 2624 ∧
  t.regs 15 = r 9 ∧ t.regs 7 = sp + 1984 ∧ t.regs 6 = script ∧
  (t.regs 2).truncate 32 = (r 1).truncate 32 ∧ t.regs 1 = r 8 ∧ t.regs 8 = 0 ∧
  t.regs 9 = sp + data ∧ readLE t.mem (sp + 1856#64) 8 = r 9 ∧
  readLE t.mem (sp + 1848#64) 8 = base + link

private theorem zeroAdd (a : Word) : 0 + a = a := BitVec.zero_add a

private theorem resume {addr : Word} {post : State → Prop}
    (mapped : Mapped base part m) (safe : DisjointRead sp 2632 base part.size)
    (frame : Framed m heap sp 2568)
    (run : Mapped base part heap →
      Framed m heap sp 2568 → CheckedArrives p ⟨addr, regs, f, heap, fs⟩ post) :
    CheckedArrives p ⟨addr, regs, f, heap, fs⟩ post :=
  run (frame.mapped (fun i hi => le_trans (by decide : 2568 ≤ 2632) (safe i hi)) mapped) frame

private theorem align {off : Word} (aligned : sp.toNat % 16 = 0)
    (even : off.toNat % 16 = 0) : (sp + off).toNat % 16 = 0 := by
  rw [BitVec.toNat_add]
  omega

local macro "normalize " live:ident : tactic =>
  `(tactic|
    simp (config := { failIfUnchanged := false }) only
      [$live:term.1, $live:term.2.1, $live:term.2.2, zeroAdd, BitVec.sub_eq_add_neg,
        BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd])

local macro "saveIn " image:ident safe:ident live:ident read:ident write:ident : tactic =>
  `(tactic|
    (normalize $live
     repeat refine ⟨Spend.xSlot $read (by decide), ?_⟩
     refine ⟨Spend.xSlot $write (by decide), ?_⟩
     apply resume $image $safe
     · apply Framed.write
       · decide
       · assumption
     intro current kept
     x86_block current))

local macro "storePair " image:ident safe:ident live:ident write:ident : tactic =>
  `(tactic|
    (normalize $live
     refine ⟨Spend.xSlot $write (by decide), ?_⟩
     try refine ⟨align (by assumption) (by decide), ?_⟩
     apply resume $image $safe
     · apply Framed.write
       · decide
       apply Framed.write
       · decide
       assumption
     intro current kept
     x86_block current))

private theorem low (w : Word) :
    ((w.truncate 32).zeroExtend 64).truncate 32 = w.truncate 32 := by
  bv_decide

set_option maxHeartbeats 2700000 in
-- Include the linked initialization stores, the argument push and CALL.
/-- The first call passes the input script and empty main stack
at base version. The verifier retains the selected witness. -/
theorem firstSaved (mapped : Mapped base part m)
    (safe : DisjointRead sp 2632 base part.size)
    (access : UserSpan p.readable sp 2632) (write : UserSpan p.writable sp 2632)
    (aligned : sp.toNat % 16 = 0) (live : Live sp (r 9) regs) (inputs : Inputs m sp r)
    (target : (base + -27984).toNat < 2 ^ 47)
    (ex : UserSpan p.executable base part.size) :
    CheckedArrives p ⟨base + 163, regs, f, m, fs⟩ (fun t =>
      EvalCall base sp fs r 324 (r 7) 2176 t ∧ Framed m t.mem sp 2568 ∧
      readLE t.mem (sp + 1952#64) 8 = readLE m (sp + 1952#64) 8 ∧
      Stacks sp t.mem ∧ Inputs t.mem sp r) := by
  have initial : Framed m m sp 2568 := fun _ _ _ => rfl
  x86_block mapped
  iterate 8 saveIn mapped safe live access write
  iterate 6 storePair mapped safe live write
  saveIn mapped safe live access write
  rename_i image frame
  normalize live
  refine ⟨Spend.xSlot write (by decide), target, _, .refl, ?_, Framed.write (by decide) frame,
    ?_⟩
  · simp (config := { decide := true }) (disch := decide) only [EvalCall, put_apply,
      ↓reduceIte, DisjointRead.read_field, Scan.read_eight, live.2.2,
      inputs.1, inputs.2.2.1, true_and]
    rw [low]
    exact ⟨rfl, rfl, live.2.1, rfl, inputs.2.2.2.1, rfl, rfl⟩
  · dsimp only
    simp (disch := decide) only [Stacks, Inputs, DisjointRead.read_field, Scan.read_eight,
      true_and]
    exact inputs

/-- The first call passes the input script and empty main stack at
version zero. Its return word and error pointer occupy adjacent words. -/
theorem first (mapped : Mapped base part m)
    (safe : DisjointRead sp 2632 base part.size)
    (access : UserSpan p.readable sp 2632) (write : UserSpan p.writable sp 2632)
    (aligned : sp.toNat % 16 = 0) (live : Live sp (r 9) regs) (inputs : Inputs m sp r)
    (target : (base + -27984).toNat < 2 ^ 47)
    (ex : UserSpan p.executable base part.size) :
    CheckedArrives p ⟨base + 163, regs, f, m, fs⟩ (fun t =>
      EvalCall base sp fs r 324 (r 7) 2176 t ∧ Framed m t.mem sp 2568 ∧
      Stacks sp t.mem ∧ Inputs t.mem sp r) := by
  obtain ⟨valid, t, trace, args, frame, _, rest⟩ :=
    firstSaved (f := f) (fs := fs) mapped safe access write aligned live inputs target ex
  exact ⟨valid, t, trace, args, frame, rest⟩

set_option maxHeartbeats 2100000 in
-- Include the linked initialization stores, the argument push and CALL.
/-- The locking script call receives the main stack, script and full
flags. Both stack headers, witness and P2SH bit stay intact. -/
theorem secondWithHeaders {src stop cap dst last limit : Word}
    (mapped : Mapped base part m)
    (safe : DisjointRead sp 2632 base part.size)
    (access : UserSpan p.readable sp 2632) (write : UserSpan p.writable sp 2632)
    (live : Live sp (r 9) regs) (inputs : Inputs m sp r)
    (main : readLE m (sp + 1920#64) 8 = sp + 1984#64)
    (orig : Header m (sp + 1984) src stop cap) (copy : Header m (sp + 2016) dst last limit)
    (target : (base + -27984).toNat < 2 ^ 47)
    (ex : UserSpan p.executable base part.size) :
    CheckedArrives p ⟨base + 408, regs, f, m, fs⟩ (fun t =>
      EvalCall base sp fs r 523 (r 6) 2304 t ∧ Framed m t.mem sp 2568 ∧
      readLE t.mem (sp + 1952#64) 8 = readLE m (sp + 1952#64) 8 ∧
      readLE t.mem (sp + 1896#64) 4 = readLE m (sp + 1896#64) 4 ∧
      readLE t.mem (sp + 1920#64) 8 = sp + 1984#64 ∧
      Header t.mem (sp + 1984) src stop cap ∧ Header t.mem (sp + 2016) dst last limit ∧
      Inputs t.mem sp r) := by
  have initial : Framed m m sp 2568 := fun _ _ _ => rfl
  x86_block mapped
  iterate 5 saveIn mapped safe live access write
  iterate 4 storePair mapped safe live write
  saveIn mapped safe live access write
  rename_i image frame
  normalize live
  refine ⟨Spend.xSlot write (by decide), target, _, .refl, ?_, Framed.write (by decide) frame,
    ?_⟩
  · simp (config := { decide := true }) (disch := decide) only [EvalCall, put_apply,
      ↓reduceIte, DisjointRead.read_field, Scan.read_eight, live.2.2,
      inputs.2.1, inputs.2.2.1, main, true_and]
    rw [low]
    exact ⟨rfl, rfl, live.2.1, rfl, inputs.2.2.2.1, rfl, rfl⟩
  · dsimp only
    simp only [Header, BitVec.add_assoc, BitVec.reduceAdd] at orig copy
    simp (disch := decide) only [Header, BitVec.add_assoc, BitVec.reduceAdd, Inputs,
      DisjointRead.read_field, true_and]
    exact ⟨main, orig, copy, inputs⟩

/-- The locking script call receives the main stack, script and full
flags. The verifier retains the empty backup, witness and P2SH bit. -/
theorem secondSaved (mapped : Mapped base part m)
    (safe : DisjointRead sp 2632 base part.size)
    (access : UserSpan p.readable sp 2632) (write : UserSpan p.writable sp 2632)
    (live : Live sp (r 9) regs) (inputs : Inputs m sp r)
    (headers : Stacks sp m) (target : (base + -27984).toNat < 2 ^ 47)
    (ex : UserSpan p.executable base part.size) :
    CheckedArrives p ⟨base + 408, regs, f, m, fs⟩ (fun t =>
      EvalCall base sp fs r 523 (r 6) 2304 t ∧ Framed m t.mem sp 2568 ∧
      readLE t.mem (sp + 1952#64) 8 = readLE m (sp + 1952#64) 8 ∧
      readLE t.mem (sp + 1896#64) 4 = readLE m (sp + 1896#64) 4 ∧
      Stacks sp t.mem ∧ Inputs t.mem sp r) := by
  obtain ⟨main, a, b, c, d, e, g⟩ := headers
  have orig : Header m (sp + 1984) 0 0 0 := by
    rw [Header, BitVec.add_assoc, BitVec.add_assoc]
    exact ⟨a, b, c⟩
  have copy : Header m (sp + 2016) 0 0 0 := by
    rw [Header, BitVec.add_assoc, BitVec.add_assoc]
    exact ⟨d, e, g⟩
  obtain ⟨valid, t, path, call, frame, ptr, bit, saved, item, backup, args⟩ :=
    secondWithHeaders (f := f) (fs := fs) mapped safe access write live inputs main orig copy
      target ex
  rw [Header, BitVec.add_assoc, BitVec.add_assoc] at item backup
  exact ⟨valid, t, path, call, frame, ptr, bit, ⟨saved, item.1, item.2.1, item.2.2, backup⟩, args⟩

/-- The second call passes the spent output script and empty main stack
at version zero. Its return word and error pointer occupy adjacent words. -/
theorem second (mapped : Mapped base part m)
    (safe : DisjointRead sp 2632 base part.size)
    (access : UserSpan p.readable sp 2632) (write : UserSpan p.writable sp 2632)
    (live : Live sp (r 9) regs) (inputs : Inputs m sp r)
    (headers : Stacks sp m) (target : (base + -27984).toNat < 2 ^ 47)
    (ex : UserSpan p.executable base part.size) :
    CheckedArrives p ⟨base + 408, regs, f, m, fs⟩ (fun t =>
      EvalCall base sp fs r 523 (r 6) 2304 t ∧ Framed m t.mem sp 2568 ∧
      Stacks sp t.mem ∧ Inputs t.mem sp r) := by
  obtain ⟨valid, t, trace, args, frame, _, _, rest⟩ :=
    secondSaved (f := f) (fs := fs) mapped safe access write live inputs headers target ex
  exact ⟨valid, t, trace, args, frame, rest⟩

end BtcLean.Impl.ISA.X86.Verify
