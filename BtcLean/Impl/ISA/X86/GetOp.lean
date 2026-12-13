import BtcLean.Impl.ISA.X86.GetOpBody
import BtcLean.Impl.ISA.Core.ReaderFrame

/-!
  # Core's x86-64 GetScriptOp entry and return

  Six pushes and 40 local bytes put the guard copy at RSP+24.
  The live guard is at FS+40. Neither the saved registers nor the
  original return address may overlap the output fields.

  Checked claims:
  * Entry saves the caller for either vector argument. The epilogue
    restores the caller when the saved words and guard remain available.
  * The shared epilogue checks its loads and return PC when supplied
    with a permission map.
  * The linked reader retires RET with the Lean token result and
    exact output fields on all null-data paths.
  * It pops the caller address, restores the callee-saved registers
    and preserves reads outside its frame and output fields.
-/

namespace BtcLean.Impl.ISA.X86.GetOp

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE store64 DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed read_eight)

set_option maxRecDepth 8192

/-- The writable locations come from the entry stack pointer and arguments. -/
def area (r : Nat → Word) : Area := ⟨r 4 - 88, r 7, r 2⟩

/-- The caller recovers all six saved registers and the stack after RET. -/
def Restored (r t : Nat → Word) : Prop :=
  t 4 = r 4 + 8 ∧ t 3 = r 3 ∧ t 5 = r 5 ∧ t 12 = r 12 ∧ t 13 = r 13 ∧
    t 14 = r 14 ∧ t 15 = r 15

/-- RET returns to the entry stack word with the Lean token result and
unchanged memory outside the stack frame and two output fields. -/
def Returned (r : Nat → Word) (fs : Word) (m : Memory) (p : Word)
    (bytes : List UInt8) (t : State) : Prop :=
  t.pc = readLE m (r 4) 8 ∧ t.fsBase = fs ∧ Restored r t.regs ∧ (area r).Preserved 88 m t.mem ∧
    ReadResult bytes p (readLE t.mem (r 7) 8) (readLE t.mem (r 2) 4) (t.regs 0)

private def pushes (sp : Word) (r : Nat → Word) (m : Memory) : Memory :=
  [(80#64, r 15), (72#64, r 14), (64#64, r 13), (56#64, r 12), (48#64, r 5), (40#64, r 3)].foldl
    (fun heap field => store64 heap (sp + field.1) field.2) m

private def save (sp guard : Word) (r : Nat → Word) (m : Memory) : Memory :=
  store64 (pushes sp r m) (sp + 24) guard

private theorem framed (sp : Word) (r : Nat → Word) (m : Memory) :
    Framed m (pushes sp r m) sp 88 := by
  simp only [pushes, List.foldl_cons, List.foldl_nil, store64]
  iterate 6
    apply Framed.write
    · decide
  exact fun _ _ _ => rfl

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

variable {base p fs : Word} {r : Nat → Word} {m out : Memory} {bytes : List UInt8}

private theorem resume {pc : Word} {t : Nat → Word} {post : State → Prop} {flags : Flags}
    (valid : Mapped base coreAMD64GetOp m)
    (run : Mapped base coreAMD64GetOp m → Arrives ⟨pc, t, flags, m, fs⟩ post) :
    Arrives ⟨pc, t, flags, m, fs⟩ post := run valid

private theorem pushOffset (s a b : Word) : s + a - b = s + (a - b) := by
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]

local macro "saveBlock " safe:ident : tactic =>
  `(tactic|
    (apply resume
     · apply mapped_store $safe
       · decide
       · assumption
     intro current
     x86_block current 46))

/-- The stack contents after saving the caller and the live guard. -/
def saved (fs : Word) (r : Nat → Word) (m : Memory) : Memory :=
  save (area r).sp (readLE m (fs + 40) 8) r m

/-- Saving the caller preserves all reads outside the frame. -/
theorem savedFrame (fs : Word) (r : Nat → Word) (m : Memory) :
    Framed m (saved fs r m) (area r).sp 88 :=
  Framed.write (by decide) (framed _ _ _)

/-- At the first body store all arguments and the caller saves are available. -/
def Entered (base fs : Word) (r : Nat → Word) (m : Memory) (s : State) : Prop :=
  s.pc = base + 46 ∧ s.mem = saved fs r m ∧ s.fsBase = fs ∧
    HeldAt (r 1) (area r) s.regs ∧
    s.regs 0 = r 6 ∧ s.regs 1 = r 1

/-- The relocated reader saves its caller for either output mode. -/
theorem enter (f : Flags) (entry : (area r).Entry 88 base coreAMD64GetOp m p (r 6) bytes)
    (guard : (area r).Clear 88 (fs + 40) 8) :
    Arrives ⟨base, r, f, m, fs⟩ (Entered base fs r m) := by
  have hm := entry.2.2.2.2.1
  have text := entry.2.2.2.1.1
  let sp := (area r).sp
  have stack : r 4 = sp + 88 := (BitVec.sub_add_cancel _ _).symm
  conv => lhs; arg 1; rw [← BitVec.add_zero base]
  x86_block hm
  rw [stack]
  iterate 6
    simp only [pushOffset, BitVec.reduceSub]
    saveBlock text
  have copy := framed sp r m _ _ guard.1
  simp only [pushes, List.foldl_cons, List.foldl_nil, store64] at copy
  simp only [zeroAdd, show sp + 40#64 - 40 = sp from BitVec.add_sub_cancel _ _, copy]
  saveBlock text
  exact ⟨_, .refl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

/-- The epilogue returns the result and memory from the guard check. -/
def Left (r : Nat → Word) (fs : Word) (m : Memory) (out : Memory) (result : Word)
    (s : State) : Prop :=
  s.pc = readLE m (r 4) 8 ∧ s.fsBase = fs ∧ Restored r s.regs ∧
    s.mem = out ∧ s.regs 0 = result

/-- The epilogue restores its caller without changing the result. In checked
mode every load and the final transfer use the supplied permissions. -/
theorem leaveWithAccess {mode : Option RV64.Permissions} {vec : Word} (t : Nat → Word) (f : Flags)
    (hm : Mapped base coreAMD64GetOp out)
    (held : HeldAt vec (area r) t)
    (guard : readLE out (fs + 40) 8 = readLE m (fs + 40) 8)
    (caller : readLE out (r 4) 8 = readLE m (r 4) 8)
    (slots : ∀ {off : Word}, 24 ≤ off.toNat → off.toNat + 8 ≤ 88 →
      readLE out ((area r).sp + off) 8 = readLE (saved fs r m) ((area r).sp + off) 8)
    (ex : Need mode (fun p => UserSpan p.executable base coreAMD64GetOp.size))
    (guardRead : Need mode (fun p => UserSpan p.readable (fs + 40) 8))
    (frameRead : Need mode (fun p => UserSpan p.readable (area r).sp 96))
    (target : Need mode (fun _ => (readLE m (r 4) 8).toNat < 2 ^ 47)) :
    RunToRet mode ⟨base + 322, t, f, out, fs⟩ (Left r fs m out (t 0)) := by
  let sp := (area r).sp
  have top : t 4 = sp := held.1
  have canary : readLE out (sp + 24) 8 = readLE out (fs + 40) 8 := by
    rw [guard, slots (off := 24) (by decide) (by decide), saved]
    exact read_eight ..
  have slot (off : Word) (hi : off.toNat + 8 ≤ 96) :
      Need mode (fun p => UserSpan p.readable (sp + off) 8) := by
    intro perm h
    have s := (frameRead perm h).field off.toNat 8 hi
    simpa using s
  x86_block hm
  simp only [zeroAdd, top, canary]
  refine ⟨slot _ (by decide), guardRead, ?_⟩
  simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ite_false]
  x86_block hm
  have stack : sp + 88 = r 4 := BitVec.sub_add_cancel _ _
  rw [top]
  dsimp only [sp]
  simp only [BitVec.reduceAdd, show (40 : Word) = 40#64 by rfl]
  iterate 7 refine ⟨slot _ (by decide), ?_⟩
  simp (disch := decide) only [slots, saved, save, pushes, List.foldl_cons, List.foldl_nil,
    store64, DisjointRead.read_field, read_eight]
  have ret := (congrArg (fun a => readLE out a 8) stack).trans caller
  refine ⟨?_, ret, rfl, ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  · rw [← ret] at target
    exact target
  · change sp + (88 + 8) = _
    simpa only [BitVec.add_assoc] using congrArg (· + (8 : Word)) stack

/-- Starting with the saved words intact, the live guard and the original
return address, the reader retires its return without changing the result
or memory. -/
theorem leave {vec : Word} (t : Nat → Word) (f : Flags)
    (hm : Mapped base coreAMD64GetOp out)
    (held : HeldAt vec (area r) t)
    (guard : readLE out (fs + 40) 8 = readLE m (fs + 40) 8)
    (caller : readLE out (r 4) 8 = readLE m (r 4) 8)
    (slots : ∀ {off : Word}, 24 ≤ off.toNat → off.toNat + 8 ≤ 88 →
      readLE out ((area r).sp + off) 8 = readLE (saved fs r m) ((area r).sp + off) 8) :
    Finishes ⟨base + 322, t, f, out, fs⟩ (Left r fs m out (t 0)) :=
  leaveWithAccess (mode := none) t f hm held guard caller slots
    (by simp [Need]) (by simp [Need]) (by simp [Need]) (by simp [Need])

private theorem execute (f : Flags) (entry : (area r).Entry 88 base coreAMD64GetOp m p (r 6) bytes)
    (guard : (area r).Clear 88 (fs + 40) 8)
    (caller : (area r).Clear 88 (r 4) 8) (null : r 1 = 0) :
    Finishes ⟨base, r, f, m, fs⟩ (Returned r fs m p bytes) := by
  obtain ⟨⟨pc, t, flags, mem, seg⟩, entrySteps, atBody, memory, segment, held, last, arg⟩ :=
    enter f entry guard
  dsimp only at atBody memory segment held last arg
  subst pc mem seg
  rw [null] at held arg
  have frame := savedFrame fs r m
  obtain ⟨layout, cursor⟩ := entry.layout (by decide) frame
  obtain ⟨⟨pc, regs, fl, heap, segment⟩, path, pos, kept, segEq, keep, result⟩ :=
    body (fs := fs) t flags layout held cursor last arg
  dsimp only at pos kept segEq keep result
  subst pc segment
  have same := keep.preserved (by decide : 24 ≤ 88) frame
  obtain ⟨before, after, rest, ret, stepOk, dest, fsOk, regsOk, memOk, valOk⟩ :=
    leave regs fl (layout.mapped keep) kept (same _ _ guard) (same _ _ caller)
      (fun h fit => entry.slot keep h fit)
  refine ⟨before, after, entrySteps.trans (path.trans rest), ret, stepOk, dest,
    fsOk, regsOk, memOk.symm ▸ same, ?_⟩
  rw [memOk, valOk]
  exact result

/-- At any loader bias, the pinned reader with null data output returns
the Lean result, including exhaustion and either form of truncation. -/
theorem returns_getScriptOp (bias : Word) (r : Nat → Word) (fs : Word) (f : Flags)
    (m : Memory) (p : Word) (bytes : List UInt8)
    (entry : (area r).Entry 88 (bias + coreAMD64GetOpBase) coreAMD64GetOp m p (r 6) bytes)
    (guard : (area r).Clear 88 (fs + 40) 8)
    (caller : (area r).Clear 88 (r 4) 8) (null : r 1 = 0) :
    Finishes ⟨bias + coreAMD64GetOpBase, r, f, m, fs⟩ (Returned r fs m p bytes) :=
  execute f entry guard caller null

end BtcLean.Impl.ISA.X86.GetOp
