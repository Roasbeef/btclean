import BtcLean.Impl.ISA.RV64.GetOpBody
import BtcLean.Impl.ISA.Core.ReaderFrame
import BtcLean.Impl.ISA.Spend.Entry

/-!
  # Core's RV64 GetScriptOp entry and return

  The prologue saves nine registers and the guard in a 112-byte frame.
  The body may overwrite its low 24 bytes. The guard is loaded through
  a PC-relative pointer after the first store.

  Checked claims:
  * Entry saves the caller for either vector argument. The epilogue
    restores the caller when the saved words and guard remain available.
  * With a permission map the epilogue checks the guard load and all reloads.
  * The linked reader retires C.JR x1 with the Lean token result and
    exact output fields on all null-data paths.
  * It restores the link, stack pointer and callee-saved registers and
    leaves reads outside its frame and both output fields unchanged.
-/

namespace BtcLean.Impl.ISA.RV64.GetOp

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed read_eight)

set_option maxRecDepth 8192

/-- The reader loads the guard pointer relative to the relocated AUIPC. -/
def guardAddress (base : Word) (m : Memory) : Word :=
  readLE m (base + 0x6b153e) 8

/-- The writable locations come from the entry stack pointer and arguments. -/
def area (r : Nat → Word) : Area := ⟨r 2 + (-112), r 10, r 12⟩

/-- The caller sees the original link, stack, platform and saved registers. -/
def Restored (r t : Nat → Word) : Prop :=
  t 1 = r 1 ∧ t 2 = r 2 ∧ t 3 = r 3 ∧ t 4 = r 4 ∧ t 8 = r 8 ∧ t 9 = r 9 ∧
  t 18 = r 18 ∧ t 19 = r 19 ∧ t 20 = r 20 ∧ t 21 = r 21 ∧ t 22 = r 22 ∧ t 23 = r 23 ∧
  t 24 = r 24 ∧ t 25 = r 25 ∧ t 26 = r 26 ∧ t 27 = r 27

/-- The reader returns the token result at the original caller with
unchanged memory outside its stack frame and two output fields. -/
def Returned (r : Nat → Word) (m : Memory) (p : Word) (bytes : List UInt8) (t : State) : Prop :=
  t.pc = r 1 ∧ Restored r t.regs ∧ (area r).Preserved 112 m t.mem ∧
    ReadResult bytes p (readLE t.mem (r 10) 8) (readLE t.mem (r 12) 4) (t.regs 10)

private def save (sp guard : Word) (r : Nat → Word) (m : Memory) : Memory :=
  [(80, r 18), (24, guard), (96, r 8), (104, r 1), (88, r 9), (72, r 19),
    (64, r 20), (56, r 21), (48, r 22), (40, r 23)].foldl
    (fun heap field => store64 heap (sp + field.1) field.2) m

private theorem framed (sp guard : Word) (r : Nat → Word) (m : Memory) :
    Framed m (save sp guard r m) sp 112 := by
  simp only [save, List.foldl_cons, List.foldl_nil, store64]
  iterate 10
    apply Framed.write
    · decide
  exact fun _ _ _ => rfl

variable {base p : Word} {r : Nat → Word} {m out : Memory} {bytes : List UInt8}

private theorem resume {pc : Word} {t : Nat → Word} {post : State → Prop}
    (valid : Text.Mapped base coreRV64GetOp m)
    (run : Text.Mapped base coreRV64GetOp m → Arrives ⟨pc, t, m⟩ post) :
    Arrives ⟨pc, t, m⟩ post := run valid

local macro "saveBlock " safe:ident : tactic =>
  `(tactic|
    (apply resume
     · apply mapped_store $safe
       · decide
       · assumption
     intro current
     rv_block current 40))

/-- The stack contents after saving the caller and the live guard. -/
def saved (base : Word) (r : Nat → Word) (m : Memory) : Memory :=
  save (area r).sp (readLE m (guardAddress base m) 8) r m

/-- Saving the caller preserves all reads outside the frame. -/
theorem savedFrame (base : Word) (r : Nat → Word) (m : Memory) :
    Framed m (saved base r m) (area r).sp 112 :=
  framed _ _ _ _

/-- At the first body store all arguments and the caller saves are available. -/
def Entered (base : Word) (r : Nat → Word) (m : Memory) (s : State) : Prop :=
  s.pc = base + 40 ∧ s.mem = saved base r m ∧
    HeldAt (r 13) (area r) (put r 18 (guardAddress base m)) (put s.regs 8 (s.regs 10)) ∧
    s.regs 11 = r 11 ∧ s.regs 15 = 0xff

/-- The relocated reader saves its caller for either output mode. -/
theorem enter (entry : (area r).Entry 112 base coreRV64GetOp m p (r 11) bytes)
    (got : DisjointRead (area r).sp 112 (base + 0x6b153e) 8)
    (guard : (area r).Clear 112 (guardAddress base m) 8) :
    Arrives ⟨base, r, m⟩ (Entered base r m) := by
  have hm := entry.2.2.2.2.1
  have text := entry.2.2.2.1.1
  let sp := (area r).sp
  let first := store64 m (sp + 80) (r 18)
  have pointer : readLE first (base + 0x6b153e#64) 8 = guardAddress base m :=
    (got.storeField 80 8 (by decide)).read_store m _
  have copy : readLE first (guardAddress base m) 8 = readLE m (guardAddress base m) 8 :=
    (guard.1.storeField 80 8 (by decide)).read_store m _
  have stack : r 2 + (-112) = sp := rfl
  conv => lhs; arg 1; rw [← BitVec.add_zero base]
  rv_block hm
  rw [← BitVec.add_assoc (r 2), stack]
  saveBlock text
  dsimp only [first] at pointer copy
  simp only [BitVec.reduceAdd, pointer, copy]
  iterate 9 saveBlock text
  exact ⟨_, .refl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

/-- The epilogue returns the result and memory from the guard check. -/
def Left (r : Nat → Word) (out : Memory) (result : Word)
    (s : State) : Prop :=
  s.pc = r 1 ∧ Restored r s.regs ∧
    s.mem = out ∧ s.regs 10 = result

/-- Starting with the saved words intact, the live guard and the original
return address, the reader retires its return without changing the result
or memory. A supplied permission map checks every reload. -/
theorem leaveWithAccess {mode : Option Permissions} {vec : Word} (t : Nat → Word)
    (hm : Text.Mapped base coreRV64GetOp out)
    (held : HeldAt vec (area r) (put r 18 (guardAddress base m)) t)
    (guard : readLE out (guardAddress base m) 8 = readLE m (guardAddress base m) 8)
    (aligned : r 1 &&& ~~~1 = r 1)
    (slots : ∀ {off : Word}, 24 ≤ off.toNat → off.toNat + 8 ≤ 112 →
      readLE out ((area r).sp + off) 8 = readLE (saved base r m) ((area r).sp + off) 8)
    (ex : Need mode (fun p => TextAccess p base coreRV64GetOp.size))
    (guardRead : Need mode (fun p => DataAccess p.readable (guardAddress base m) 8))
    (frameRead : Need mode (fun p => Span p.readable (area r).sp 112 ∧
      (area r).sp.toNat % 8 = 0)) :
    RunToRetC mode ⟨base + 222, t, out⟩ (Left r out (t 10)) := by
  let sp := (area r).sp
  have top : t 2 = sp := held.1
  have addr : t 18 = guardAddress base m := held.2.2.2.2.1
  have canary : readLE out (sp + 24) 8 = readLE out (guardAddress base m) 8 := by
    rw [guard, slots (off := 24) (by decide) (by decide), saved]
    simp (disch := decide) only [save, List.foldl_cons, List.foldl_nil, store64,
      DisjointRead.read_field, read_eight]
  have slot (off : Word) (hi : off.toNat + 8 ≤ 112) (align : off.toNat % 8 = 0) :
      Need mode (fun p => DataAccess p.readable (sp + off) 8) := by
    intro perm h
    obtain ⟨read, al⟩ := frameRead perm h
    exact Spend.rvSlot read al hi (by decide) align
  rv_block hm
  rw [top, addr]
  refine ⟨slot _ (by decide) (by decide), guardRead, ?_⟩
  rw [canary, BitVec.xor_self]
  erw [ite_eq_right (by decide : ((0 : Word) != 0) ≠ true)]
  rv_block hm
  rw [top]
  iterate 9 refine ⟨slot _ (by decide) (by decide), ?_⟩
  dsimp only [sp]
  simp (disch := decide) only [slots, saved, save, List.foldl_cons, List.foldl_nil, store64,
    DisjointRead.read_field, read_eight]
  have stack : sp + 112 = r 2 := by
    change r 2 + (-112) + 112 = _
    rw [BitVec.add_neg_eq_sub, BitVec.sub_add_cancel]
  obtain ⟨_, _, _, _, _, gp, tp, s8, s9, s10, s11⟩ := held
  exact ⟨aligned, ⟨rfl, stack, gp, tp, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    s8, s9, s10, s11⟩, rfl, rfl⟩

/-- Starting with the saved words intact, the live guard and the original
return address, the reader retires its return without changing the result
or memory. -/
theorem leave {vec : Word} (t : Nat → Word)
    (hm : Text.Mapped base coreRV64GetOp out)
    (held : HeldAt vec (area r) (put r 18 (guardAddress base m)) t)
    (guard : readLE out (guardAddress base m) 8 = readLE m (guardAddress base m) 8)
    (aligned : r 1 &&& ~~~1 = r 1)
    (slots : ∀ {off : Word}, 24 ≤ off.toNat → off.toNat + 8 ≤ 112 →
      readLE out ((area r).sp + off) 8 = readLE (saved base r m) ((area r).sp + off) 8) :
    FinishesC ⟨base + 222, t, out⟩ (Left r out (t 10)) :=
  leaveWithAccess (mode := none) t hm held guard aligned slots
    (by simp [Need]) (by simp [Need]) (by simp [Need])

private theorem execute (entry : (area r).Entry 112 base coreRV64GetOp m p (r 11) bytes)
    (got : DisjointRead (area r).sp 112 (base + 0x6b153e) 8)
    (guard : (area r).Clear 112 (guardAddress base m) 8)
    (aligned : r 1 &&& ~~~1 = r 1) (null : r 13 = 0) :
    FinishesC ⟨base, r, m⟩ (Returned r m p bytes) := by
  obtain ⟨⟨pc, t, mem⟩, entrySteps, atBody, memory, held, last, arg⟩ :=
    enter entry got guard
  dsimp only at atBody memory held last arg
  subst pc mem
  rw [null] at held
  have frame := savedFrame base r m
  obtain ⟨layout, cursor⟩ := entry.layout (by decide) frame
  obtain ⟨⟨pc, regs, heap⟩, path, pos, kept, keep, result⟩ :=
    body t layout held cursor last arg
  dsimp only at pos kept keep result
  subst pc
  have same := keep.preserved (by decide : 24 ≤ 112) frame
  obtain ⟨before, after, rest, ret, stepOk, dest, regsOk, memOk, valOk⟩ :=
    leave regs (layout.mapped keep) kept (same _ _ guard) aligned
      (fun h fit => entry.slot keep h fit)
  refine ⟨before, after, entrySteps.trans (path.trans rest), ret, stepOk, dest,
    regsOk, memOk.symm ▸ same, ?_⟩
  rw [memOk, valOk]
  exact result

/-- At any loader bias, the pinned reader with null data output returns
the Lean result, including exhaustion and either form of truncation. -/
theorem returns_getScriptOp (bias : Word) (r : Nat → Word) (m : Memory)
    (p : Word) (bytes : List UInt8)
    (entry : (area r).Entry 112 (bias + coreRV64GetOpBase) coreRV64GetOp m p (r 11) bytes)
    (got : DisjointRead (area r).sp 112 (bias + coreRV64GetOpBase + 0x6b153e) 8)
    (guard : (area r).Clear 112 (guardAddress (bias + coreRV64GetOpBase) m) 8)
    (aligned : r 1 &&& ~~~1 = r 1) (null : r 13 = 0) :
    FinishesC ⟨bias + coreRV64GetOpBase, r, m⟩ (Returned r m p bytes) :=
  execute entry got guard aligned null

end BtcLean.Impl.ISA.RV64.GetOp
