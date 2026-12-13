import BtcLean.Impl.ISA.RV64.GetOpBody
import BtcLean.Impl.ISA.Core.ReaderFrame

/-!
  # Core's RV64 GetScriptOp with null data output

  The prologue saves nine registers and the guard in a 112-byte frame.
  The body may overwrite its low 24 bytes. The guard is loaded through
  a PC-relative pointer after the first store.

  Checked claims:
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
only its stack frame and two output fields available for writes. -/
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

private theorem restore (t : Nat → Word)
    (entry : (area r).Entry 112 base coreRV64GetOp m p (r 11) bytes)
    (guard : (area r).Clear 112 (guardAddress base m) 8)
    (aligned : r 1 &&& ~~~1 = r 1)
    (done : Done base (area r) (put r 18 (guardAddress base m))
      (save (area r).sp (readLE m (guardAddress base m) 8) r m) p bytes
      ⟨base + 222, t, out⟩) :
    FinishesC ⟨base + 222, t, out⟩ (Returned r m p bytes) := by
  let sp := (area r).sp
  have frame := framed sp (readLE m (guardAddress base m) 8) r m
  obtain ⟨_, held, keep, result⟩ := done
  have hm := (entry.layout (by decide) frame).1.mapped keep
  have same := keep.preserved (by decide : 24 ≤ 112) frame
  have top : t 2 = sp := held.1
  have addr : t 18 = guardAddress base m := held.2.2.2.2.1
  have canary : readLE out (sp + 24) 8 = readLE out (guardAddress base m) 8 := by
    rw [same _ _ guard, entry.slot (off := 24) keep (by decide) (by decide)]
    simp (disch := decide) only [save, List.foldl_cons, List.foldl_nil, store64,
      DisjointRead.read_field, read_eight]
  rv_block hm
  rw [top, addr, canary, BitVec.xor_self]
  erw [ite_eq_right (by decide : ((0 : Word) != 0) ≠ true)]
  rv_block hm
  rw [top]
  dsimp only [sp]
  simp (disch := decide) only [entry.slot keep, save, List.foldl_cons, List.foldl_nil, store64,
    DisjointRead.read_field, read_eight]
  have stack : sp + 112 = r 2 := by
    change r 2 + (-112) + 112 = _
    rw [BitVec.add_neg_eq_sub, BitVec.sub_add_cancel]
  obtain ⟨_, _, _, _, _, gp, tp, s8, s9, s10, s11⟩ := held
  exact ⟨aligned, ⟨rfl, stack, gp, tp, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    s8, s9, s10, s11⟩, same, result⟩

private theorem resume {pc : Word} {t : Nat → Word} {post : State → Prop}
    (valid : Text.Mapped base coreRV64GetOp m)
    (run : Text.Mapped base coreRV64GetOp m → FinishesC ⟨pc, t, m⟩ post) :
    FinishesC ⟨pc, t, m⟩ post := run valid

local macro "saveBlock " safe:ident : tactic =>
  `(tactic|
    (apply resume
     · apply mapped_store $safe
       · decide
       · assumption
     intro current
     rv_block current 40))

private theorem execute (entry : (area r).Entry 112 base coreRV64GetOp m p (r 11) bytes)
    (got : DisjointRead (area r).sp 112 (base + 0x6b153e) 8)
    (guard : (area r).Clear 112 (guardAddress base m) 8)
    (aligned : r 1 &&& ~~~1 = r 1) (null : r 13 = 0) :
    FinishesC ⟨base, r, m⟩ (Returned r m p bytes) := by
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
  have frame := framed sp (readLE m (guardAddress base m) 8) r m
  obtain ⟨layout, cursor⟩ := entry.layout (by decide) frame
  have extend : ∀ t, Held (area r) (put r 18 (guardAddress base m)) (put t 8 (t 10)) →
      t 11 = r 11 → t 15 = 0xff →
      FinishesC ⟨base + 40, t, save sp (readLE m (guardAddress base m) 8) r m⟩
        (Returned r m p bytes) := by
    intro t held last marker
    obtain ⟨⟨pc, regs, heap⟩, path, done⟩ := body t layout held cursor last marker
    have pos : pc = base + 222 := done.1
    subst pc
    obtain ⟨before, after, rest, ret⟩ := restore regs entry guard aligned done
    exact ⟨before, after, path.trans rest, ret⟩
  exact extend _ ⟨rfl, rfl, rfl, null, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl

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
