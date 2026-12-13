import BtcLean.Impl.ISA.X86.GetOpBody
import BtcLean.Impl.ISA.Core.ReaderFrame

/-!
  # Core's x86-64 GetScriptOp with null data output

  Six pushes and 40 local bytes put the guard copy at RSP+24.
  The live guard is at FS+40. Neither the saved registers nor the
  original return address may overlap the output fields.

  Checked claims:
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
only the stack frame and the two output fields available for writes. -/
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

private theorem restore (t : Nat → Word) (f : Flags)
    (entry : (area r).Entry 88 base coreAMD64GetOp m p (r 6) bytes)
    (guard : (area r).Clear 88 (fs + 40) 8)
    (caller : (area r).Clear 88 (r 4) 8)
    (done : Done base (area r) fs (save (area r).sp (readLE m (fs + 40) 8) r m) p bytes
      ⟨base + 322, t, f, out, fs⟩) :
    Finishes ⟨base + 322, t, f, out, fs⟩ (Returned r fs m p bytes) := by
  let sp := (area r).sp
  have frame : Framed m (save sp (readLE m (fs + 40) 8) r m) sp 88 :=
    Framed.write (by decide) (framed sp r m)
  obtain ⟨_, held, _, keep, result⟩ := done
  have hm := (entry.layout (by decide) frame).1.mapped keep
  have same := keep.preserved (by decide : 24 ≤ 88) frame
  have top : t 4 = sp := held.1
  have canary : readLE out (sp + 24) 8 = readLE out (fs + 40) 8 := by
    rw [same _ _ guard, entry.slot (off := 24) keep (by decide) (by decide)]
    exact read_eight ..
  x86_block hm
  simp only [zeroAdd, top, canary]
  simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ite_false]
  x86_block hm
  have stack : sp + 88 = r 4 := BitVec.sub_add_cancel _ _
  rw [top]
  dsimp only [sp]
  simp only [BitVec.reduceAdd, show (40 : Word) = 40#64 by rfl]
  simp (disch := decide) only [entry.slot keep, save, pushes, List.foldl_cons, List.foldl_nil,
    store64, DisjointRead.read_field, read_eight]
  refine ⟨?_, rfl, ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl⟩, same, result⟩
  · exact (congrArg (fun a => readLE out a 8) stack).trans (same _ _ caller)
  · change sp + (88 + 8) = _
    simpa only [BitVec.add_assoc] using congrArg (· + (8 : Word)) stack

private theorem resume {pc : Word} {t : Nat → Word} {post : State → Prop} {flags : Flags}
    (valid : Mapped base coreAMD64GetOp m)
    (run : Mapped base coreAMD64GetOp m → Finishes ⟨pc, t, flags, m, fs⟩ post) :
    Finishes ⟨pc, t, flags, m, fs⟩ post := run valid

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

private theorem execute (f : Flags) (entry : (area r).Entry 88 base coreAMD64GetOp m p (r 6) bytes)
    (guard : (area r).Clear 88 (fs + 40) 8)
    (caller : (area r).Clear 88 (r 4) 8) (null : r 1 = 0) :
    Finishes ⟨base, r, f, m, fs⟩ (Returned r fs m p bytes) := by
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
  have frame : Framed m (save sp (readLE m (fs + 40) 8) r m) sp 88 :=
    Framed.write (by decide) (framed sp r m)
  obtain ⟨layout, cursor⟩ := entry.layout (by decide) frame
  have extend : ∀ t flags, Held (area r) t → t 0 = r 6 → t 1 = 0 →
      Finishes ⟨base + 46, t, flags, save sp (readLE m (fs + 40) 8) r m, fs⟩
        (Returned r fs m p bytes) := by
    intro t flags held last zero
    obtain ⟨⟨pc, regs, fl, heap, seg⟩, path, done⟩ := body (fs := fs) t flags layout held
      cursor last zero
    have pos : pc = base + 322 := done.1
    have eq : seg = fs := done.2.2.1
    subst pc seg
    obtain ⟨before, after, rest, ret⟩ := restore regs fl entry guard caller done
    exact ⟨before, after, path.trans rest, ret⟩
  exact extend _ _ ⟨rfl, rfl, rfl, null⟩ rfl null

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
