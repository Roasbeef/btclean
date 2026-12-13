import BtcLean.Impl.ISA.RV64.EvalGuards

/-!
  # Empty script cursors in the RV64 interpreter

  Core's prevector can hold an empty script in either storage mode.
  In external storage the raw size still includes the 29-byte bias.

  Checked claims:
  * Both representations produce equal start and end pointers.
  * Empty work vectors are installed within the permitted stack frame.
-/

namespace BtcLean.Impl.ISA.RV64.Eval

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {m : Memory} {base sp canary : Word}

/-- The byte range covering the empty base-version paths. -/
def body := region coreRV64EvalScript 0 1408

/-- An empty script stored inline or in an external allocation. -/
def Empty (p : Permissions) (m : Memory) (sp a : Word) : Prop :=
  DataAccess p.readable (a + 28) 4 ∧ DisjointRead sp 1744 (a + 28) 4 ∧
  ((readLE m (a + 28) 4 = 0) ∨
   (readLE m (a + 28) 4 = 29 ∧ DataAccess p.readable a 8 ∧ DisjointRead sp 1744 a 8))

/-- Core reconstructs the same one-past-end pointer in both storage modes. -/
theorem cursors (mapped : Text.Mapped base body m)
    (safe : DisjointRead sp 1744 base body.size)
    (access : Span p.readable sp 1744) (write : Span p.writable sp 1744)
    (aligned : sp.toNat % 8 = 0) (live : Live r sp regs)
    (version : (r 14).truncate 32 = 0) (saved : Saved m sp canary r)
    (empty : Empty p m sp (r 11)) (ex : TextAccess p base body.size) :
    CheckedArrives p ⟨base + 236, regs, m⟩ (fun t =>
      t.pc = base + 284 ∧ Live r sp t.regs ∧ t.regs 22 = 0 ∧
      (t.regs 15 = 0 ∨ t.regs 15 = 29) ∧
      t.mem = storeLE 8 m (sp + 48) (t.regs 27)) := by
  obtain ⟨stack, gp, tp, vec, script, err⟩ := live
  obtain ⟨size, _, repr⟩ := empty
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, ver, _⟩ := saved
  have slot := safe.storeField 48 8 (by decide)
  rv_block mapped
  rw [stack]
  refine ⟨Spend.rvSlot access aligned (by decide) (by decide) (by decide), ?_⟩
  have v : (readLE m (sp + 188) 4).truncate 32 = 0 := ver.trans version
  rw [v, ite_eq_left (by decide)]
  rv_block mapped
  rw [script]
  refine ⟨size, ?_⟩
  rcases repr with inline | ⟨ext, ptr, _⟩
  · rw [inline, ite_eq_left (by decide)]
    rv_block mapped
    rw [stack]
    refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
    have now := mapped.afterStore 8 (regs 18) slot
    rv_block now
    refine ⟨_, .refl, rfl, ⟨stack, gp, tp, vec, script, err⟩, rfl, .inl rfl, ?_⟩
    simp (config := { decide := true }) only [put_apply, ↓reduceIte]
    exact congrArg (storeLE 8 m (sp + 48)) (BitVec.add_zero _).symm
  · rw [ext, ite_eq_right (by decide)]
    rv_block mapped
    rw [stack, script]
    refine ⟨ptr, Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
    have now := mapped.afterStore 8 (readLE m (r 11) 8) slot
    rv_block now 284
    refine ⟨_, .refl, rfl, ⟨stack, gp, tp, vec, script, err⟩, rfl, .inr rfl, ?_⟩
    simp (config := { decide := true }) only [put_apply, ↓reduceIte]
    exact congrArg (storeLE 8 m (sp + 48)) (BitVec.add_zero _).symm

private theorem resume {addr : Word} {heap : Memory} {post : State → Prop}
    (mapped : Text.Mapped base body m) (safe : DisjointRead sp 1744 base body.size)
    (frame : Framed m heap sp 1624)
    (run : Text.Mapped base body heap →
      Framed m heap sp 1624 → CheckedArrives p ⟨addr, regs, heap⟩ post) :
    CheckedArrives p ⟨addr, regs, heap⟩ post :=
  run (frame.mapped (by simpa using safe.storeField 0 1624 (by decide)) mapped) frame

local macro "spill " image:ident safe:ident stack:ident write:ident aligned:ident : tactic =>
  `(tactic|
    (simp (config := { failIfUnchanged := false }) only
       [$stack:term, store64, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
     refine ⟨Spend.rvSlot $write $aligned (by decide) (by decide) (by decide), ?_⟩
     apply resume $image $safe
     · apply Framed.write
       · decide
       · assumption
     intro current kept
     rv_block current 302))

/-- The work vectors are empty and the saved cursor is already at the end. -/
def Ready (r : Nat → Word) (sp last : Word) (heap : Memory) : Prop :=
  readLE heap (sp + 48) 8 = last ∧ readLE heap (sp + 56) 8 = r 12 ∧
  readLE heap (sp + 80) 8 = r 15 ∧ readLE heap (sp + 312) 8 = 0 ∧
  readLE heap (sp + 336) 8 = 0 ∧ readLE heap (sp + 344) 8 = 0

/-- A checked prefix composes with the next interpreter segment. -/
theorem afterTrace {s t : State} {post : State → Prop}
    (path : CheckedTrace p s t) (next : CheckedArrives p t post) : CheckedArrives p s post := by
  obtain ⟨out, trace, result⟩ := next
  exact ⟨out, path.trans trace, result⟩

set_option maxHeartbeats 1400000 in
-- Check seven consecutive stores and simplify their combined memory effect.
/-- Both empty storage modes reach the error pointer test with empty
vectors and equal cursors. All writes lie below the saved canary. -/
theorem setup (mapped : Text.Mapped base body m)
    (safe : DisjointRead sp 1744 base body.size)
    (access : Span p.readable sp 1744) (write : Span p.writable sp 1744)
    (aligned : sp.toNat % 8 = 0) (live : Live r sp regs)
    (version : (r 14).truncate 32 = 0) (saved : Saved m sp canary r)
    (empty : Empty p m sp (r 11)) (ex : TextAccess p base body.size) :
    CheckedArrives p ⟨base + 236, regs, m⟩ (fun t =>
      t.pc = base + 302 ∧ Live r sp t.regs ∧ t.regs 22 = 0 ∧ t.regs 14 = 1 ∧
      (t.regs 15 = 0 ∨ t.regs 15 = 29) ∧ Framed m t.mem sp 1624 ∧
      Ready r sp (t.regs 27) t.mem) := by
  obtain ⟨⟨pc, rs, mem⟩, path, dest, kept, ver, len, put⟩ :=
    cursors mapped safe access write aligned live version saved empty ex
  dsimp only at dest kept ver len put
  subst pc mem
  apply afterTrace path
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, data, flags, _⟩ := saved
  have stack := kept.1
  have initial : Framed m m sp 1624 := fun _ _ _ => rfl
  apply resume mapped safe
  · exact Framed.write (by decide) initial
  intro first frame
  rv_block first
  rw [stack]
  refine ⟨Spend.rvSlot access aligned (by decide) (by decide) (by decide), ?_⟩
  rw [Scan.read_eight]
  iterate 7 spill mapped safe stack write aligned
  rename_i last done
  refine ⟨_, .refl, rfl, ?_, ?_, rfl, ?_, done, ?_⟩
  · simpa (config := { decide := true }) only [Live, put_apply, ↓reduceIte] using kept
  · exact ver
  · exact len
  · dsimp only
    simp (config := { decide := true }) (disch := decide) only [Ready,
      DisjointRead.read_field, Scan.read_eight, put_apply, ↓reduceIte, true_and]
    exact ⟨flags, data, trivial⟩

end BtcLean.Impl.ISA.RV64.Eval
