import BtcLean.Impl.ISA.Core.Storage
import BtcLean.Impl.ISA.RV64.EvalGuards
import BtcLean.Impl.ISA.RV64.EvalSignatureSlots
import BtcLean.Impl.ISA.WithInputs

/-!
  # Base-version script cursors in the RV64 interpreter

  Core's prevector can hold short scripts in either storage mode.
  The size check uses the raw size including the external 29-byte bias.

  Checked claims:
  * Up to 10,000 bytes, both representations recover the first byte and
    the one-past-end address. These coincide for empty programs.
  * The base version reaches s5 and the checker slot survives initialization.
  * Empty work vectors are installed within the permitted stack frame.
-/

namespace BtcLean.Impl.ISA.RV64.Eval

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word extend_small)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {m : Memory} {base sp canary : Word}

/-- The initial byte range covering the base-version loop entry. -/
def body := region coreRV64EvalScript 0 1408

/-- An empty script stored inline or in an external allocation. -/
def Empty (p : Permissions) (m : Memory) (sp a : Word) : Prop :=
  DataAccess p.readable (a + 28) 4 ∧ DisjointRead sp 1744 (a + 28) 4 ∧
  ((readLE m (a + 28) 4 = 0) ∨
   (readLE m (a + 28) 4 = 29 ∧ DataAccess p.readable a 8 ∧ DisjointRead sp 1744 a 8))

/-- Inline lengths survive the pair of word shifts and pass the size test. -/
theorem inlineLength {n : Nat} (small : n ≤ 28) :
    (word n).toNat ≤ (28 : Word).toNat ∧ word n <<< 32 >>> 32 = word n := by
  interval_cases n <;> decide

/-- Core recovers the first byte pointer and one-past-end pointer
for either storage mode and can expose the base version in s5. -/
theorem bounds {data : Word} {n : Nat} (mapped : Text.Mapped base body m)
    (safe : DisjointRead sp 1744 base body.size)
    (access : Span p.readable sp 1744) (write : Span p.writable sp 1744)
    (aligned : sp.toNat % 8 = 0) (live : Live r sp regs)
    (version : (r 14).truncate 32 = 0) (saved : Saved m sp canary r)
    (size : DataAccess p.readable (r 11 + 28) 4) (bound : n ≤ 10000)
    (repr : (readLE m (r 11 + 28) 4 = word n ∧ n ≤ 28 ∧ r 11 = data) ∨
      (readLE m (r 11 + 28) 4 = word (n + 29) ∧ readLE m (r 11) 8 = data ∧
        DataAccess p.readable (r 11) 8)) (ex : TextAccess p base body.size)
    (carry : Bool := false) :
    CheckedArrives p ⟨base + 236, regs, m⟩ (fun t =>
      WithInputs carry (t.pc = base + 284) (t.regs 21 = 0) ∧ Live r sp t.regs ∧ t.regs 22 = 0 ∧
      (t.regs 15 = word n ∨ t.regs 15 = word (n + 29)) ∧ t.regs 27 = data + word n ∧
      t.mem = storeLE 8 m (sp + 48) data) := by
  obtain ⟨stack, gp, tp, vec, script, err⟩ := live
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, ver, _⟩ := saved
  have fit : n < 2 ^ 31 := by omega
  have slot := safe.storeField 48 8 (by decide)
  rv_block mapped
  rw [stack]
  refine ⟨Spend.rvSlot access aligned (by decide) (by decide) (by decide), ?_⟩
  have v : (readLE m (sp + 188) 4).truncate 32 = 0 := ver.trans version
  rw [v, ite_eq_left (by decide)]
  rv_block mapped
  rw [script]
  refine ⟨size, ?_⟩
  rcases repr with ⟨inline, small, eq⟩ | ⟨ext, start, ptr⟩
  · obtain ⟨le, shift⟩ := inlineLength small
    rw [inline, extend_small fit, ite_eq_left (by simpa using le)]
    rv_block mapped
    rw [stack]
    refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
    have now := mapped.afterStore 8 (regs 18) slot
    rv_block now
    refine ⟨_, .refl, WithInputs.intro rfl rfl, ⟨stack, gp, tp, vec, script, err⟩, rfl,
      .inl rfl, ?_, ?_⟩
    all_goals
      simp (config := { decide := true }) only [put_apply, ↓reduceIte, shift, script, eq]
    rfl
  · obtain ⟨large, recover⟩ := Core.Count.externalS fit
    unfold Core.Count.sx at large recover
    rw [ext, ite_eq_right (by simpa using large)]
    rv_block mapped
    rw [stack, script]
    refine ⟨ptr, Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
    have now := mapped.afterStore 8 (readLE m (r 11) 8) slot
    rv_block now 284
    refine ⟨_, .refl, WithInputs.intro rfl rfl, ⟨stack, gp, tp, vec, script, err⟩, rfl,
      .inr (extend_small (by omega)), ?_, ?_⟩
    all_goals
      simp (config := { decide := true }) only [put_apply, ↓reduceIte, start, recover]
    rfl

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
  obtain ⟨accessSize, _, h⟩ := empty
  have repr : ∃ data, (readLE m (r 11 + 28) 4 = word 0 ∧ 0 ≤ 28 ∧ r 11 = data) ∨
      (readLE m (r 11 + 28) 4 = word (0 + 29) ∧ readLE m (r 11) 8 = data ∧
        DataAccess p.readable (r 11) 8) := by
    rcases h with zero | ⟨ext, ptr, _⟩
    · exact ⟨_, .inl ⟨zero, by decide, rfl⟩⟩
    · exact ⟨_, .inr ⟨ext, rfl, ptr⟩⟩
  obtain ⟨data, layout⟩ := repr
  obtain ⟨t, path, pc, kept, ver, len, last, mem⟩ :=
    bounds mapped safe access write aligned live version saved accessSize (by decide) layout ex
  refine ⟨t, path, pc, kept, ver, len, ?_⟩
  rw [mem, last, show word 0 = 0#64 by rfl, BitVec.add_zero]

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

/-- The work vectors are empty and the initial cursor is saved. -/
def Ready (r : Nat → Word) (sp start : Word) (heap : Memory) : Prop :=
  readLE heap (sp + 48) 8 = start ∧ readLE heap (sp + 56) 8 = r 12 ∧
  readLE heap (sp + 80) 8 = r 15 ∧ readLE heap (sp + 312) 8 = 0 ∧
  readLE heap (sp + 336) 8 = 0 ∧ readLE heap (sp + 344) 8 = 0

/-- A checked prefix composes with the next interpreter segment. -/
theorem afterTrace {s t : State} {post : State → Prop}
    (path : CheckedTrace p s t) (next : CheckedArrives p t post) : CheckedArrives p s post := by
  obtain ⟨out, trace, result⟩ := next
  exact ⟨out, path.trans trace, result⟩

/-- The cursor and the two remaining data vector fields are initialized. -/
def DataSlots (sp data : Word) (heap : Memory) : Prop :=
  readLE heap (sp + 208) 8 = data ∧ readLE heap (sp + 320) 8 = 0 ∧
  readLE heap (sp + 328) 8 = 0

set_option maxHeartbeats 1400000 in
-- Check seven consecutive stores and simplify their combined memory effect.
/-- The work vector headers and cursor are initialized for both storage modes.
The checker and s5 survive the writes to the low part of the frame. -/
theorem vectors {data : Word} (mapped : Text.Mapped base body m)
    (safe : DisjointRead sp 1744 base body.size)
    (access : Span p.readable sp 1744) (write : Span p.writable sp 1744)
    (aligned : sp.toNat % 8 = 0) (kept : Live r sp regs)
    (saved : Saved m sp canary r) (ex : TextAccess p base body.size) (carry : Bool := false) :
    CheckedArrives p ⟨base + 284, regs, storeLE 8 m (sp + 48) data⟩ (fun t =>
      WithInputs carry (t.pc = base + 302)
        (t.regs 21 = regs 21 ∧ readLE t.mem (sp + 88) 8 = r 13) ∧
      Live r sp t.regs ∧ t.regs 22 = regs 22 ∧ t.regs 14 = 1 ∧
      t.regs 15 = regs 15 ∧ t.regs 27 = regs 27 ∧ Framed m t.mem sp 1624 ∧
      Ready r sp data t.mem ∧ DataSlots sp data t.mem) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, execData, flags, checker⟩ := saved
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
  refine ⟨_, .refl, WithInputs.intro rfl ⟨rfl, ?_⟩, ?_, rfl, rfl, rfl, rfl, done, ?_⟩
  · dsimp only
    simp (disch := decide) only [DisjointRead.read_field]
    exact checker
  · simpa (config := { decide := true }) only [Live, put_apply, ↓reduceIte] using kept
  · dsimp only
    simp (config := { decide := true }) (disch := decide) only [Ready, DataSlots,
      DisjointRead.read_field, Scan.read_eight, true_and, and_true]
    exact ⟨flags, execData⟩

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
  obtain ⟨t, trace, atTest, current, same, one, raw, stop, frame, init, _⟩ :=
    vectors (data := rs 27) mapped safe access write aligned kept saved ex
  exact ⟨t, trace, atTest, current, same.trans ver, one, raw.symm ▸ len, frame, stop.symm ▸ init⟩

end BtcLean.Impl.ISA.RV64.Eval
