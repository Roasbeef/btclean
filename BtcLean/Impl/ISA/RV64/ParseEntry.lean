import BtcLean.Impl.ISA.RV64.EngineParse

/-!
  # Initializing the RV64 version-zero script parser

  The parser uses a 224-byte frame and spills the data pointer in a
  caller-provided slot. It makes a fresh tokenizer on the stack, then
  copies the eleven words into the receiver for the first Next call.

  Checked claims:
  * A sufficient stack and version zero reach the first call to Next.
  * The copied receiver is fresh, the return links survive and all
    stores stay inside the frame and caller spill area.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed Fresh)

set_option maxRecDepth 32768

variable {p : Permissions} {r : Nat → Word} {m heap : Memory} {sp : Word}

private theorem resume {addr : Word} {post : State → Prop}
    (mapped : Mapped btcdRV64CheckScriptParsesBase btcdRV64CheckScriptParses m)
    (safe : DisjointRead sp 248 btcdRV64CheckScriptParsesBase btcdRV64CheckScriptParses.size)
    (frame : Framed m heap sp 248)
    (run : Mapped btcdRV64CheckScriptParsesBase btcdRV64CheckScriptParses heap →
      Framed m heap sp 248 → CheckedArrives p ⟨addr, r, heap⟩ post) :
    CheckedArrives p ⟨addr, r, heap⟩ post :=
  run (frame.mapped safe mapped) frame

local macro "spill " mapped:ident safe:ident write:ident aligned:ident : tactic =>
  `(tactic|
    (refine ⟨Spend.rvSlot $write $aligned (by decide) (by decide) (by decide), ?_⟩
     apply resume $mapped $safe
     · exact Framed.write (by decide) (by assumption)
     intro live written
     rv_block live))

/-- The parser saves the link and data pointer on entry. -/
def saved (m : Memory) (sp : Word) (r : Nat → Word) : Memory :=
  storeLE 8 (storeLE 8 m (sp + 0) (r 1)) (sp + 240) (r 11)

/-- The stack check succeeds, the version-zero branch skips error
construction and the two saved words are in the frame and spill area. -/
theorem start (mapped : Mapped btcdRV64CheckScriptParsesBase btcdRV64CheckScriptParses m)
    (ex : TextAccess p btcdRV64CheckScriptParsesBase btcdRV64CheckScriptParses.size)
    (safe : DisjointRead sp 248 btcdRV64CheckScriptParsesBase btcdRV64CheckScriptParses.size)
    (write : Span p.writable sp 248) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp + 224) (version : r 10 = 0)
    (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (sp + 128).toNat) :
    CheckedArrives p ⟨btcdRV64CheckScriptParsesBase, r, m⟩ (fun t =>
      t.pc = btcdRV64CheckScriptParsesBase + 132 ∧ t.regs 2 = sp ∧
      t.regs 5 = 0 ∧ t.regs 6 = 0 ∧ t.regs 10 = 0 ∧ t.regs 11 = r 11 ∧
      t.regs 12 = r 12 ∧ t.regs 13 = r 13 ∧ t.regs 27 = r 27 ∧ t.mem = saved m sp r) := by
  rv_block mapped
  refine ⟨guard, ?_⟩
  simp only [stack, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  rw [ite_eq_left (by exact decide_eq_true room)]
  rv_block mapped
  simp only [stack, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  have initial : Framed m m sp 248 := fun _ _ _ => rfl
  spill mapped safe write aligned
  simp only [stack, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  spill mapped safe write aligned
  simp only [BitVec.reduceAdd, store64_twice]
  spill mapped safe write aligned
  rename_i image full
  rw [version, ite_eq_right (by decide)]
  rv_block image
  exact ⟨_, .refl, rfl, BitVec.add_zero _, rfl, rfl, version, rfl, rfl, rfl, rfl, rfl⟩

/-- The temporary tokenizer occupies eleven consecutive words. -/
def cleared (m : Memory) (sp : Word) : Memory :=
  [24, 32, 40, 48, 56, 64, 72, 80, 88, 96, 104].foldl
    (fun out off => storeLE 8 out (sp + off) 0) m

private theorem clear (mapped : Mapped btcdRV64CheckScriptParsesBase btcdRV64CheckScriptParses m)
    (ex : TextAccess p btcdRV64CheckScriptParsesBase btcdRV64CheckScriptParses.size)
    (safe : DisjointRead sp 248 btcdRV64CheckScriptParsesBase btcdRV64CheckScriptParses.size)
    (write : Span p.writable sp 248) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp) :
    CheckedArrives p ⟨btcdRV64CheckScriptParsesBase + 132, r, m⟩ (fun t =>
      t.pc = btcdRV64CheckScriptParsesBase + 180 ∧ t.regs = put r 7 (sp + 24) ∧
      t.mem = cleared m sp) := by
  have initial : Framed m m sp 248 := fun _ _ _ => rfl
  rv_block mapped
  iterate 10
    simp (config := { failIfUnchanged := false }) only
      [stack, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat, store64]
    spill mapped safe write aligned
  simp only [BitVec.reduceAdd, BitVec.ofNat_eq_ofNat, store64]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  exact ⟨_, .refl, rfl, rfl, rfl⟩

/-- The version-zero fields, input slice, nil error and initial ordinal
are installed in the temporary tokenizer. -/
def fill (m : Memory) (sp data len cap : Word) : Memory :=
  let version := storeLE 2 m (sp + 48) 0
  let slice := storeLE 8 (storeLE 8 (storeLE 8 version (sp + 24) data)
    (sp + 32) len) (sp + 40) cap
  storeLE 4 (storeLE 8 (storeLE 8 slice (sp + 96) 0) (sp + 104) 0) (sp + 56) (-1)

private theorem fillFields
    (mapped : Mapped btcdRV64CheckScriptParsesBase btcdRV64CheckScriptParses m)
    (ex : TextAccess p btcdRV64CheckScriptParsesBase btcdRV64CheckScriptParses.size)
    (safe : DisjointRead sp 248 btcdRV64CheckScriptParsesBase btcdRV64CheckScriptParses.size)
    (write : Span p.writable sp 248) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp) (version : r 10 = 0) (left : r 5 = 0) (right : r 6 = 0) :
    CheckedArrives p ⟨btcdRV64CheckScriptParsesBase + 180, r, m⟩ (fun t =>
      t.pc = btcdRV64CheckScriptParsesBase + 198 ∧ t.regs = put r 5 (-1) ∧
      t.mem = fill m sp (r 11) (r 12) (r 13)) := by
  have initial : Framed m m sp 248 := fun _ _ _ => rfl
  rv_block mapped
  simp only [stack, version]
  have slot := (Spend.rvSlot (off := 48) (n := 8) write aligned
    (by decide) (by decide) (by decide)).1
  refine ⟨⟨by omega, write.field 48 2 (by decide)⟩, ?_⟩
  apply resume mapped safe
  · exact Framed.write (by decide) initial
  intro image written
  rv_block image
  iterate 5
    simp only [stack, left, right, store64]
    spill mapped safe write aligned
  simp only [stack]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  exact ⟨_, .refl, rfl, rfl, rfl⟩

/-- Copy all eleven words from the temporary into the receiver of Next. -/
def copied (m : Memory) (sp : Word) : Memory :=
  [24, 32, 40, 48, 56, 64, 72, 80, 88, 96, 104].foldl
    (fun out off => storeLE 8 out (sp + (off + 88)) (readLE m (sp + off) 8)) m

set_option maxHeartbeats 1500000 in
-- The copy has eleven intervening writes between the original and final heap.
private theorem copy (mapped : Mapped btcdRV64CheckScriptParsesBase btcdRV64CheckScriptParses m)
    (ex : TextAccess p btcdRV64CheckScriptParsesBase btcdRV64CheckScriptParses.size)
    (safe : DisjointRead sp 248 btcdRV64CheckScriptParsesBase btcdRV64CheckScriptParses.size)
    (write : Span p.writable sp 248) (aligned : sp.toNat % 8 = 0)
    (read : Span p.readable sp 248) (stack : r 2 = sp) (src : r 7 = sp + 24) :
    CheckedArrives p ⟨btcdRV64CheckScriptParsesBase + 198, r, m⟩ (fun t =>
      t.pc = btcdRV64NextBase ∧ t.regs 1 = btcdRV64CheckScriptParsesBase + 298 ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = sp + 112 ∧ t.mem = copied m sp) := by
  have initial : Framed m m sp 248 := fun _ _ _ => rfl
  rv_block mapped
  iterate 11
    simp (disch := decide) only [stack, src, store64, BitVec.add_assoc, BitVec.reduceAdd,
      BitVec.ofNat_eq_ofNat, DisjointRead.read_field]
    refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
    spill mapped safe write aligned
  rename_i final filled
  rv_block final
  exact ⟨_, .refl, rfl, rfl, stack, rfl, rfl, rfl⟩

/-- Parser memory at the first call to Next. -/
def initialized (m : Memory) (sp : Word) (r : Nat → Word) : Memory :=
  copied (fill (cleared (saved m sp r) sp) sp (r 11) (r 12) (r 13)) sp

set_option maxHeartbeats 600000 in
-- After combining the duplicate link store, check the 31 remaining updates.
/-- All parser stores stay in the local frame or the supplied spill area. -/
theorem initialized_framed (m : Memory) (sp : Word) (r : Nat → Word) :
    Framed m (initialized m sp r) sp 248 := by
  unfold initialized copied fill cleared saved
  simp only [List.foldl_cons, List.foldl_nil]
  iterate 31
    apply Framed.write
    · decide
  exact fun _ _ _ => rfl

set_option maxHeartbeats 1000000 in
-- The proof follows both saved words through all temporary and copy stores.
/-- Both the parser's saved return address and the caller's previously
saved link remain readable after initialization. -/
theorem links (m : Memory) (sp : Word) (r : Nat → Word) :
    readLE (initialized m sp r) (sp + 0) 8 = r 1 ∧
    readLE (initialized m sp r) (sp + 224) 8 = readLE m (sp + 224) 8 := by
  unfold initialized copied fill cleared saved
  simp (disch := decide) only [List.foldl_cons, List.foldl_nil, DisjointRead.read_field,
    Scan.read_eight, true_and]

private theorem copiedHigh (src dst : Memory) (a b : Word) :
    readLE (storeLE 8 dst a (readLE src b 8)) (a + 4) 4 = readLE src (b + 4) 4 := by
  have addr (i : Nat) : a + 4 + BitVec.ofNat 64 i - a = 4 + BitVec.ofNat 64 i := by
    rw [BitVec.add_assoc, BitVec.add_comm a, BitVec.add_sub_cancel]
  simp (config := { decide := true }) only [readLE, storeLE, addr, ↓reduceIte]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  interval_cases i <;> simp [BitVec.add_assoc]

private theorem copiedLow (src dst : Memory) (a b : Word) :
    (readLE (storeLE 8 dst a (readLE src b 8)) a 4).truncate 32 =
      (readLE src b 4).truncate 32 := by
  have addr (i : Nat) : a + BitVec.ofNat 64 i - a = BitVec.ofNat 64 i := by
    rw [BitVec.add_comm a, BitVec.add_sub_cancel]
  simp (config := { decide := true }) only [readLE, storeLE, addr, ↓reduceIte]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  interval_cases i <;> simp

set_option maxHeartbeats 1500000 in
-- Simplify the eleven word copies against the stores into the temporary.
/-- Clearing, filling and copying the eleven words creates a fresh
tokenizer for the supplied script, regardless of the initial frame. -/
theorem fresh_copied (m : Memory) (sp data len cap : Word) :
    Fresh (copied (fill (cleared m sp) sp data len cap) sp) (sp + 112) data len cap := by
  unfold Fresh copied fill cleared
  simp (disch := decide) only [List.foldl_cons, List.foldl_nil, DisjointRead.read_field,
    Scan.read_eight, BitVec.add_assoc, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat, true_and]
  refine ⟨?_, ?_, trivial⟩
  · rw [show sp + 140#64 = sp + 136#64 + 4 by rw [BitVec.add_assoc]; rfl]
    rw [copiedHigh, BitVec.add_assoc]
    simp (disch := decide) only [BitVec.reduceAdd, BitVec.ofNat_eq_ofNat, DisjointRead.read_field]
    rw [show sp + 52#64 = sp + 48#64 + 4 by rw [BitVec.add_assoc]; rfl]
    exact Scan.high_zero ..
  · rw [copiedLow, readLE_store32]
    rfl

/-- The receiver contains a fresh tokenizer for the original script. -/
theorem receiver (m : Memory) (sp : Word) (r : Nat → Word) :
    Fresh (initialized m sp r) (sp + 112) (r 11) (r 12) (r 13) :=
  fresh_copied (saved m sp r) sp (r 11) (r 12) (r 13)

private theorem saved_framed (m : Memory) (sp : Word) (r : Nat → Word) :
    Framed m (saved m sp r) sp 248 :=
  Framed.write (by decide) (Framed.write (by decide) (fun _ _ _ => rfl))

private theorem cleared_framed (m : Memory) (sp : Word) :
    Framed m (cleared m sp) sp 248 := by
  unfold cleared
  simp only [List.foldl_cons, List.foldl_nil]
  iterate 11
    apply Framed.write
    · decide
  exact fun _ _ _ => rfl

private theorem fill_framed (m : Memory) (sp data len cap : Word) :
    Framed m (fill m sp data len cap) sp 248 := by
  unfold fill
  iterate 7
    apply Framed.write
    · decide
  exact fun _ _ _ => rfl

/-- The linked parser entry reaches the first Next call with the
224-byte stack frame, the copied tokenizer and the link to offset 298. -/
theorem firstNext (mapped : Mapped btcdRV64CheckScriptParsesBase btcdRV64CheckScriptParses m)
    (ex : TextAccess p btcdRV64CheckScriptParsesBase btcdRV64CheckScriptParses.size)
    (safe : DisjointRead sp 248 btcdRV64CheckScriptParsesBase btcdRV64CheckScriptParses.size)
    (write : Span p.writable sp 248) (aligned : sp.toNat % 8 = 0)
    (read : Span p.readable sp 248)
    (stack : r 2 = sp + 224) (version : r 10 = 0)
    (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (sp + 128).toNat) :
    CheckedArrives p ⟨btcdRV64CheckScriptParsesBase, r, m⟩ (fun t =>
      t.pc = btcdRV64NextBase ∧ t.regs 1 = btcdRV64CheckScriptParsesBase + 298 ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = sp + 112 ∧
      t.mem = initialized m sp r) := by
  obtain ⟨⟨pc, rs, out⟩, path, addr, top, left, right, ver, ptr, len, cap, g, mem⟩ :=
    start mapped ex safe write aligned stack version guard room
  dsimp only at addr top left right ver ptr len cap g mem
  subst pc out
  have first := (saved_framed m sp r).mapped safe mapped
  obtain ⟨⟨pc, cur, out⟩, run, dest, rg, zero⟩ := clear first ex safe write aligned top
  dsimp only at dest rg zero
  subst pc cur out
  have next := (cleared_framed _ sp).mapped safe first
  obtain ⟨⟨pc, cur, out⟩, part, atCopy, regs, ready⟩ :=
    fillFields (r := put rs 7 (sp + 24)) next ex safe write aligned top ver left right
  dsimp only at atCopy regs ready
  subst pc cur out
  have last := (fill_framed _ sp (rs 11) (rs 12) (rs 13)).mapped safe next
  obtain ⟨t, handoff, address, link, rsp, thread, tok, fields⟩ :=
    copy (r := put (put rs 7 (sp + 24)) 5 (-1)) last ex safe write aligned read top rfl
  refine ⟨t, path.trans (run.trans (part.trans handoff)), address, link, rsp, thread.trans g,
    tok, ?_⟩
  rw [fields, ptr, len, cap]
  rfl

end BtcLean.Impl.ISA.RV64.Parse
