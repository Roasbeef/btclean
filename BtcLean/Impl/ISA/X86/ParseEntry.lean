import BtcLean.Impl.ISA.X86.EngineParse
import BtcLean.Impl.ISA.RV64.ParseEntry

/-!
  # Initializing the x86-64 version-zero script parser

  Relative to the stack pointer at Next entry, the temporary and
  receiver start at offsets 24 and 112 on both architectures. On
  x86-64 the final XMM store repeats one word, so the six vector
  stores produce the same eleven-word copy.

  Checked claims:
  * Version zero and sufficient stack reach the first Next call.
  * The receiver is a fresh tokenizer for the supplied slice.
  * All stores stay inside the frame and the caller's spill area.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead store64_twice)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed Fresh)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Parse (cleared fill copied)

set_option maxRecDepth 32768

variable {p : Permissions} {r : Nat → Word} {m heap : Memory} {sp fs : Word} {f : Flags}

private theorem zeroAdd (a : Word) : 0 + a = a := BitVec.zero_add a

private theorem above {a b : Word} (lt : a.toNat < b.toNat) :
    ¬(decide (b.toNat < a.toNat) || b == a) = true := by
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact fun h => h.elim (Nat.not_lt_of_ge lt.le) (fun e => Nat.ne_of_gt lt (congrArg _ e))

private theorem addZero (a : Word) : a + 0 = a := BitVec.add_zero a

private theorem twice (m : Memory) (a v : Word) :
    storeLE 8 (storeLE 8 m a v) a v = storeLE 8 m a v := store64_twice ..

private theorem resume {addr : Word} {post : State → Prop}
    (mapped : Mapped btcdAMD64CheckScriptParsesBase btcdAMD64CheckScriptParses m)
    (safe : DisjointRead sp 256 btcdAMD64CheckScriptParsesBase btcdAMD64CheckScriptParses.size)
    (frame : Framed m heap sp 256)
    (run : Mapped btcdAMD64CheckScriptParsesBase btcdAMD64CheckScriptParses heap →
      Framed m heap sp 256 → CheckedArrives p ⟨addr, r, f, heap, fs⟩ post) :
    CheckedArrives p ⟨addr, r, f, heap, fs⟩ post :=
  run (frame.mapped safe mapped) frame

local macro "spill " mapped:ident safe:ident write:ident : tactic =>
  `(tactic|
    (refine ⟨Spend.xSlot $write (by decide), ?_⟩
     apply resume $mapped $safe
     · exact Framed.write (by decide) (by assumption)
     intro live written
     x86_block live))

/-- The prologue saves the caller's frame pointer and spills the script pointer. -/
def saved (m : Memory) (sp : Word) (r : Nat → Word) : Memory :=
  storeLE 8 (storeLE 8 m (sp + 224) (r 5)) (sp + 248) (r 3)

/-- With room on the stack, version zero bypasses error construction
and leaves both error registers clear. -/
theorem start (mapped : Mapped btcdAMD64CheckScriptParsesBase btcdAMD64CheckScriptParses m)
    (ex : UserSpan p.executable btcdAMD64CheckScriptParsesBase btcdAMD64CheckScriptParses.size)
    (safe : DisjointRead sp 256 btcdAMD64CheckScriptParsesBase btcdAMD64CheckScriptParses.size)
    (write : UserSpan p.writable sp 256)
    (stack : r 4 = sp + 232) (version : r 0 = 0)
    (guard : UserSpan p.readable (r 14 + 16) 8)
    (room : (readLE m (r 14 + 16) 8).toNat < (sp + 136).toNat) :
    CheckedArrives p ⟨btcdAMD64CheckScriptParsesBase, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64CheckScriptParsesBase + 181 ∧ t.regs 4 = sp + 8 ∧
      t.regs 5 = sp + 224 ∧ t.regs 14 = r 14 ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.fsBase = fs ∧ t.regs 0 = 0 ∧ t.regs 2 = 0 ∧ t.regs 6 = 0 ∧ t.regs 3 = r 3 ∧
      t.regs 1 = r 1 ∧ t.regs 7 = r 7 ∧ t.mem = saved m sp r) := by
  have initial : Framed m m sp 256 := fun _ _ _ => rfl
  x86_block mapped
  simp only [zeroAdd, stack, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨guard, ?_⟩
  rw [ite_eq_right (by exact above room)]
  x86_block mapped
  iterate 2
    simp only [zeroAdd, stack, BitVec.sub_eq_add_neg, BitVec.add_assoc,
      BitVec.reduceNeg, BitVec.reduceAdd]
    spill mapped safe write
  rename_i image kept
  rw [version, ite_eq_right (by decide)]
  x86_block image
  refine ⟨?_, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, version, rfl, rfl, rfl, rfl, rfl, rfl⟩
  dsimp only
  decide

local macro "vectorStore " mapped:ident safe:ident write:ident : tactic =>
  `(tactic|
    (refine ⟨Spend.xSlot $write (by decide), ?_⟩
     apply resume $mapped $safe
     · exact Framed.write (by decide) (Framed.write (by decide) (by assumption))
     intro live written
     x86_block live))

private theorem clear (mapped : Mapped btcdAMD64CheckScriptParsesBase btcdAMD64CheckScriptParses m)
    (ex : UserSpan p.executable btcdAMD64CheckScriptParsesBase btcdAMD64CheckScriptParses.size)
    (safe : DisjointRead sp 256 btcdAMD64CheckScriptParsesBase btcdAMD64CheckScriptParses.size)
    (write : UserSpan p.writable sp 256)
    (stack : r 4 = sp + 8) (lo : r 46 = 0) (hi : r 47 = 0) :
    CheckedArrives p ⟨btcdAMD64CheckScriptParsesBase + 181, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64CheckScriptParsesBase + 215 ∧ t.regs = put r 8 (sp + 24) ∧
      t.fsBase = fs ∧ t.mem = cleared m sp) := by
  have initial : Framed m m sp 256 := fun _ _ _ => rfl
  x86_block mapped
  iterate 5
    simp only [zeroAdd, stack, lo, hi, BitVec.add_assoc, BitVec.reduceAdd]
    vectorStore mapped safe write
  simp only [zeroAdd, lo, hi, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_, _, .refl, rfl, rfl, rfl, ?_⟩
  · dsimp only
    decide
  · dsimp only
    rw [twice]
    rfl

private theorem fillFields
    (mapped : Mapped btcdAMD64CheckScriptParsesBase btcdAMD64CheckScriptParses m)
    (ex : UserSpan p.executable btcdAMD64CheckScriptParsesBase btcdAMD64CheckScriptParses.size)
    (safe : DisjointRead sp 256 btcdAMD64CheckScriptParsesBase btcdAMD64CheckScriptParses.size)
    (write : UserSpan p.writable sp 256)
    (stack : r 4 = sp + 8) (version : r 0 = 0) (left : r 2 = 0) (right : r 6 = 0) :
    CheckedArrives p ⟨btcdAMD64CheckScriptParsesBase + 215, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64CheckScriptParsesBase + 253 ∧ t.regs = r ∧ t.fsBase = fs ∧
      t.mem = fill m sp (r 3) (r 1) (r 7)) := by
  have initial : Framed m m sp 256 := fun _ _ _ => rfl
  x86_block mapped
  iterate 6
    simp only [zeroAdd, stack, left, right, version, BitVec.add_assoc, BitVec.reduceAdd]
    spill mapped safe write
  simp only [zeroAdd, stack, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_, _, .refl, rfl, rfl, rfl, rfl⟩
  dsimp only
  decide

/-- The machine pushes the return link after the six vector copies. -/
def linked (m : Memory) (sp : Word) : Memory :=
  storeLE 8 (copied m sp) (sp + 0) (btcdAMD64CheckScriptParsesBase + 328)

set_option maxHeartbeats 1600000 in
-- The final overlapping copy reads through ten intervening word stores.
private theorem copy (mapped : Mapped btcdAMD64CheckScriptParsesBase btcdAMD64CheckScriptParses m)
    (ex : UserSpan p.executable btcdAMD64CheckScriptParsesBase btcdAMD64CheckScriptParses.size)
    (safe : DisjointRead sp 256 btcdAMD64CheckScriptParsesBase btcdAMD64CheckScriptParses.size)
    (write : UserSpan p.writable sp 256)
    (read : UserSpan p.readable sp 256) (stack : r 4 = sp + 8) (src : r 8 = sp + 24) :
    CheckedArrives p ⟨btcdAMD64CheckScriptParsesBase + 253, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64NextBase ∧ t.regs 4 = sp ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧
      t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 0 = sp + 112 ∧
      t.mem = linked m sp) := by
  have initial : Framed m m sp 256 := fun _ _ _ => rfl
  x86_block mapped
  iterate 6
    simp (disch := decide) only [zeroAdd, stack, src, BitVec.add_assoc, BitVec.reduceAdd,
      DisjointRead.read_field]
    refine ⟨Spend.xSlot read (by decide), ?_⟩
    vectorStore mapped safe write
  rename_i image full
  x86_block image
  simp only [stack, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  rw [twice]
  refine ⟨Spend.xSlot write (by decide), ?_, _, .refl, rfl, addZero sp, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl⟩
  dsimp only
  decide

/-- Parser memory when Next receives the copied tokenizer. -/
def initialized (m : Memory) (sp : Word) (r : Nat → Word) : Memory :=
  linked (fill (cleared (saved m sp r) sp) sp (r 3) (r 1) (r 7)) sp

set_option maxHeartbeats 600000 in
-- Check all the local stores including the outgoing call.
/-- All parser stores stay in the frame or its argument spill area. -/
theorem initialized_framed (m : Memory) (sp : Word) (r : Nat → Word) :
    Framed m (initialized m sp r) sp 256 := by
  unfold initialized linked copied fill cleared saved
  simp only [List.foldl_cons, List.foldl_nil]
  iterate 32
    apply Framed.write
    · decide
  exact fun _ _ _ => rfl

set_option maxHeartbeats 1200000 in
-- The saved caller BP and return address lie beyond both tokenizer copies.
/-- The outgoing link, saved BP and caller's link are available
when the tokenizer starts. -/
theorem links (m : Memory) (sp : Word) (r : Nat → Word) :
    readLE (initialized m sp r) (sp + 0) 8 = btcdAMD64CheckScriptParsesBase + 328 ∧
    readLE (initialized m sp r) (sp + 224) 8 = r 5 ∧
    readLE (initialized m sp r) (sp + 232) 8 = readLE m (sp + 232) 8 := by
  unfold initialized linked copied fill cleared saved
  simp (disch := decide) only [List.foldl_cons, List.foldl_nil, DisjointRead.read_field,
    Scan.read_eight, true_and]

/-- The return address pushed by CALL leaves the copied receiver intact. -/
theorem receiver (m : Memory) (sp : Word) (r : Nat → Word) :
    Fresh (initialized m sp r) (sp + 112) (r 3) (r 1) (r 7) := by
  have fresh := RV64.Parse.fresh_copied (saved m sp r) sp (r 3) (r 1) (r 7)
  unfold initialized linked Fresh
  simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd, DisjointRead.read_field]
  simpa only [Fresh, BitVec.add_assoc, BitVec.reduceAdd] using fresh

private theorem saved_framed (m : Memory) (sp : Word) (r : Nat → Word) :
    Framed m (saved m sp r) sp 256 :=
  Framed.write (by decide) (Framed.write (by decide) (fun _ _ _ => rfl))

private theorem cleared_framed (m : Memory) (sp : Word) :
    Framed m (cleared m sp) sp 256 := by
  unfold cleared
  simp only [List.foldl_cons, List.foldl_nil]
  iterate 11
    apply Framed.write
    · decide
  exact fun _ _ _ => rfl

private theorem fill_framed (m : Memory) (sp data len cap : Word) :
    Framed m (fill m sp data len cap) sp 256 := by
  unfold fill
  iterate 7
    apply Framed.write
    · decide
  exact fun _ _ _ => rfl

/-- For version zero, sufficient stack and zero XMM15, the linked
parser calls Next on the tokenizer at frame offset 112. -/
theorem firstNext (mapped : Mapped btcdAMD64CheckScriptParsesBase btcdAMD64CheckScriptParses m)
    (ex : UserSpan p.executable btcdAMD64CheckScriptParsesBase btcdAMD64CheckScriptParses.size)
    (safe : DisjointRead sp 256 btcdAMD64CheckScriptParsesBase btcdAMD64CheckScriptParses.size)
    (write : UserSpan p.writable sp 256)
    (read : UserSpan p.readable sp 256) (lo : r 46 = 0) (hi : r 47 = 0)
    (stack : r 4 = sp + 232) (version : r 0 = 0)
    (guard : UserSpan p.readable (r 14 + 16) 8)
    (room : (readLE m (r 14 + 16) 8).toNat < (sp + 136).toNat) :
    CheckedArrives p ⟨btcdAMD64CheckScriptParsesBase, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64NextBase ∧ t.regs 4 = sp ∧ t.regs 5 = sp + 224 ∧ t.regs 14 = r 14 ∧
      t.fsBase = fs ∧ t.regs 46 = 0 ∧ t.regs 47 = 0 ∧ t.regs 0 = sp + 112 ∧
      t.mem = initialized m sp r) := by
  obtain ⟨user, ⟨pc, rs, flags, out, tls⟩, path, addr, top, base, g, low, high, seg, ver,
    left, right, ptr, len, cap, mem⟩ :=
    start (f := f) (fs := fs) mapped ex safe write stack version guard room
  dsimp only at addr top base g low high seg ver left right ptr len cap mem
  subst pc tls out
  have first := (saved_framed m sp r).mapped safe mapped
  obtain ⟨_, ⟨pc, cur, f', out, tls⟩, run, dest, rg, segment, zero⟩ :=
    clear (fs := fs) (f := flags) first ex safe write top (low.trans lo) (high.trans hi)
  dsimp only at dest rg segment zero
  subst pc cur tls out
  have next := (cleared_framed _ sp).mapped safe first
  obtain ⟨_, ⟨pc, cur, f'', out, tls⟩, part, atCopy, regs, seg, ready⟩ :=
    fillFields (r := put rs 8 (sp + 24)) (fs := fs) (f := f')
      next ex safe write top ver left right
  dsimp only at atCopy regs seg ready
  subst pc cur tls out
  have last := (fill_framed _ sp (rs 3) (rs 1) (rs 7)).mapped safe next
  obtain ⟨_, t, handoff, address, rsp, bp, thread, tls, l, h, tok, fields⟩ :=
    copy (r := put rs 8 (sp + 24)) (fs := fs) (f := f'') last ex safe write read top rfl
  refine ⟨user, t, path.trans (run.trans (part.trans handoff)), address, rsp, bp.trans base,
    thread.trans g, tls, l.trans (low.trans lo), h.trans (high.trans hi), tok, ?_⟩
  rw [fields, ptr, len, cap]
  rfl

end BtcLean.Impl.ISA.X86.Parse
