import BtcLean.Impl.ISA.FinalDataImages
import BtcLean.Impl.ISA.X86.ParseEntry

/-!
  # btcd's finalOpcodeData sets up its tokenizer on x86-64

  finalOpcodeData returns the data of the last push of a script. It parses the
  script with ScriptTokenizer.Next. All offsets here start at the lowest byte
  that the function or Next writes. The return address is at offset 296.

  Checked claims:
  * For a script that is not empty, the function calls Next on a new tokenizer.
  * The words for the last data slice are zero.
  * All stores stay inside the stack area of the function.
-/

namespace BtcLean.Impl.ISA.X86.FinalData

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead store64_twice)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed Fresh)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Parse (cleared fill copied)

set_option maxRecDepth 32768

variable {p : Permissions} {r : Nat → Word} {m heap : Memory} {b fs : Word} {f : Flags}

private theorem zeroAdd (a : Word) : 0 + a = a := BitVec.zero_add a

private theorem above {a b : Word} (lt : a.toNat < b.toNat) :
    ¬(decide (b.toNat < a.toNat) || b == a) = true := by
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact fun h => h.elim (Nat.not_lt_of_ge lt.le) (fun e => Nat.ne_of_gt lt (congrArg _ e))

private theorem twice (m : Memory) (a v : Word) :
    storeLE 8 (storeLE 8 m a v) a v = storeLE 8 m a v := store64_twice ..

private theorem resume {addr : Word} {post : State → Prop}
    (mapped : Mapped btcdAMD64FinalOpcodeDataBase btcdAMD64FinalOpcodeData m)
    (safe : DisjointRead b 320 btcdAMD64FinalOpcodeDataBase btcdAMD64FinalOpcodeData.size)
    (frame : Framed m heap b 320)
    (run : Mapped btcdAMD64FinalOpcodeDataBase btcdAMD64FinalOpcodeData heap →
      Framed m heap b 320 → CheckedArrives p ⟨addr, r, f, heap, fs⟩ post) :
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
def saved (m : Memory) (b : Word) (r : Nat → Word) : Memory :=
  storeLE 8 (storeLE 8 m (b + 288) (r 5)) (b + 312) (r 3)

/-- For version zero and a script that is not empty, the function reaches the
setup of its tokenizer. -/
theorem start (mapped : Mapped btcdAMD64FinalOpcodeDataBase btcdAMD64FinalOpcodeData m)
    (ex : UserSpan p.executable btcdAMD64FinalOpcodeDataBase btcdAMD64FinalOpcodeData.size)
    (safe : DisjointRead b 320 btcdAMD64FinalOpcodeDataBase btcdAMD64FinalOpcodeData.size)
    (write : UserSpan p.writable b 320)
    (stack : r 4 = b + 296) (version : r 0 = 0) (some : r 1 ≠ 0)
    (guard : UserSpan p.readable (r 14 + 16) 8)
    (room : (readLE m (r 14 + 16) 8).toNat < (b + 176).toNat) :
    CheckedArrives p ⟨btcdAMD64FinalOpcodeDataBase, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64FinalOpcodeDataBase + 190 ∧ t.regs 4 = b + 48 ∧
      t.regs 5 = b + 288 ∧ t.regs 14 = r 14 ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.fsBase = fs ∧ t.regs 0 = 0 ∧ t.regs 2 = 0 ∧ t.regs 6 = 0 ∧ t.regs 3 = r 3 ∧
      t.regs 1 = r 1 ∧ t.regs 7 = r 7 ∧ t.mem = saved m b r) := by
  have initial : Framed m m b 320 := fun _ _ _ => rfl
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
  rw [ite_eq_right (by simpa using some)]
  x86_block image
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

private theorem clear (mapped : Mapped btcdAMD64FinalOpcodeDataBase btcdAMD64FinalOpcodeData m)
    (ex : UserSpan p.executable btcdAMD64FinalOpcodeDataBase btcdAMD64FinalOpcodeData.size)
    (safe : DisjointRead b 320 btcdAMD64FinalOpcodeDataBase btcdAMD64FinalOpcodeData.size)
    (write : UserSpan p.writable b 320)
    (stack : r 4 = b + 48) (lo : r 46 = 0) (hi : r 47 = 0) :
    CheckedArrives p ⟨btcdAMD64FinalOpcodeDataBase + 190, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64FinalOpcodeDataBase + 224 ∧ t.regs = put r 8 (b + 80) ∧
      t.fsBase = fs ∧ t.mem = cleared m (b + 56)) := by
  have initial : Framed m m b 320 := fun _ _ _ => rfl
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
    simp only [cleared, List.foldl_cons, List.foldl_nil, BitVec.add_assoc, BitVec.reduceAdd,
      BitVec.ofNat_eq_ofNat]

private theorem fillFields
    (mapped : Mapped btcdAMD64FinalOpcodeDataBase btcdAMD64FinalOpcodeData m)
    (ex : UserSpan p.executable btcdAMD64FinalOpcodeDataBase btcdAMD64FinalOpcodeData.size)
    (safe : DisjointRead b 320 btcdAMD64FinalOpcodeDataBase btcdAMD64FinalOpcodeData.size)
    (write : UserSpan p.writable b 320)
    (stack : r 4 = b + 48) (version : r 0 = 0) (left : r 2 = 0) (right : r 6 = 0) :
    CheckedArrives p ⟨btcdAMD64FinalOpcodeDataBase + 224, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64FinalOpcodeDataBase + 262 ∧ t.regs = r ∧ t.fsBase = fs ∧
      t.mem = fill m (b + 56) (r 3) (r 1) (r 7)) := by
  have initial : Framed m m b 320 := fun _ _ _ => rfl
  x86_block mapped
  iterate 6
    simp only [zeroAdd, stack, left, right, version, BitVec.add_assoc, BitVec.reduceAdd]
    spill mapped safe write
  simp only [zeroAdd, stack, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_, _, .refl, rfl, rfl, rfl, ?_⟩
  · dsimp only
    decide
  · simp only [fill, BitVec.add_assoc, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat]

/-- The call of Next stores the words for the last data slice and the return
address. -/
def linked (m : Memory) (b ptr len cap : Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 m (b + 72) cap) (b + 64) len) (b + 256) ptr) (b + 40)
    (btcdAMD64FinalOpcodeDataBase + 402)

/-- The function keeps the last data slice in its frame and calls Next. -/
theorem callNext (mapped : Mapped btcdAMD64FinalOpcodeDataBase btcdAMD64FinalOpcodeData m)
    (ex : UserSpan p.executable btcdAMD64FinalOpcodeDataBase btcdAMD64FinalOpcodeData.size)
    (safe : DisjointRead b 320 btcdAMD64FinalOpcodeDataBase btcdAMD64FinalOpcodeData.size)
    (write : UserSpan p.writable b 320) (stack : r 4 = b + 48) :
    CheckedArrives p ⟨btcdAMD64FinalOpcodeDataBase + 379, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64NextBase ∧ t.regs = put r 4 (b + 40) ∧ t.fsBase = fs ∧
      t.mem = linked m b (r 3) (r 2) (r 1)) := by
  have initial : Framed m m b 320 := fun _ _ _ => rfl
  x86_block mapped
  iterate 3
    simp only [zeroAdd, stack, BitVec.add_assoc, BitVec.reduceAdd]
    spill mapped safe write
  simp only [stack, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_, _, .refl, rfl, rfl, rfl, rfl⟩
  dsimp only
  decide

set_option maxHeartbeats 1600000 in
-- The final overlapping copy reads through ten intervening word stores.
private theorem copy (mapped : Mapped btcdAMD64FinalOpcodeDataBase btcdAMD64FinalOpcodeData m)
    (ex : UserSpan p.executable btcdAMD64FinalOpcodeDataBase btcdAMD64FinalOpcodeData.size)
    (safe : DisjointRead b 320 btcdAMD64FinalOpcodeDataBase btcdAMD64FinalOpcodeData.size)
    (write : UserSpan p.writable b 320)
    (read : UserSpan p.readable b 320) (stack : r 4 = b + 48) (src : r 8 = b + 80) :
    CheckedArrives p ⟨btcdAMD64FinalOpcodeDataBase + 262, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64FinalOpcodeDataBase + 379 ∧ t.regs 4 = b + 48 ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = b + 168 ∧ t.regs 1 = 0 ∧ t.regs 2 = 0 ∧ t.regs 3 = 0 ∧
      t.mem = copied m (b + 56)) := by
  have initial : Framed m m b 320 := fun _ _ _ => rfl
  x86_block mapped
  iterate 6
    simp (disch := decide) only [zeroAdd, stack, src, BitVec.add_assoc, BitVec.reduceAdd,
      DisjointRead.read_field]
    refine ⟨Spend.xSlot read (by decide), ?_⟩
    vectorStore mapped safe write
  rw [twice]
  refine ⟨?_, _, .refl, rfl, stack, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · dsimp only
    decide
  · simp only [copied, List.foldl_cons, List.foldl_nil, BitVec.add_assoc, BitVec.reduceAdd,
      BitVec.ofNat_eq_ofNat]

/-- The memory when Next gets the new tokenizer. -/
def initialized (m : Memory) (b : Word) (r : Nat → Word) : Memory :=
  copied (fill (cleared (saved m b r) (b + 56)) (b + 56) (r 3) (r 1) (r 7)) (b + 56)

set_option maxHeartbeats 600000 in
-- Check all the local stores.
/-- All stores of the setup stay in the stack area. -/
theorem initialized_framed (m : Memory) (b : Word) (r : Nat → Word) :
    Framed m (initialized m b r) b 320 := by
  unfold initialized copied fill cleared saved
  simp only [List.foldl_cons, List.foldl_nil, BitVec.add_assoc, BitVec.reduceAdd,
    BitVec.ofNat_eq_ofNat]
  iterate 31
    apply Framed.write
    · decide
  exact fun _ _ _ => rfl

/-- The stores before a call of Next stay in the stack area. -/
theorem linked_framed (m : Memory) (b ptr len cap : Word) :
    Framed m (linked m b ptr len cap) b 320 := by
  unfold linked
  iterate 4
    apply Framed.write
    · decide
  exact fun _ _ _ => rfl

set_option maxHeartbeats 1200000 in
-- Both words lie beyond both tokenizer copies.
/-- The saved frame pointer and the return address survive the setup. -/
theorem links (m : Memory) (b : Word) (r : Nat → Word) :
    readLE (initialized m b r) (b + 288) 8 = r 5 ∧
    readLE (initialized m b r) (b + 296) 8 = readLE m (b + 296) 8 := by
  unfold initialized copied fill cleared saved
  simp (disch := decide) only [List.foldl_cons, List.foldl_nil, BitVec.add_assoc,
    BitVec.reduceAdd, BitVec.ofNat_eq_ofNat, DisjointRead.read_field, Scan.read_eight, true_and]

/-- The receiver of Next is a new tokenizer for the script. -/
theorem receiver (m : Memory) (b : Word) (r : Nat → Word) :
    Fresh (initialized m b r) (b + 168) (r 3) (r 1) (r 7) := by
  have fresh := RV64.Parse.fresh_copied (saved m b r) (b + 56) (r 3) (r 1) (r 7)
  rwa [BitVec.add_assoc] at fresh

private theorem cleared_framed (m : Memory) (b : Word) :
    Framed m (cleared m (b + 56)) b 320 := by
  unfold cleared
  simp only [List.foldl_cons, List.foldl_nil, BitVec.add_assoc, BitVec.reduceAdd,
    BitVec.ofNat_eq_ofNat]
  iterate 11
    apply Framed.write
    · decide
  exact fun _ _ _ => rfl

private theorem fill_framed (m : Memory) (b data len cap : Word) :
    Framed m (fill m (b + 56) data len cap) b 320 := by
  unfold fill
  simp only [BitVec.add_assoc, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat]
  iterate 7
    apply Framed.write
    · decide
  exact fun _ _ _ => rfl

/-- finalOpcodeData calls Next for the first time. -/
theorem firstNext (mapped : Mapped btcdAMD64FinalOpcodeDataBase btcdAMD64FinalOpcodeData m)
    (ex : UserSpan p.executable btcdAMD64FinalOpcodeDataBase btcdAMD64FinalOpcodeData.size)
    (safe : DisjointRead b 320 btcdAMD64FinalOpcodeDataBase btcdAMD64FinalOpcodeData.size)
    (write : UserSpan p.writable b 320) (read : UserSpan p.readable b 320)
    (lo : r 46 = 0) (hi : r 47 = 0) (stack : r 4 = b + 296) (version : r 0 = 0) (some : r 1 ≠ 0)
    (guard : UserSpan p.readable (r 14 + 16) 8)
    (room : (readLE m (r 14 + 16) 8).toNat < (b + 176).toNat) :
    CheckedArrives p ⟨btcdAMD64FinalOpcodeDataBase, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64NextBase ∧ t.regs 4 = b + 40 ∧ t.regs 5 = b + 288 ∧ t.regs 14 = r 14 ∧
      t.fsBase = fs ∧ t.regs 46 = 0 ∧ t.regs 47 = 0 ∧ t.regs 0 = b + 168 ∧
      t.mem = linked (initialized m b r) b 0 0 0) := by
  obtain ⟨user, ⟨_, rs, f₁, _, tls⟩, one, rfl, top, base, g, low, high, seg, ver, left, right,
    ptr, len, cap, rfl⟩ := start (f := f) (fs := fs) mapped ex safe write stack version some
      guard room
  dsimp only at top base g low high seg ver left right ptr len cap
  subst tls
  have first := (Framed.write (by decide) (Framed.write (by decide) (fun _ _ _ => rfl)) :
    Framed m (saved m b r) b 320).mapped safe mapped
  obtain ⟨_, ⟨_, _, f₂, _, tls⟩, two, rfl, rfl, seg, rfl⟩ :=
    clear (f := f₁) (fs := fs) first ex safe write top (low.trans lo) (high.trans hi)
  dsimp only at seg
  subst tls
  have next := (cleared_framed (saved m b r) b).mapped safe first
  obtain ⟨_, ⟨_, _, f₃, _, tls⟩, three, rfl, rfl, seg, rfl⟩ :=
    fillFields (r := put rs 8 (b + 80)) (f := f₂) (fs := fs) next ex safe write top ver left right
  dsimp only at seg
  subst tls
  change CheckedTrace p _ ⟨_, put rs 8 (b + 80), f₃, fill (cleared (saved m b r) (b + 56)) (b + 56)
    (rs 3) (rs 1) (rs 7), fs⟩ at three
  rw [ptr, len, cap] at three
  have last := (fill_framed _ b (r 3) (r 1) (r 7)).mapped safe next
  obtain ⟨_, ⟨_, regs, f₄, _, tls⟩, four, rfl, top', base', g', seg, low', high', tok, cx, dx, bx,
    rfl⟩ := copy (r := put rs 8 (b + 80)) (f := f₃) (fs := fs) last ex safe write read top rfl
  dsimp only at top' base' g' seg low' high' tok cx dx bx
  subst tls
  have ready := (initialized_framed m b r).mapped safe mapped
  obtain ⟨_, t, five, pc, rg, seg, mem⟩ :=
    callNext (f := f₄) (fs := fs) ready ex safe write top'
  refine ⟨user, t, one.trans (two.trans (three.trans (four.trans five))), pc, ?_⟩
  rw [rg, mem, cx, dx, bx]
  exact ⟨rfl, base'.trans base, g'.trans g, seg, low'.trans (low.trans lo),
    high'.trans (high.trans hi), tok, rfl⟩

end BtcLean.Impl.ISA.X86.FinalData
