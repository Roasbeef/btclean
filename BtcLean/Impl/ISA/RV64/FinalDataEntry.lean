import BtcLean.Impl.ISA.RV64.FinalDataAccess
import BtcLean.Impl.ISA.RV64.FrameRun
import BtcLean.Impl.ISA.RV64.ParseEntry

/-!
  # btcd's finalOpcodeData sets up its tokenizer on RV64

  finalOpcodeData returns the data of the last push of a script. It parses the
  script with ScriptTokenizer.Next. All offsets here start at the lowest byte
  that the function or Next writes. The return address is at offset 104.

  Checked claims:
  * For a script that is not empty, the function calls Next on a new tokenizer.
  * The words for the last data slice are zero.
  * All stores stay inside the stack area of the function, and the function keeps the
    return address that its caller saved.
-/

namespace BtcLean.Impl.ISA.RV64.FinalData

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.Parse (cleared copied fill)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed Fresh)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {r : Nat → Word} {m heap : Memory} {b : Word}

private theorem resume {addr : Word} {post : State → Prop}
    (mapped : Mapped btcdRV64FinalOpcodeDataBase btcdRV64FinalOpcodeData m)
    (safe : DisjointRead b 376 btcdRV64FinalOpcodeDataBase btcdRV64FinalOpcodeData.size)
    (frame : Framed m heap b 376)
    (run : Mapped btcdRV64FinalOpcodeDataBase btcdRV64FinalOpcodeData heap →
      Framed m heap b 376 → CheckedArrives p ⟨addr, r, heap⟩ post) :
    CheckedArrives p ⟨addr, r, heap⟩ post :=
  run (frame.mapped safe mapped) frame

local macro "spill " mapped:ident safe:ident write:ident aligned:ident : tactic =>
  `(tactic|
    (refine ⟨Spend.rvSlot $write $aligned (by decide) (by decide) (by decide), ?_⟩
     apply resume $mapped $safe
     · exact Framed.write (by decide) (by assumption)
     intro live written
     rv_block live))

/-- The function saves the return address and the script pointer. -/
def saved (m : Memory) (b : Word) (r : Nat → Word) : Memory :=
  storeLE 8 (storeLE 8 m (b + 104) (r 1)) (b + 368) (r 11)

/-- For version zero and a script that is not empty, the function reaches the
setup of its tokenizer. -/
theorem start (mapped : Mapped btcdRV64FinalOpcodeDataBase btcdRV64FinalOpcodeData m)
    (ex : TextAccess p btcdRV64FinalOpcodeDataBase btcdRV64FinalOpcodeData.size)
    (safe : DisjointRead b 376 btcdRV64FinalOpcodeDataBase btcdRV64FinalOpcodeData.size)
    (write : Span p.writable b 376) (aligned : b.toNat % 8 = 0)
    (stack : r 2 = b + 352) (version : r 10 = 0) (some' : r 12 ≠ 0)
    (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (b + 232).toNat) :
    CheckedArrives p ⟨btcdRV64FinalOpcodeDataBase, r, m⟩ (fun t =>
      t.pc = btcdRV64FinalOpcodeDataBase + 138 ∧ t.regs 2 = b + 104 ∧
      t.regs 5 = 0 ∧ t.regs 6 = 0 ∧ t.regs 10 = 0 ∧ t.regs 11 = r 11 ∧
      t.regs 12 = r 12 ∧ t.regs 13 = r 13 ∧ t.regs 27 = r 27 ∧ t.mem = saved m b r) := by
  rv_block mapped
  refine ⟨guard, ?_⟩
  simp only [stack, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  rw [ite_eq_left (by exact decide_eq_true room)]
  rv_block mapped
  simp only [stack, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  have initial : Framed m m b 376 := fun _ _ _ => rfl
  spill mapped safe write aligned
  simp only [stack, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  spill mapped safe write aligned
  simp only [BitVec.reduceAdd, store64_twice]
  spill mapped safe write aligned
  rename_i image full
  rw [ite_eq_right (by simpa using some')]
  rv_block image
  rw [version, ite_eq_right (by decide)]
  rv_block image 138
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, version, rfl, rfl, rfl, rfl, rfl⟩

private theorem clear (mapped : Mapped btcdRV64FinalOpcodeDataBase btcdRV64FinalOpcodeData m)
    (ex : TextAccess p btcdRV64FinalOpcodeDataBase btcdRV64FinalOpcodeData.size)
    (safe : DisjointRead b 376 btcdRV64FinalOpcodeDataBase btcdRV64FinalOpcodeData.size)
    (write : Span p.writable b 376) (aligned : b.toNat % 8 = 0) (stack : r 2 = b + 104) :
    CheckedArrives p ⟨btcdRV64FinalOpcodeDataBase + 138, r, m⟩ (fun t =>
      t.pc = btcdRV64FinalOpcodeDataBase + 186 ∧ t.regs = put r 7 (b + 144) ∧
      t.mem = cleared m (b + 120)) := by
  have initial : Framed m m b 376 := fun _ _ _ => rfl
  rv_block mapped
  iterate 10
    simp (config := { failIfUnchanged := false }) only
      [stack, BitVec.add_assoc, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat, store64]
    spill mapped safe write aligned
  simp only [BitVec.reduceAdd, BitVec.ofNat_eq_ofNat, store64]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  refine ⟨_, .refl, rfl, rfl, ?_⟩
  simp only [cleared, List.foldl_cons, List.foldl_nil, BitVec.add_assoc, BitVec.reduceAdd,
    BitVec.ofNat_eq_ofNat]

private theorem fillFields
    (mapped : Mapped btcdRV64FinalOpcodeDataBase btcdRV64FinalOpcodeData m)
    (ex : TextAccess p btcdRV64FinalOpcodeDataBase btcdRV64FinalOpcodeData.size)
    (safe : DisjointRead b 376 btcdRV64FinalOpcodeDataBase btcdRV64FinalOpcodeData.size)
    (write : Span p.writable b 376) (aligned : b.toNat % 8 = 0)
    (stack : r 2 = b + 104) (version : r 10 = 0) (left : r 5 = 0) (right : r 6 = 0) :
    CheckedArrives p ⟨btcdRV64FinalOpcodeDataBase + 186, r, m⟩ (fun t =>
      t.pc = btcdRV64FinalOpcodeDataBase + 204 ∧ t.regs = put r 5 (-1) ∧
      t.mem = fill m (b + 120) (r 11) (r 12) (r 13)) := by
  have initial : Framed m m b 376 := fun _ _ _ => rfl
  rv_block mapped
  simp only [stack, version, BitVec.add_assoc, BitVec.reduceAdd]
  have slot : (b + 168#64).toNat % 8 = 0 := (Spend.rvSlot (off := 168) (n := 8) write aligned
    (by decide) (by decide) (by decide)).1
  refine ⟨⟨by omega, write.field 168 2 (by decide)⟩, ?_⟩
  apply resume mapped safe
  · exact Framed.write (by decide) initial
  intro image written
  rv_block image
  iterate 5
    simp only [stack, left, right, store64, BitVec.add_assoc, BitVec.reduceAdd]
    spill mapped safe write aligned
  simp only [stack, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  refine ⟨_, .refl, rfl, rfl, ?_⟩
  simp only [fill, BitVec.add_assoc, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat]

/-- The function stores the words for the last data slice. -/
def linked (m : Memory) (b ptr len cap : Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 m (b + 136) cap) (b + 128) len) (b + 320) ptr

/-- The function keeps the last data slice in its frame and calls Next. -/
theorem callNext (mapped : Mapped btcdRV64FinalOpcodeDataBase btcdRV64FinalOpcodeData m)
    (ex : TextAccess p btcdRV64FinalOpcodeDataBase btcdRV64FinalOpcodeData.size)
    (safe : DisjointRead b 376 btcdRV64FinalOpcodeDataBase btcdRV64FinalOpcodeData.size)
    (write : Span p.writable b 376) (aligned : b.toNat % 8 = 0) (stack : r 2 = b + 104) :
    CheckedArrives p ⟨btcdRV64FinalOpcodeDataBase + 330, r, m⟩ (fun t =>
      t.pc = btcdRV64NextBase ∧ t.regs = put r 1 (btcdRV64FinalOpcodeDataBase + 340) ∧
      t.mem = linked m b (r 7) (r 6) (r 5)) := by
  have initial : Framed m m b 376 := fun _ _ _ => rfl
  rv_block mapped
  iterate 3
    simp only [stack, store64, BitVec.add_assoc, BitVec.reduceAdd]
    spill mapped safe write aligned
  exact ⟨_, .refl, rfl, rfl, rfl⟩

set_option maxHeartbeats 1500000 in
-- The copy has eleven intervening writes between the original and final heap.
private theorem copy (mapped : Mapped btcdRV64FinalOpcodeDataBase btcdRV64FinalOpcodeData m)
    (ex : TextAccess p btcdRV64FinalOpcodeDataBase btcdRV64FinalOpcodeData.size)
    (safe : DisjointRead b 376 btcdRV64FinalOpcodeDataBase btcdRV64FinalOpcodeData.size)
    (write : Span p.writable b 376) (aligned : b.toNat % 8 = 0)
    (read : Span p.readable b 376) (stack : r 2 = b + 104) (src : r 7 = b + 144) :
    CheckedArrives p ⟨btcdRV64FinalOpcodeDataBase + 204, r, m⟩ (fun t =>
      t.pc = btcdRV64FinalOpcodeDataBase + 330 ∧ t.regs 2 = b + 104 ∧ t.regs 27 = r 27 ∧
      t.regs 10 = b + 232 ∧ t.regs 5 = 0 ∧ t.regs 6 = 0 ∧ t.regs 7 = 0 ∧
      t.mem = copied m (b + 120)) := by
  have initial : Framed m m b 376 := fun _ _ _ => rfl
  rv_block mapped
  iterate 10
    simp (disch := decide) only [stack, src, store64, BitVec.add_assoc, BitVec.reduceAdd,
      BitVec.ofNat_eq_ofNat, DisjointRead.read_field]
    refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
    spill mapped safe write aligned
  simp (disch := decide) only [src, store64, BitVec.add_assoc, BitVec.reduceAdd,
    BitVec.ofNat_eq_ofNat, DisjointRead.read_field]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  apply resume mapped safe
  · exact Framed.write (by decide) (by assumption)
  intro final written
  rv_block final 330
  refine ⟨_, .refl, rfl, stack, rfl, rfl, rfl, rfl, rfl, ?_⟩
  simp only [copied, List.foldl_cons, List.foldl_nil, BitVec.add_assoc, BitVec.reduceAdd,
    BitVec.ofNat_eq_ofNat]

/-- The memory when Next gets the new tokenizer. -/
def initialized (m : Memory) (b : Word) (r : Nat → Word) : Memory :=
  copied (fill (cleared (saved m b r) (b + 120)) (b + 120) (r 11) (r 12) (r 13)) (b + 120)

set_option maxHeartbeats 600000 in
-- Check all the local stores.
/-- All stores of the setup stay in the stack area. -/
theorem initialized_framed (m : Memory) (b : Word) (r : Nat → Word) :
    Framed m (initialized m b r) b 376 := by
  unfold initialized copied fill cleared saved
  simp only [List.foldl_cons, List.foldl_nil, BitVec.add_assoc, BitVec.reduceAdd,
    BitVec.ofNat_eq_ofNat]
  iterate 31
    apply Framed.write
    · decide
  exact fun _ _ _ => rfl

/-- The stores before a call of Next stay in the stack area. -/
theorem linked_framed (m : Memory) (b ptr len cap : Word) :
    Framed m (linked m b ptr len cap) b 376 := by
  unfold linked
  iterate 3
    apply Framed.write
    · decide
  exact fun _ _ _ => rfl

set_option maxHeartbeats 1200000 in
-- Both words lie outside both tokenizer copies.
/-- The return address of the function and the word at the stack pointer of its caller
survive the setup. -/
theorem links (m : Memory) (b : Word) (r : Nat → Word) :
    readLE (initialized m b r) (b + 104) 8 = r 1 ∧
    readLE (initialized m b r) (b + 352) 8 = readLE m (b + 352) 8 := by
  unfold initialized copied fill cleared saved
  simp (disch := decide) only [List.foldl_cons, List.foldl_nil, BitVec.add_assoc,
    BitVec.reduceAdd, BitVec.ofNat_eq_ofNat, DisjointRead.read_field, Scan.read_eight, true_and]

/-- The receiver of Next is a new tokenizer for the script. -/
theorem receiver (m : Memory) (b : Word) (r : Nat → Word) :
    Fresh (initialized m b r) (b + 232) (r 11) (r 12) (r 13) := by
  have fresh := Parse.fresh_copied (saved m b r) (b + 120) (r 11) (r 12) (r 13)
  rwa [BitVec.add_assoc] at fresh

private theorem cleared_framed (m : Memory) (b : Word) :
    Framed m (cleared m (b + 120)) b 376 := by
  unfold cleared
  simp only [List.foldl_cons, List.foldl_nil, BitVec.add_assoc, BitVec.reduceAdd,
    BitVec.ofNat_eq_ofNat]
  iterate 11
    apply Framed.write
    · decide
  exact fun _ _ _ => rfl

private theorem fill_framed (m : Memory) (b data len cap : Word) :
    Framed m (fill m (b + 120) data len cap) b 376 := by
  unfold fill
  simp only [BitVec.add_assoc, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat]
  iterate 7
    apply Framed.write
    · decide
  exact fun _ _ _ => rfl

/-- finalOpcodeData calls Next for the first time. -/
theorem firstNext (mapped : Mapped btcdRV64FinalOpcodeDataBase btcdRV64FinalOpcodeData m)
    (ex : TextAccess p btcdRV64FinalOpcodeDataBase btcdRV64FinalOpcodeData.size)
    (safe : DisjointRead b 376 btcdRV64FinalOpcodeDataBase btcdRV64FinalOpcodeData.size)
    (write : Span p.writable b 376) (read : Span p.readable b 376) (aligned : b.toNat % 8 = 0)
    (stack : r 2 = b + 352) (version : r 10 = 0) (some' : r 12 ≠ 0)
    (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (b + 232).toNat) :
    CheckedArrives p ⟨btcdRV64FinalOpcodeDataBase, r, m⟩ (fun t =>
      t.pc = btcdRV64NextBase ∧ t.regs 1 = btcdRV64FinalOpcodeDataBase + 340 ∧
      t.regs 2 = b + 104 ∧ t.regs 27 = r 27 ∧ t.regs 10 = b + 232 ∧
      t.mem = linked (initialized m b r) b 0 0 0) := by
  obtain ⟨⟨_, rs, _⟩, one, rfl, top, left, right, ver, ptr, len, cap, g, rfl⟩ :=
    start mapped ex safe write aligned stack version some' guard room
  dsimp only at top left right ver ptr len cap g
  have first := (Framed.write (by decide) (Framed.write (by decide) (fun _ _ _ => rfl)) :
    Framed m (saved m b r) b 376).mapped safe mapped
  obtain ⟨⟨_, _, _⟩, two, rfl, rfl, rfl⟩ := clear first ex safe write aligned top
  have next := (cleared_framed (saved m b r) b).mapped safe first
  obtain ⟨⟨_, _, _⟩, three, rfl, rfl, rfl⟩ :=
    fillFields (r := put rs 7 (b + 144)) next ex safe write aligned top ver left right
  have last := (fill_framed _ b (rs 11) (rs 12) (rs 13)).mapped safe next
  obtain ⟨⟨_, regs, _⟩, four, rfl, top', g', tok, t0, t1, t2, rfl⟩ :=
    copy (r := put (put rs 7 (b + 144)) 5 (-1)) last ex safe write aligned read top rfl
  dsimp only at top' g' tok t0 t1 t2
  have ready := (initialized_framed m b r).mapped safe mapped
  unfold initialized at ready
  rw [← ptr, ← len, ← cap] at ready
  obtain ⟨t, five, pc, rg, mem⟩ := callNext ready ex safe write aligned top'
  refine ⟨t, one.trans (two.trans (three.trans (four.trans five))), pc, ?_⟩
  rw [rg, mem, t0, t1, t2]
  refine ⟨rfl, top', g'.trans g, tok, ?_⟩
  rw [initialized, ← ptr, ← len, ← cap]

end BtcLean.Impl.ISA.RV64.FinalData
