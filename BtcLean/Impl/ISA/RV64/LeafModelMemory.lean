import BtcLean.Impl.ISA.RV64.LeafModelPath

/-!
  # The bytes of the script path example on RV64

  Checked claims:
  * No two parts of the example overlap, and all of them are in the memory.
  * The scene is still there.
  * The records of the allocator are valid, and the rest of the arena is free.
-/

namespace BtcLean.Impl.ISA.RV64.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)
open BtcLean.Impl.ISA.Spend.TxFixture (slots slotAt)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The spend fits in the memory. -/
structure Path.Fits (P : Path) : Prop where
  /-- The transaction, the scripts and the witness fit. -/
  scene : P.scene.Fits
  /-- The scene has the witness of the spend. -/
  items : P.scene.items = P.items
  /-- The witness has at most 1,000 items, and the last two are not for the stack. -/
  count : P.args.length + 2 ≤ 1000
  /-- The items are short enough for the stack. -/
  args : ∀ x ∈ P.args, x.length ≤ 520
  /-- The leaf script is short enough for the heap budget of the example. -/
  script : P.script.length ≤ 10000
  /-- The annex is short enough for the services of the signature check. -/
  annex : ∀ x ∈ P.annex, x.length ≤ 10000
  /-- The signature budget is a number of the engine. -/
  budget : P.budget < 2 ^ 31

variable {P : Path} {seg : Segment} {x a : Word} {k n : Nat}

/-- The parts have ascending addresses. -/
private theorem ordered (l : P.Fits) : Segment.ordered 0x4000000 P.parts = true := by
  have few := l.count
  have ins := l.scene.bounds.inputs
  have leaf : P.leaf.bytes.length = 32 := P.leaf.2
  simp only [Path.parts, Segment.ordered, slots, piece, Segment.image, List.size_toArray,
    List.length_map, leaf, Path.tap, Path.table, Segment.field, old, spot, word, Bool.and_eq_true,
    decide_eq_true_eq, BitVec.reduceToNat, BitVec.reduceAdd, Nat.reduceMul, Nat.reduceAdd]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> omega

/-- The parts lie in the arena, in free memory below the stack, or in the frame of the loop. -/
private theorem placed (l : P.Fits) (mem : seg ∈ P.parts) :
    0x4000000 ≤ seg.start.toNat ∧ seg.start.toNat + seg.size ≤ 0x400be40 ∨
      0x72000000000000 ≤ seg.start.toNat ∧ seg.start.toNat + seg.size ≤ 0x7f000000000000 ∨
        0xc0000000000000 ≤ seg.start.toNat ∧ seg.start.toNat + seg.size ≤ 0xc0000000000028 := by
  have few := l.count
  have ins := l.scene.bounds.inputs
  have leaf : P.leaf.bytes.length = 32 := P.leaf.2
  simp only [Path.parts, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [slots, piece, Segment.image, List.size_toArray, List.length_map, leaf, Path.tap,
      Path.table, Segment.field, old, spot, word, BitVec.reduceToNat, BitVec.reduceAdd,
      Nat.reduceMul, Nat.reduceAdd] <;> omega

/-- The bytes of each part. -/
theorem leaf_byte (l : P.Fits) (mem : seg ∈ P.parts) {j : Nat} (lt : j < seg.size) :
    P.memory (seg.start + word j) = seg.byte j := by
  have place := placed l mem
  have at_ : (seg.start + word j).toNat = seg.start.toNat + j := by
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
    omega
  rw [Path.memory, GoBump.settle_off fun mine => by have := records mine; omega]
  exact Segment.installedWith (ordered l) mem j lt

/-- The scene is still there. -/
theorem leaf_same (l : P.Fits) (h : given x) : P.memory x = P.scene.start x := by
  have place : (x.toNat < 0x4000000 ∨ 0x70000000001000 ≤ x.toNat ∧ x.toNat < 0x70000000001010 ∨
      0x7ffffffffffff8 ≤ x.toNat ∧ x.toNat < 0x80000000000000 ∨ 0xe0000000000000 ≤ x.toNat) ∧
        ¬arena.Record x := by
    rcases h with low | high
    · exact ⟨.inl low.1.2, low.2⟩
    refine ⟨.inr high, fun mine => ?_⟩
    have := records mine
    omega
  rw [Path.memory, GoBump.settle_off place.2]
  refine Segment.outsideWith fun seg mem => ?_
  have := placed l mem
  have := x.isLt
  rw [BitVec.toNat_sub]
  omega

/-- The words in use. -/
theorem leaf_used : arena.used P.memory = 6088 := by
  rw [GoBump.used, Path.memory, (arena.settle_read _ _).1]
  decide

/-- The rest of the arena is free. -/
theorem leaf_room : arena.strict.room P.memory = 8 * (7 * 2 ^ 49 - 2 ^ 23 - 6088) := by
  have valid : arena.Valid P.memory := GoBump.valid_settle
    (m := Segment.loadWith P.scene.start P.parts) (k := 6088) (by decide) fun _ _ => rfl
  rw [GoBump.strict_room valid]
  change 8 * (7 * 2 ^ 49 - 2 ^ 23 - arena.used P.memory) = _
  rw [leaf_used]

/-- A word of one of the tables. -/
theorem leaf_slot (l : P.Fits) {f : Nat → Word} (mem : slots a n f ∈ P.parts) (lt : k < n) :
    readLE P.memory (a + word (8 * k)) 8 = f k :=
  slotAt k lt fun _ lt _ => leaf_byte l mem lt

/-- A part of a word that has a place of its own. -/
theorem leaf_piece (l : P.Fits) {v : Word} (mem : piece a n v ∈ P.parts) (le : n ≤ 8) :
    readLE P.memory a n = v &&& BitVec.ofNat 64 (2 ^ (8 * n) - 1) :=
  Multisig.Scene.read_part le fun _ lt => leaf_byte l mem lt

/-- A word of the engine. -/
theorem leaf_word (l : P.Fits) (few : k < 55) :
    readLE P.memory (spot 0 + word (8 * k)) 8 = P.word k :=
  leaf_slot l (.head _) few

/-- A part of an engine word whose value is known. -/
theorem leaf_fixed (l : P.Fits) (v : Word) (o w : Nat) (r : Word) (at_ : P.word (o / 8) = v)
    (value : v >>> (8 * (o % 8)) &&& BitVec.ofNat 64 (2 ^ (8 * w) - 1) = r)
    (few : o + w ≤ 440) (one : o % 8 + w ≤ 8) :
    readLE P.memory (spot 0 + word o) w = r := by
  rw [← value, ← at_]
  refine Multisig.Scene.read_part (by omega) fun j lt => ?_
  rw [BitVec.add_assoc, word, ← BitVec.ofNat_add]
  refine (leaf_byte l (seg := slots (spot 0) 55 P.word) (.head _) (j := o + j)
    (show o + j < 8 * 55 by omega)).trans ?_
  change (P.word ((o + j) / 8) >>> (8 * ((o + j) % 8))).truncate 8 = _
  rw [show (o + j) / 8 = o / 8 by omega, show (o + j) % 8 = o % 8 + j by omega, Nat.mul_add,
    BitVec.shiftRight_add]

end BtcLean.Impl.ISA.RV64.Model
