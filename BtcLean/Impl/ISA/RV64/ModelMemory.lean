import BtcLean.Impl.ISA.RV64.GoRuntimeHash
import BtcLean.Impl.ISA.RV64.ModelBased
import BtcLean.Impl.ISA.RV64.ModelScene
import BtcLean.Impl.ISA.Spend.BodyWitness
import BtcLean.Impl.ISA.Spend.WitnessSize

/-!
  # One example memory for btcd's script loop on RV64

  The memory holds the linked code and constants, one transaction, two scripts
  and a witness. A bump allocator owns the arena above them. The stack of the
  goroutine lies above the arena.

  Checked claims:
  * Every pinned symbol is loaded, and no symbol overlaps the records of the
    allocator.
  * The opcode tables hold their linked values.
  * Outside the witness, the memory has the transaction of the fixture.
-/

namespace BtcLean.Impl.ISA.RV64.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)
open BtcLean.Impl.ISA.RV64.Runtime (Usable library hashing_performs)
open BtcLean.Impl.ISA.Spend.TxFixture (Loader Slice)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word LiveTables RecordsMapped)

/-- The bump allocator. Its records lie behind the images, and its arena lies
between the transaction and the stack. -/
def arena : GoBump writerAssert where
  first := btcdRV64WriterAssertBase
  last := btcdRV64TaprootWriterAssertBase
  slot := 0xfe0000
  cache := 0xfe0010
  table := 0xfe0030
  low := 0x4000000
  size := 7 * 2 ^ 49 - 2 ^ 23
  gap := 0x1000
  floor := 2 ^ 55
  marks := True
  cells := rfl
  aligned := by decide
  order := by decide
  stop := by decide

/-- All memory but address zero can be read. The arena and all memory above it can be
written, and the images can run. -/
def permissions : Permissions where
  readable x := x ≠ 0
  writable x := 0x4000000 ≤ x.toNat
  executable x := x.toNat < 0x400000
  protectedCode _ run write := by omega

/-- The program can read every address above zero. -/
theorem readable_pos {x : Word} (pos : 0 < x.toNat) : permissions.readable x := fun zero => by
  rw [zero] at pos
  exact absurd pos (by decide)

/-- The program can read the arena and all memory above it. -/
theorem readable_high {x : Word} (high : 0x4000000 ≤ x.toNat) : permissions.readable x :=
  readable_pos (Nat.lt_of_lt_of_le (by decide) high)

/-- The runtime can use the arena. -/
theorem usable : Usable permissions arena := by
  refine ⟨fun x mine => readable_pos ?_, fun _ low _ => ⟨readable_high low, low⟩,
    fun x mine => ?_⟩
  · have one : 0 < arena.first.toNat ∧ 0 < arena.last.toNat ∧ 0 < arena.slot.toNat ∧
      0 < arena.cache.toNat ∧ 0 < arena.table.toNat := by decide
    unfold GoBump.Record at mine
    omega
  change ¬0x4000000 ≤ x.toNat
  have order := arena.order
  have cell : arena.table.toNat + 32 ≤ 0x4000000 := by decide
  unfold GoBump.Record at mine
  omega

/-- The library of the model. The hash functions give the digests of the specification. -/
noncomputable abbrev goLibrary : Library :=
  library (hashing permissions arena.strict) permissions arena

/-- The hash functions of the library meet their contracts. -/
theorem performs : Performs (hashing permissions arena.strict) permissions arena.strict :=
  hashing_performs usable

/-- The transaction, the scripts and the witness fit in the memory. -/
structure Scene.Fits (c : Scene) : Prop where
  /-- The transaction is short. -/
  bounds : Spend.TxLimits c.body
  /-- The input belongs to the transaction. -/
  selected : c.body.inputs.val[c.index]? = some c.input
  /-- The input script is within the consensus limit. -/
  sig : c.sig.length ≤ 10000
  /-- The output script is within the consensus limit. -/
  pk : c.pk.length ≤ 10000
  /-- The witness is not larger than a block. -/
  witness : Spend.WitnessFits c.items

/-- The table has room for the items of the witness. -/
theorem Scene.Fits.items {c : Scene} (l : c.Fits) : c.items.length ≤ 4000000 := l.witness.count

/-- The pool has room for their bytes. -/
theorem Scene.Fits.size {c : Scene} (l : c.Fits) : c.items.flatten.length ≤ 4000000 :=
  l.witness.flatten

variable {P : Word → Prop} {c : Scene} {m : Memory} {n k : Nat} {a b x : Word} {seg : Segment}
  {t : Word × Array (BitVec 8)}

/-- An interval of addresses. -/
theorem interval (fits : a.toNat + n ≤ 2 ^ 64)
    (all : ∀ x : Word, a.toNat ≤ x.toNat → x.toNat < a.toNat + n → P x) : Span P a n := by
  refine ⟨fits, fun i hi => all _ ?_ ?_⟩ <;>
    · rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega

/-- A range that starts above address zero can be read. -/
theorem readable_from (pos : 0 < a.toNat) (fits : a.toNat + n ≤ 2 ^ 64) :
    Span permissions.readable a n :=
  interval fits fun _ lo _ => readable_pos (Nat.lt_of_lt_of_le pos lo)

/-- What the program reads and never writes: the memory below the arena without address
zero and the records of the allocator, the two fields behind the lock of the signature
cache, the stack bound of the goroutine, and the witness. -/
def given (x : Word) : Prop :=
  (0 < x.toNat ∧ x.toNat < 0x4000000) ∧ ¬arena.Record x ∨
    0x70000000001000 ≤ x.toNat ∧ x.toNat < 0x70000000001010 ∨
      0x7ffffffffffff8 ≤ x.toNat ∧ x.toNat < 0x80000000000000 ∨
        0xe0000000000000 ≤ x.toNat

/-- The program can read its inputs. -/
theorem given_readable (h : given x) : permissions.readable x :=
  readable_pos (by unfold given at h; omega)

/-- The records lie in a gap between the images and in a gap behind them. -/
theorem records (h : arena.Record x) : 0xa61bf0 ≤ x.toNat ∧ x.toNat < 0xa61bf8 ∨
    0xa61fd0 ≤ x.toNat ∧ x.toNat < 0xa61fd8 ∨ 0xfe0000 ≤ x.toNat ∧ x.toNat < 0xfe0050 := by
  have one : arena.first.toNat = 0xa61bf0 := by decide
  have two : arena.last.toNat = 0xa61fd0 := by decide
  have three : arena.slot.toNat = 0xfe0000 := by decide
  have four : arena.cache.toNat = 0xfe0010 := by decide
  have five : arena.table.toNat = 0xfe0030 := by decide
  unfold GoBump.Record at h
  omega

/-- A range below the arena that misses address zero and the records. -/
def Low (a : Word) (n : Nat) : Prop :=
  (0 < a.toNat ∧ a.toNat + n ≤ 0xa61bf0) ∨ (0xa61bf8 ≤ a.toNat ∧ a.toNat + n ≤ 0xa61fd0) ∨
    (0xa61fd8 ≤ a.toNat ∧ a.toNat + n ≤ 0xfe0000) ∨
      (0xfe0050 ≤ a.toNat ∧ a.toNat + n ≤ 0x4000000)

/-- It is an input. -/
theorem Low.held (low : Low a n) : Span given a n := by
  unfold Low at low
  refine interval (by omega) fun x lo hi => .inl ⟨by omega, fun mine => ?_⟩
  have := records mine
  omega

/-- The images lie outside the records. -/
theorem symbol_low (mem : t ∈ code ++ data) : Low t.1 t.2.size := by
  have all : (code ++ data).all (fun t => decide (
      (0 < t.1.toNat ∧ t.1.toNat + t.2.size ≤ 0xa61bf0) ∨
        (0xa61bf8 ≤ t.1.toNat ∧ t.1.toNat + t.2.size ≤ 0xa61fd0) ∨ (0xa61fd8 ≤ t.1.toNat ∧
          t.1.toNat + t.2.size ≤ 0xfe0000) ∨ (0xfe0050 ≤ t.1.toNat ∧
            t.1.toNat + t.2.size ≤ 0x4000000))) = true := by decide +kernel
  have one := List.all_eq_true.mp all t mem
  rw [decide_eq_true_eq] at one
  exact one

/-- The fields behind the lock of the signature cache follow the gap. -/
theorem fields_at : (Scene.keeper + 24).toNat = 0x70000000001000 := by decide

/-- The stack bound of the goroutine ends where the stack starts. -/
theorem thread_at : (thread + 16).toNat = 0x7ffffffffffff8 := by decide

/-- It is an input. -/
theorem guard_held : Span given (thread + 16) 8 :=
  interval (by decide) fun x lo hi => .inr (.inr (.inl (by rw [thread_at] at lo hi; omega)))

/-- The parts of the witness do not overlap. -/
private theorem ordered (l : c.Fits) : Segment.ordered 0x4040 c.witness = true := by
  have := l.items
  have := l.size
  have total := c.sums_length
  obtain ⟨many, long⟩ := c.known_small
  simp only [Scene.witness, Segment.ordered, Spend.TxFixture.slots, Spend.TxFixture.pool,
    Segment.image, List.size_toArray, List.length_map, total, Scene.table, Scene.cache, fields_at,
    thread_at, Segment.field, Scene.purse, Scene.store, Scene.ledger, Scene.scripts,
    Bool.and_eq_true, decide_eq_true_eq,
    BitVec.reduceToNat]
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    trivial⟩

/-- The bytes of the witness. -/
theorem witness_at (l : c.Fits) (mem : seg ∈ c.witness) (j : Nat) (lt : j < seg.size) :
    c.start (seg.start + word j) = seg.byte j :=
  Segment.installedWith (ordered l) mem j lt

/-- The witness changes only one slice below the stack and two fields of the signature
cache. -/
theorem start_plain (l : c.Fits) (low : x.toNat < 0x70000000001000) (away : ¬Slice x.toNat) :
    c.start x = c.plain x := by
  refine Segment.outsideWith fun part mem => ?_
  have := x.isLt
  unfold Slice at away
  simp only [Scene.witness, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change 24 ≤ (x - 0x4040).toNat
    rw [BitVec.toNat_sub, show (0x4040 : Word).toNat = 0x4040 from rfl]
    omega
  · change 16 ≤ (x - (Scene.keeper + 24)).toNat
    rw [BitVec.toNat_sub, fields_at]
    omega
  · change 8 ≤ (x - (thread + 16)).toNat
    rw [BitVec.toNat_sub, thread_at]
    omega
  · have := l.items
    change 8 * (3 * c.items.length) ≤ (x - Scene.table).toNat
    rw [BitVec.toNat_sub, show Scene.table.toNat = 0xe0000000000000 from rfl]
    omega
  · have total : (c.sums.map UInt8.toBitVec).toArray.size = 256 := by
      rw [List.size_toArray, List.length_map, c.sums_length]
    change (c.sums.map UInt8.toBitVec).toArray.size ≤ (x - Scene.cache).toNat
    rw [total, BitVec.toNat_sub, show Scene.cache.toNat = 0xe0000010000000 from rfl]
    omega
  · change 8 * 8 ≤ (x - Scene.purse).toNat
    rw [BitVec.toNat_sub, show Scene.purse.toNat = 0xe0000010008000 from rfl]
    omega
  · have := l.size
    change (c.items.flatten.map UInt8.toBitVec).toArray.size ≤ (x - Scene.store).toNat
    rw [List.size_toArray, List.length_map, BitVec.toNat_sub,
      show Scene.store.toNat = 0xe0000010010000 from rfl]
    omega
  · have := c.known_small.1
    change 8 * (5 + 4 * c.known.length) ≤ (x - Scene.ledger).toNat
    rw [BitVec.toNat_sub, show Scene.ledger.toNat = 0xf0000000000000 from rfl]
    omega
  have := c.known_small.2
  change ((Scene.locks c.known).flatten.map UInt8.toBitVec).toArray.size ≤
    (x - Scene.scripts).toNat
  rw [List.size_toArray, List.length_map, BitVec.toNat_sub,
    show Scene.scripts.toNat = 0xf0000001000000 from rfl]
  omega

/-- The memory without the witness holds the transaction and the scripts. -/
theorem loader (l : c.Fits) :
    Loader c.plain c.body c.index c.input c.sig c.pk segments where
  bounds := l.bounds
  selected := l.selected
  script := rfl
  sigSmall := l.sig
  pkSmall := l.pk
  images := fits
  kept x h := by
    unfold Spend.TxFixture.Region at h
    exact ite_eq_left (by omega)

/-- The bytes of each segment. -/
theorem loaded (l : c.Fits) (mem : seg ∈ segments) (j : Nat) (lt : j < seg.size) :
    c.start (seg.start + word j) = seg.byte j := by
  have bound := (Spend.TxFixture.before fits).2.2 seg mem
  have top : seg.start.toNat + seg.size ≤ 0x1000000 := bound.2
  have low : (seg.start + word j).toNat = seg.start.toNat + j := by
    rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [start_plain l (by omega) (by unfold Slice; omega), Scene.plain, ite_eq_left (by omega)]
  exact Segment.installedWith (loader l).front
    (List.mem_append_right _ (List.mem_append_left _ mem)) j lt

/-- Eight bytes in memory make a word. -/
theorem word_of {v : Word}
    (bytes : ∀ j : Nat, j < 8 → m (a + word j) = (v >>> (8 * j)).truncate 8) :
    readLE m a 8 = v := by
  have same : Btcd.RiscV.store64 m a v = m := by
    funext x
    unfold Btcd.RiscV.store64 Btcd.RiscV.storeLE
    dsimp only
    split
    · rename_i fit
      have h := bytes _ fit
      rw [word, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm,
        BitVec.sub_add_cancel] at h
      exact h.symm
    rfl
  exact same ▸ Btcd.RiscV.readLE_store64 m a v

/-- The example memory holds the images. -/
theorem Scene.Fits.based (l : c.Fits) : Based c.start :=
  ⟨fun _ mem => loaded l mem, word_of (witness_at l (.tail _ (.tail _ (.head _))))⟩

/-- The bounds of a scene are enough for each fact on the images. -/
instance : Coe c.Fits (Based c.start) := ⟨Scene.Fits.based⟩

/-- The value of each filled word. -/
theorem word_loaded (h : Based m) {v : Word} (mem : Segment.field a v ∈ segments) :
    readLE m a 8 = v := word_of (h.loaded _ mem)

/-- The byte that the hash functions set lies in the free part of the stack. -/
theorem guard_mark : arena.strict.Marked permissions thread Scene.limit.toNat :=
  ⟨by decide, readable_high (by decide), (by decide : 0x4000000 ≤ (thread + 216).toNat), trivial⟩

/-- The arena and the gap behind it are empty. -/
theorem high_zero (l : c.Fits) (high : 0x4000000 ≤ x.toNat) (low : x.toNat < 0x70000000001000) :
    c.start x = 0 := by
  rw [start_plain l low (by unfold Slice; omega), Scene.plain, ite_eq_right (by omega)]

/-- Linked code. -/
theorem linked (h : Based m) (mem : t ∈ code) : Linked permissions given m t := by
  obtain ⟨even, -, low⟩ := code_low t mem
  have all := symbol_mem (List.mem_append_left data mem)
  refine ⟨⟨even, by omega, fun i hi => ?_⟩,
    (symbol_low (List.mem_append_left data mem)).held, h.loaded _ all⟩
  change (t.1 + BitVec.ofNat 64 i).toNat < 0x400000
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- Linked constants. -/
theorem constant (h : Based m) (mem : t ∈ data) : Constant permissions given m t := by
  have clean := (symbol_low (List.mem_append_right code mem)).held
  exact ⟨clean.mono fun _ => given_readable, clean,
    h.loaded _ (symbol_mem (List.mem_append_right _ mem))⟩

/-- The memory holds the opcode table. -/
theorem rows (h : Based m) : RecordsMapped btcdRV64OpcodesBase btcdRV64Opcodes m := by
  intro n hn j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have h := h.loaded (.table btcdRV64OpcodesBase btcdRV64Opcodes)
    (field_mem (.tail _ (.head _))) (n * 32 + j)
    (show n * 32 + j < btcdRV64Opcodes.size * 32 by omega)
  dsimp only [Segment.table] at h
  rwa [show (n * 32 + j) / 32 = n by omega, show (n * 32 + j) % 32 = j by omega] at h

/-- The opcode tables hold their linked values. -/
theorem tables (h : Based m) :
    LiveTables m btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase :=
  Tokenizer.live_rv64 (word_loaded h (field_mem (by simp [fields]))) (rows h)
    (h.loaded _ (symbol_mem (t := (btcdRV64SuccessBase, btcdRV64Success))
      (List.mem_append_right _ (by simp [data]))))

end BtcLean.Impl.ISA.RV64.Model
