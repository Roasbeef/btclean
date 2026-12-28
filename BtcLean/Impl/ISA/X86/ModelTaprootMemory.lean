import BtcLean.Impl.ISA.KeyFixture
import BtcLean.Impl.ISA.X86.ModelNative

/-!
  # A memory at the entry of NewEngine for a Taproot key spend on x86-64

  The memory with the witness of the signed input gets the five hashes of
  BIP341, the fetcher of spent outputs and the record of the output that the
  input spends. They lie above the stack, among the other parts of the witness.
  The caller passes the fetcher on the stack.

  Checked claims:
  - the linked program, the scripts and the transaction are still there;
  - so are the items of the witness;
  - the allocator and the frames of NewEngine leave all these bytes alone.
-/

namespace BtcLean.Impl.ISA.X86.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.Multisig (Seen)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.WitnessFixture (Room)
open BtcLean.Impl.ISA.X86.NewEngine

/-- The segments above the witness items, and the fetcher on the stack of the caller. -/
def coined (body : TxBody) (outs : List TxOut) (amount size : Word) : List Segment :=
  .field (old + 208) (KeyFixture.table ledge) :: .field (old + 216) (KeyFixture.record ledge) ::
    KeyFixture.parts ledge body outs Services.fetchAt amount 0x9000 size

/-- The first memory with the witness, the cached hashes and the fetcher. -/
def minted (body : TxBody) (i : Nat) (input : TxIn) (pk : List UInt8) (items : List (List UInt8))
    (outs : List TxOut) (amount : Word) : Memory :=
  Segment.loadWith (laden body i input pk items) (coined body outs amount (word pk.length))

/-- What the caller relies on: the bytes of the first example, and the area above the stack. -/
def lasts (x : Word) : Prop :=
  live x ∨ 0x7e0000000000 ≤ x.toNat ∧ x.toNat < 0x800000000000

variable {body : TxBody} {i n k : Nat} {input : TxIn} {pk : List UInt8} {a b x size : Word}
  {items : List (List UInt8)} {outs : List TxOut} {amount : Word} {m : Memory}

/-- The segments follow each other. -/
private theorem coined_ordered (r : Room ledge items) :
    Segment.ordered 0x7d00000000d0 (coined body outs amount size) = true := by
  have one : (old + 208).toNat = 0x7d00000000d0 := by decide
  have two : (old + 216).toNat = 0x7d00000000d8 := by decide
  have rest := KeyFixture.ordered (lower := 0x7d00000000e0) (body := body) (outs := outs)
    (method := Services.fetchAt) (amount := amount) (script := 0x9000) (size := size) r
    (by rw [show ledge.toNat = 0x7e0000000000 from rfl]; omega)
  simp only [coined, Segment.ordered, Segment.field, one, two, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨by omega, by omega, rest⟩

/-- The new segments change neither the memory below the caller's frame nor the witness. -/
theorem coined_outside (r : Room ledge items) (away : x.toNat < 0x7d00000000d0 ∨
      0x7d00000000e0 ≤ x.toNat ∧ x.toNat < 0x7e0008000060 ∨ 0x7e0008010000 ≤ x.toNat) :
    Segment.loadWith m (coined body outs amount size) x = m x := by
  refine Segment.outsideWith fun part mem => ?_
  have base : ledge.toNat = 0x7e0000000000 := rfl
  have := x.isLt
  rcases List.mem_cons.mp mem with rfl | mem
  · change 8 ≤ (x - (old + 208)).toNat
    rw [BitVec.toNat_sub, show (old + 208).toNat = 0x7d00000000d0 by decide]
    omega
  rcases List.mem_cons.mp mem with rfl | mem
  · change 8 ≤ (x - (old + 216)).toNat
    rw [BitVec.toNat_sub, show (old + 216).toNat = 0x7d00000000d8 by decide]
    omega
  exact KeyFixture.outside r (by omega) part mem

/-- The same for the first memory with the witness. -/
theorem minted_outside (r : Room ledge items) (away : x.toNat < 0x7d00000000d0 ∨
      0x7d00000000e0 ≤ x.toNat ∧ x.toNat < 0x7e0008000060 ∨ 0x7e0008010000 ≤ x.toNat) :
    minted body i input pk items outs amount x = (laden body i input pk items) x :=
  coined_outside r away

/-- Below the stack, only the slice of the witness differs from the first example. -/
theorem minted_low (r : Room ledge items) (few : x.toNat < 0x7d00000000d0)
    (away : x.toNat < 0x4040 ∨ 0x4058 ≤ x.toNat) :
    minted body i input pk items outs amount x = start body i input [] pk x :=
  (minted_outside r (.inl few)).trans (laden_same r (by omega) away)

/-- The stack bound of the goroutine is still there. -/
theorem minted_guard (r : Room ledge items) :
    readLE (minted body i input pk items outs amount) (thread + 16) 8 = stackLimit := by
  refine (Spend.TxRead.Spans.keep (P := fun x : Word => 0x79fffffffff8 ≤ x.toNat ∧
    x.toNat < 0x7a0000000000) (fun x h => minted_low r (by omega) (by omega))
      (interval (by decide) fun x lo hi => ?_)).trans start_guard
  rw [guard_at] at lo hi
  exact ⟨lo, hi⟩

/-- The linked program is still there. -/
theorem minted_rooted (r : Room ledge items) (h : Rooted x) :
    Stored x ∧ minted body i input pk items outs amount x = start body i input [] pk x := by
  have := h.1
  have := h.2.1
  exact ⟨.inl ⟨by omega, h.2.2⟩, minted_low r (by omega) (by omega)⟩

/-- The hashes, the fetcher and the spent output are there. -/
theorem coined_installed (r : Room ledge items) :
    KeyFixture.Installed ledge body outs Services.fetchAt amount 0x9000 size
      (Segment.loadWith m (coined body outs amount size)) :=
  fun _ mem j lt => Segment.installedWith (coined_ordered r) (.tail _ (.tail _ mem)) j lt

/-- The caller passes the fetcher on the stack. -/
theorem coined_fetcher (r : Room ledge items) :
    readLE (Segment.loadWith m (coined body outs amount size)) (old + 208) 8 =
        KeyFixture.table ledge ∧
      readLE (Segment.loadWith m (coined body outs amount size)) (old + 216) 8 =
        KeyFixture.record ledge :=
  ⟨Segment.readFieldWith (i := 0) (coined_ordered r) rfl,
    Segment.readFieldWith (i := 1) (coined_ordered r) rfl⟩

/-- The witness and the cached hashes lie outside the arguments of the caller for a fetcher. They
also miss the parts of a fetcher, behind the cached hashes or behind the items. -/
theorem witness_away (r : Room ledge items) {seg : Segment} {j : Nat}
    (mem : seg ∈ WitnessFixture.parts ledge body items) (lt : j < seg.size) :
    (seg.start + word j).toNat < 0x7d00000000d0 ∨
      0x7d00000000e0 ≤ (seg.start + word j).toNat ∧
        (seg.start + word j).toNat < 0x7e0008000060 ∨
      0x7e0008010000 ≤ (seg.start + word j).toNat ∧
        (seg.start + word j).toNat < 0x7f8000000000 := by
  have many := r.2.2.1
  have cache : (WitnessFixture.cache ledge).toNat = 0x7e0008000000 := by decide
  have store : (WitnessFixture.store ledge).toNat = 0x7e0008010000 := by decide
  have sums := WitnessFixture.sums_length (body := body)
  have high := r.2.2.2
  rw [show ledge.toNat = 0x7e0000000000 from rfl] at high
  have sum : (seg.start + word j).toNat = (seg.start.toNat + j) % 2 ^ 64 := by
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
    omega
  rw [sum]
  simp only [WitnessFixture.parts, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · change j < 24 at lt
    change (0x4040 + j) % _ < _ ∨ _
    omega
  · change j < 8 * (3 * items.length) at lt
    change (0x7e0000000000 + j) % _ < _ ∨ 0x7d00000000e0 ≤ (0x7e0000000000 + j) % _ ∧
      (0x7e0000000000 + j) % _ < _ ∨ _
    omega
  · change j < ((WitnessFixture.sums body).map UInt8.toBitVec).toArray.size at lt
    rw [List.size_toArray, List.length_map, sums] at lt
    change ((WitnessFixture.cache ledge).toNat + j) % _ < _ ∨
      0x7d00000000e0 ≤ ((WitnessFixture.cache ledge).toNat + j) % _ ∧
        ((WitnessFixture.cache ledge).toNat + j) % _ < _ ∨ _
    omega
  change j < (items.flatten.map UInt8.toBitVec).toArray.size at lt
  rw [List.size_toArray, List.length_map] at lt
  change _ ∨ _ ∨ _ ≤ ((WitnessFixture.store ledge).toNat + j) % _ ∧
    ((WitnessFixture.store ledge).toNat + j) % _ < _
  omega

/-- The items of the witness are still there. -/
theorem coined_witness (r : Room ledge items)
    (there : WitnessFixture.Installed ledge body items m) :
    WitnessFixture.Installed ledge body items
      (Segment.loadWith m (coined body outs amount size)) := fun seg mem j lt =>
  (coined_outside r ((witness_away r mem lt).imp_right (.imp_right And.left))).trans
    (there seg mem j lt)

/-- The first memory with the witness has these parts as well. -/
theorem minted_installed (r : Room ledge items) :
    KeyFixture.Installed ledge body outs Services.fetchAt amount 0x9000 (word pk.length)
      (minted body i input pk items outs amount) := coined_installed r

/-- There the caller passes the fetcher, too. -/
theorem minted_fetcher (r : Room ledge items) :
    readLE (minted body i input pk items outs amount) (old + 208) 8 = KeyFixture.table ledge ∧
      readLE (minted body i input pk items outs amount) (old + 216) 8 = KeyFixture.record ledge :=
  coined_fetcher r

/-- And the items of the witness are there. -/
theorem minted_witness (r : Room ledge items) :
    WitnessFixture.Installed ledge body items (minted body i input pk items outs amount) :=
  coined_witness r (WitnessFixture.installed r)

/-- The inputs of Execute last, and they lie outside the frame of NewEngine. -/
theorem stored_lasts (h : Stored x) : lasts x ∧ 296 ≤ (x - old).toNat := by
  rw [BitVec.toNat_sub, show old.toNat = 0x7d0000000000 from rfl]
  rcases h with ⟨low | bound, free⟩ | high
  · exact ⟨.inl (.inl ⟨low, free⟩), by omega⟩
  · exact ⟨.inl (.inr (.inl bound)), by omega⟩
  exact ⟨.inr high, by omega⟩

/-- The allocator never hands out a byte that the caller relies on. -/
theorem lasts_busy (h : lasts x) : Busy 0 x := by
  rcases h with h | h
  · exact busy_live h
  refine ⟨.inr (by omega), fun mine => ?_⟩
  have := records mine
  omega

/-- What the caller relies on misses the arena and the stack below its own frame. -/
theorem lasts_apart (alive : Span lasts a n) (away : DisjointRead old 296 a n)
    (low : 0x4000000 ≤ b.toNat) (high : b.toNat + k ≤ 0x7e0000000000)
    (gap : b.toNat + k ≤ 0x79fffffffff8 ∨ 0x7a0000000000 ≤ b.toNat := by decide) :
    DisjointRead b k a n := by
  intro j hj
  have off := away j hj
  rw [BitVec.toNat_sub, show old.toNat = 0x7d0000000000 from rfl] at off
  have byte : (a + BitVec.ofNat 64 j).toNat < 0x4000000 ∨
      0x79fffffffff8 ≤ (a + BitVec.ofNat 64 j).toNat ∧
        (a + BitVec.ofNat 64 j).toNat < 0x7a0000000000 ∨
      0x7e0000000000 ≤ (a + BitVec.ofNat 64 j).toNat := by
    rcases alive.2 j hj with (low | bound | high) | high
    · exact .inl low.1
    · exact .inr (.inl bound)
    · omega
    exact .inr (.inr high.1)
  rw [BitVec.toNat_sub]
  omega

/-- It misses all frames of NewEngine. -/
theorem lasts_clear : StackClearAt true lasts old := fun a n alive away =>
  ⟨⟨away, lasts_apart alive away (by decide) (by decide),
    lasts_apart alive away (by decide) (by decide)⟩,
    lasts_apart alive away (by decide) (by decide)⟩

end BtcLean.Impl.ISA.X86.Model
