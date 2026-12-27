import BtcLean.Impl.ISA.LoopProgram
import BtcLean.Impl.ISA.LoopProgramArea
import BtcLean.Impl.ISA.X86.LoopProgramJob
import BtcLean.Impl.ISA.X86.ModelDawn
import BtcLean.Impl.ISA.X86.ModelLoop
import BtcLean.Impl.ISA.X86.ModelNativeImage

/-!
  # The engine of the examples for witness programs on x86-64

  The witness program is the output script, or it is inside P2SH. The words of the engine
  differ in the two cases, and `Wired` names what they have in common.

  Checked claims:
  * The engine holds the transaction, the two scripts, the amount of the spent output and the
    cached hashes, and the code is in the memory.
  * It refers to the witness of the input and to the bytes of the witness program.
-/

namespace BtcLean.Impl.ISA.X86.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Seen)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.WitnessFixture (Above Installed Room things)
open BtcLean.Impl.ISA.X86.Loop
open BtcLean.Script (SpendContext)
open BtcLean.Serialize

variable {body : TxBody} {i n k : Nat} {input : TxIn} {sig pk program : List UInt8}
  {items : List (List UInt8)} {E : Nat → Word} {low : Memory} {a x amount prog : Word}
  {ctx : SpendContext} {w : Turn} {mark : Bool}

/-- The words `E` of the engine and of the list behind it, for a transaction in the memory `low`
and its input `i`. The scripts have `left` and `right` bytes, and `mark` says if the P2SH rule
is active. -/
structure Wired (E : Nat → Word) (low : Memory) (i left right : Nat) (mark : Bool)
    (amount : Word) : Prop where
  /-- The header of the transaction. -/
  head : ∀ k < 8, E (k + 1) = readLE low (0x2000 + BitVec.ofNat 64 (8 * k)) 8
  /-- The index of the input. -/
  index : E 9 = word i
  /-- The version of the engine is zero, and the mark follows it. -/
  mark : E 10 = bif mark then 0x10000 else 0
  /-- There is no signature cache. -/
  cache : E 11 = 0
  /-- The cached hashes. -/
  hashes : E 12 = WitnessFixture.cache ledge
  /-- The list of the scripts is full. -/
  room : E 18 = 2
  /-- The amount of the spent output. -/
  amount : E 52 = amount
  /-- The input script. -/
  first : E 55 = 0xc000 ∧ E 56 = word left ∧ E 57 = word left
  /-- The output script. -/
  second : E 58 = 0x9000 ∧ E 59 = word right ∧ E 60 = word right

local notation "M" => laden body i input pk items sig

/-- The witness lies in the inputs. -/
theorem ledge_above (few : items.flatten.length ≤ 2 ^ 40) :
    Above ledge items (Seen permissions settled) := fun x lo hi => by
  rw [show ledge.toNat = 0x7e0000000000 from rfl] at lo hi
  exact ⟨show 0x1000 ≤ x.toNat ∧ x.toNat < 2 ^ 47 by omega, .inr (.inl ⟨lo, by omega⟩)⟩

/-- The address of the witness leaves space for it. -/
theorem ledge_room (many : items.length ≤ 4000000) (few : items.flatten.length ≤ 2 ^ 40) :
    Room ledge items := by
  have at_ : ledge.toNat = 0x7e0000000000 := rfl
  refine ⟨by decide, by decide, many, few, by omega⟩

/-- The witness is in the memory. -/
theorem ledge_installed (r : Room ledge items) (few : items.flatten.length ≤ 2 ^ 40) :
    Installed ledge body items (ground E (laden body i input pk items sig)) := by
  intro seg mem j lt
  refine (stored_same ?_).trans (WitnessFixture.installed r seg mem j lt)
  have many := r.2.2.1
  have table : ledge.toNat = 0x7e0000000000 := rfl
  have cache : (WitnessFixture.cache ledge).toNat = 0x7e0008000000 := by decide
  have store : (WitnessFixture.store ledge).toNat = 0x7e0008010000 := by decide
  have sums := WitnessFixture.sums_length (body := body)
  have sum : (seg.start + word j).toNat = (seg.start.toNat + j) % 2 ^ 64 := by
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
    omega
  unfold Stored
  rw [sum]
  simp only [WitnessFixture.parts, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · change j < 24 at lt
    rw [show (Spend.TxFixture.slots 0x4040 3
      (WitnessFixture.header ledge items.length)).start.toNat = 0x4040 from rfl]
    refine .inl ⟨by omega, fun mine => ?_⟩
    have := records mine
    rw [sum] at this
    change _ ≤ (0x4040 + j) % _ ∧ _ ∨ _ ≤ (0x4040 + j) % _ ∧ _ ∨ _ ≤ (0x4040 + j) % _ ∧ _ at this
    omega
  · change j < 8 * (3 * items.length) at lt
    refine .inr ?_
    change _ ≤ (ledge.toNat + j) % _ ∧ (ledge.toNat + j) % _ < _
    omega
  · change j < ((WitnessFixture.sums body).map UInt8.toBitVec).toArray.size at lt
    rw [List.size_toArray, List.length_map, sums] at lt
    refine .inr ?_
    change _ ≤ ((WitnessFixture.cache ledge).toNat + j) % _ ∧
      ((WitnessFixture.cache ledge).toNat + j) % _ < _
    omega
  change j < (items.flatten.map UInt8.toBitVec).toArray.size at lt
  rw [List.size_toArray, List.length_map] at lt
  refine .inr ?_
  change _ ≤ ((WitnessFixture.store ledge).toNat + j) % _ ∧
    ((WitnessFixture.store ledge).toNat + j) % _ < _
  omega

/-- The limit of the goroutine is zero. -/
theorem laden_guard (l : Fits body i input sig pk) (r : Room ledge items) :
    readLE M (thread + 16) 8 = 0 := by
  have low : Low (thread + 16) 8 := by unfold Low; decide
  refine (read_steady (J := settled) (low.root (by decide) (by decide)) fun x h => ?_).trans
    (word_loaded l (field_mem (by simp [fields])))
  have := rooted_native (body := body) (i := i) (input := input) (sig := sig) (pk := pk)
    (E := fun _ => 0) r h
  exact ⟨this.1, (stored_same (.inl ⟨h.2.1.trans (by decide), h.2.2⟩)).symm.trans this.2⟩

/-- The engine holds the transaction of the example. -/
theorem Wired.posted (e : Wired E M i sig.length pk.length mark amount)
    (l : Fits body i input sig pk) (r : Room ledge items) :
    Spend.TxRead.Spans (Seen permissions settled) (ground E M) (spot 0 + 8) ∧
      Spend.TxRead.Sized (ground E M) (spot 0 + 8) ∧
      Spend.TxRead.Aligned (ground E M) (spot 0 + 8) ∧
      Spend.TxRead.body (ground E M) (spot 0 + 8) = body ∧
      Spend.TxRead.count (ground E M) (spot 0 + 16) = body.inputs.val.length ∧
        Spend.TxRead.entry (ground E M) (spot 0 + 16) i = 0x4000 := by
  obtain ⟨spans, sized, lined, same, many, record⟩ := posted_native l r
  have lt : i < body.inputs.val.length := (List.getElem?_eq_some_iff.mp l.selected).choose
  obtain ⟨spans', sized', lined', same', many', record'⟩ := engine_body e.head spans sized lined
  exact ⟨spans', sized', lined', same'.trans same, many'.trans many,
    (record' i (by omega)).trans record⟩

/-- The first words of the engine are inputs. -/
private theorem early (low : 0x4000000 ≤ a.toNat) (high : a.toNat + n ≤ 0x4000080) :
    Span (Seen permissions settled) a n :=
  seat_reach (by omega) fun x lo hi => .inr (.inr (.inl (by omega)))

/-- The engine holds the transaction and the signed index. -/
theorem Wired.spending
    (e : Wired E (laden ctx.tx.body i input pk items sig) i sig.length pk.length mark amount)
    (l : Fits ctx.tx.body i input sig pk) (r : Room ledge items) (index : ctx.index = i) :
    SpendGiven permissions ctx (spot 0) settled
      (ground E (laden ctx.tx.body i input pk items sig)) (bif mark then 1 else 0) := by
  obtain ⟨spans, sized, lined, same, many, -⟩ := e.posted l r
  exact {
    tx := spans
    lined := lined
    sized := sized
    body := same.symm
    own := early (by decide) (by decide)
    index := ⟨(ground_word (k := 9) (by decide)).trans (e.index.trans (by rw [index])), by
      rw [many, index]
      exact (List.getElem?_eq_some_iff.mp l.selected).choose⟩
    version := ground_read (o := 80) (w := 2) (v := bif mark then 0x10000 else 0) e.mark
      (by cases mark <;> decide) (by decide) (by decide)
    mark := ground_read (o := 82) (w := 1) (v := bif mark then 0x10000 else 0) e.mark
      (by cases mark <;> decide) (by decide) (by decide)
    cache := (ground_word (k := 11) (by decide)).trans e.cache }

/-- The two scripts are in the list of the engine. -/
theorem Wired.filed (e : Wired E M i sig.length pk.length mark amount)
    (l : Fits body i input sig pk) (r : Room ledge items) (k : Nat) (lt : k < 2) :
    ScriptAt permissions settled (ground E M) (spot 55) k
      (pair sig pk k).2.1 (pair sig pk k).2.2 (pair sig pk k).1 := by
  have one := l.sigSmall
  have two := l.pkSmall
  have record (k : Nat) (lt : k < 2) :
      Span (Seen permissions settled) (spot 55 + word (24 * k)) 24 := by
    have at_ : (spot 55 + word (24 * k)).toNat = 0x40001b8 + 24 * k := by
      rw [BitVec.toNat_add, spot_nat (by decide), word, BitVec.toNat_ofNat]
      omega
    exact seat_reach (by omega) fun x lo hi => .inl (.inr (by omega))
  have text {a : Word} {n : Nat} := script_native (body := body) (i := i) (input := input)
    (sig := sig) (pk := pk) (a := a) (n := n) (E := E) r
  have cases' : k = 0 ∨ k = 1 := by omega
  rcases cases' with rfl | rfl
  · have text := text (a := 0xc000) (n := sig.length) (by decide)
      (by change 0xc000 + _ ≤ _; omega)
    exact {
      lined := by decide
      record := ⟨record 0 lt, (ground_word (k := 55) (by decide)).trans e.first.1,
        (ground_word (k := 56) (by decide)).trans e.first.2.1,
        (ground_word (k := 57) (by decide)).trans e.first.2.2⟩
      size := ⟨le_rfl, by change sig.length < _; omega, by change sig.length < _; omega⟩
      code := ⟨text.1, fun j lt => (text.2 j lt).trans
        (Spend.SplitFixture.unlockingWith l.front j lt)⟩ }
  have text := text (a := 0x9000) (n := pk.length) (by decide) (by change 0x9000 + _ ≤ _; omega)
  exact {
    lined := by decide
    record := ⟨record 1 lt, (ground_word (k := 58) (by decide)).trans e.second.1,
      (ground_word (k := 59) (by decide)).trans e.second.2.1,
      (ground_word (k := 60) (by decide)).trans e.second.2.2⟩
    size := ⟨le_rfl, by change pk.length < _; omega, by change pk.length < _; omega⟩
    code := ⟨text.1, fun j lt => (text.2 j lt).trans
      (Spend.SplitFixture.lockingWith l.front j lt)⟩ }

/-- The loop has both scripts in its inputs. -/
theorem Wired.listed (e : Wired E M i sig.length pk.length mark amount)
    (l : Fits body i input sig pk) (r : Room ledge items) (k : Nat) (lt : k < 2) :
    ScriptAt permissions granted (ground E M) (spot 55) k
      (pair sig pk k).2.1 (pair sig pk k).2.2 (pair sig pk k).1 :=
  (e.filed l r k lt).kept fun _ mem => ⟨settled_granted mem, rfl⟩

/-- The engine holds the amount and the cached hashes. -/
theorem Wired.given
    (e : Wired E (laden ctx.tx.body i input pk items sig) i sig.length pk.length mark amount)
    (r : Room ledge items) (few : items.flatten.length ≤ 2 ^ 40)
    (value : UInt64.ofBitVec amount = ctx.amount) :
    WitnessGiven permissions ctx (spot 0) settled
      (ground E (laden ctx.tx.body i input pk items sig)) := by
  have cache : readLE (ground E (laden ctx.tx.body i input pk items sig)) (spot 0 + 96) 8 =
      WitnessFixture.cache ledge := (ground_word (k := 12) (by decide)).trans e.hashes
  have at_ : (spot 0 + 416).toNat = 0x40001a0 := by decide
  refine {
    own := ⟨seat_reach (by decide) fun x lo hi => .inr (.inr (by omega)),
      early (by decide) (by decide)⟩
    amount := (congrArg UInt64.ofBitVec
      ((ground_word (k := 52) (by decide)).trans e.amount)).trans value
    present := by rw [cache]; decide
    hashes := ?_ }
  rw [cache]
  exact WitnessFixture.cached_hashes r (ledge_installed r few) (ledge_above few)

/-- The fixed facts of the spend hold in the example, also without the header of the main
stack. -/
theorem Wired.facts {pl : Place}
    (e : Wired E (laden ctx.tx.body i input pk items sig) i sig.length pk.length mark amount)
    (l : Fits ctx.tx.body i input sig pk) (r : Room ledge items)
    (few : items.flatten.length ≤ 2 ^ 40) (index : ctx.index = i)
    (value : UInt64.ofBitVec amount = ctx.amount) (vm : pl.vm = spot 0)
    (table : pl.table = spot 55) (count : pl.count = 2) :
    ProgramInputs permissions ctx pl (pair sig pk) (headless (spot 0) granted)
      (ground E (laden ctx.tx.body i input pk items sig)) (bif mark then 1 else 0) := by
  obtain ⟨loop, image, digest, verify⟩ := native_images (i := i) (input := input) (E := E) l r
  refine ProgramInputs.steady (I := settled) ?_ fun _ mem => ⟨settled_headless mem, rfl⟩
  exact {
    inputs := {
      image := loop
      spend := by rw [vm]; exact e.spending l r index
      entry := by rw [table, count]; exact e.filed l r }
    image := image
    digest := digest
    verify := verify
    given := fun _ => by rw [vm]; exact e.given r few value }

/-- The engine refers to the witness and to the bytes of the program, which are in one of the
two scripts. -/
theorem Wired.witness (e : Wired E M i sig.length pk.length mark amount)
    (l : Fits body i input sig pk) (r : Room ledge items)
    (many : items.length ≤ 1000) (few : items.flatten.length ≤ 2 ^ 40) (some : prog ≠ 0)
    (size : program.length < 2 ^ 63)
    (bytes : Span (Seen permissions settled) prog program.length ∧
      ∀ j (h : j < program.length), ground E M (prog + word j) = program[j].toBitVec) :
    WitnessInput permissions (spot 0) i prog program ledge (things ledge items items.length)
      items.length granted (ground E M) := by
  obtain ⟨spans, -, lined, -, count, record⟩ := e.posted l r
  refine WitnessInput.steady (I := settled) ?_ fun _ mem => ⟨settled_granted mem, rfl⟩
  exact {
    tx := spans
    lined := lined
    index := ⟨early (by decide) (by decide), (ground_word (k := 9) (by decide)).trans e.index, by
      rw [count]
      exact (List.getElem?_eq_some_iff.mp l.selected).choose⟩
    slice := by
      rw [record, WitnessFixture.things_length]
      exact WitnessFixture.slice_at (ledge_installed r few)
    witness := WitnessFixture.witnessed r (ledge_installed r few) (ledge_above few)
    few := by rw [WitnessFixture.things_length]; exact many.trans (by decide)
    small := by rw [WitnessFixture.things_length]; omega
    bytes := bytes
    some := ⟨some, size⟩ }

/-- The engine holds a version-zero program, and its list of two scripts is full. -/
theorem Wired.engine {j : Job} (e : Wired E M i sig.length pk.length mark amount)
    (found : E 48 = 0 ∧ E 49 = prog ∧ E 50 = word program.length)
    (given : WitnessInput permissions (spot 0) i prog program ledge
      (things ledge items items.length) items.length granted (ground E M))
    (perms : j.p = permissions) (place : j.pl = sceneAt k a n) (I : w.I = granted) :
    ProgramAt j w i prog program ledge (things ledge items items.length) items.length 2
      (ground E M) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [perms, place, I]
    exact given
  · rw [place]
    exact ⟨(ground_word (k := 49) (by decide)).trans found.2.1,
      (ground_word (k := 50) (by decide)).trans found.2.2,
      (ground_word (k := 48) (by decide)).trans found.1⟩
  have at_ : (spot 55).toNat = 0x40001b8 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [place]
    exact (ground_word (k := 18) (by decide)).trans e.room
  · rw [place]
    change (spot 55).toNat % 8 = 0 ∧ (spot 55).toNat + 24 * 2 ≤ 2 ^ 64
    omega
  · rw [place, perms, I]
    change Span (Seen permissions granted) (spot 55) (24 * 2)
    exact seat_reach (by omega) fun x lo hi => .inl (.inr (by omega))
  · rw [place]
    exact .inl ⟨rfl, rfl⟩
  rw [spareRows_full (by rw [place]; rfl)]
  exact .none

end BtcLean.Impl.ISA.X86.Model
