import BtcLean.Impl.ISA.LoopProgram
import BtcLean.Impl.ISA.LoopProgramArea
import BtcLean.Impl.ISA.LoopProgramPush
import BtcLean.Impl.ISA.X86.ModelDawn
import BtcLean.Impl.ISA.X86.ModelLoop
import BtcLean.Impl.ISA.X86.ModelNativeImage

/-!
  # The engine of the example for a witness program on x86-64

  Checked claims:
  * The engine holds the transaction, the two scripts, the amount of the spent output and the
    cached hashes.
  * It refers to the witness of the input and to the bytes of the witness program.
  * Its words describe the start of the output script.
-/

namespace BtcLean.Impl.ISA.X86.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Seen)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.WitnessFixture (Above Installed Room things)
open BtcLean.Impl.ISA.X86.Loop
open BtcLean.Script (SpendContext witnessProgram?)
open BtcLean.Serialize

variable {body : TxBody} {i n fee need k : Nat} {input : TxIn} {pk program : List UInt8}
  {items : List (List UInt8)} {E : Nat → Word} {low : Memory} {a x amount : Word}
  {flags : Script.Flags} {ctx : SpendContext} {w : Turn} {H : GoHeap}

/-- The witness lies in the inputs. -/
theorem ledge_above (few : items.flatten.length ≤ 2 ^ 40) :
    Above ledge items (Seen permissions granted) := fun x lo hi => by
  rw [show ledge.toNat = 0x700000000000 from rfl] at lo hi
  exact ⟨show x.toNat < 2 ^ 47 by omega, .inr (.inl ⟨lo, by omega⟩)⟩

/-- The address of the witness leaves space for it. -/
theorem ledge_room (many : items.length ≤ 1000) (few : items.flatten.length ≤ 2 ^ 40) :
    Room ledge items := by
  have at_ : ledge.toNat = 0x700000000000 := rfl
  refine ⟨by decide, by decide, many, by omega⟩

/-- The witness is in the memory. -/
theorem ledge_installed (r : Room ledge items) (few : items.flatten.length ≤ 2 ^ 40) :
    Installed ledge body items (ground E (laden body i input pk items)) := by
  intro seg mem j lt
  refine (stored_same ?_).trans (WitnessFixture.installed r seg mem j lt)
  have many := r.2.2.1
  have table : ledge.toNat = 0x700000000000 := rfl
  have cache : (WitnessFixture.cache ledge).toNat = 0x700000010000 := by decide
  have store : (WitnessFixture.store ledge).toNat = 0x700000020000 := by decide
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

/-- The engine holds the transaction of the example. -/
theorem native_body (l : Fits body i input [] pk) (r : Room ledge items) :
    Spend.TxRead.Spans (Seen permissions granted) (nativeBoard body i input pk items flags amount)
        (spot 0 + 8) ∧
      Spend.TxRead.Sized (nativeBoard body i input pk items flags amount) (spot 0 + 8) ∧
      Spend.TxRead.Aligned (nativeBoard body i input pk items flags amount) (spot 0 + 8) ∧
      Spend.TxRead.body (nativeBoard body i input pk items flags amount) (spot 0 + 8) = body ∧
      Spend.TxRead.count (nativeBoard body i input pk items flags amount) (spot 0 + 16) =
          body.inputs.val.length ∧
        Spend.TxRead.entry (nativeBoard body i input pk items flags amount) (spot 0 + 16) i =
          0x4000 := by
  obtain ⟨spans, sized, lined, same, many, record⟩ := posted_native l r
  have lt : i < body.inputs.val.length := (List.getElem?_eq_some_iff.mp l.selected).choose
  obtain ⟨spans', sized', lined', same', many', record'⟩ := engine_body
    (E := nativeWord (laden body i input pk items) flags i pk.length amount)
    (fun k lt => by
      rw [nativeWord, ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel])
    spans sized lined
  exact ⟨spans', sized', lined', same'.trans same, many'.trans many,
    (record' i (by omega)).trans record⟩

/-- A word of the engine or of the list. -/
theorem native_word (few : k < 61) :
    readLE (nativeBoard body i input pk items flags amount) (spot 0 + word (8 * k)) 8 =
      nativeWord (laden body i input pk items) flags i pk.length amount k := ground_word few

/-- The first words of the engine are inputs. -/
private theorem early (low : 0x4000000 ≤ a.toNat) (high : a.toNat + n ≤ 0x4000080) :
    Span (Seen permissions granted) a n :=
  seat_reach (by omega) fun x lo hi => .inr (.inr (.inl (by omega)))

/-- The engine holds the transaction and the signed index. -/
theorem native_spending (l : Fits ctx.tx.body i input [] pk) (r : Room ledge items)
    (index : ctx.index = i) :
    SpendGiven permissions ctx (spot 0) granted
      (nativeBoard ctx.tx.body i input pk items flags amount) := by
  obtain ⟨spans, sized, lined, same, many, -⟩ :=
    native_body (flags := flags) (amount := amount) l r
  exact {
    tx := spans
    lined := lined
    sized := sized
    body := same.symm
    own := early (by decide) (by decide)
    index := ⟨(native_word (k := 9) (by decide)).trans (by rw [index]; rfl), by
      rw [many, index]
      exact (List.getElem?_eq_some_iff.mp l.selected).choose⟩
    version := ground_read (o := 80) (w := 2) (v := 0) rfl (by decide) (by decide) (by decide)
    mark := ground_read (o := 82) (w := 1) (v := 0) rfl (by decide) (by decide) (by decide)
    cache := native_word (k := 11) (by decide) }

/-- The two scripts are in the list of the engine. -/
theorem native_listed (l : Fits body i input [] pk) (r : Room ledge items) (k : Nat) (lt : k < 2) :
    ScriptAt permissions granted (nativeBoard body i input pk items flags amount) (spot 55) k
      (pair [] pk k).2.1 (pair [] pk k).2.2 (pair [] pk k).1 := by
  have size := l.pkSmall
  have record (k : Nat) (lt : k < 2) :
      Span (Seen permissions granted) (spot 55 + word (24 * k)) 24 := by
    have at_ : (spot 55 + word (24 * k)).toNat = 0x40001b8 + 24 * k := by
      rw [BitVec.toNat_add, spot_nat (by decide), word, BitVec.toNat_ofNat]
      omega
    exact seat_reach (by omega) fun x lo hi => .inl (.inr (by omega))
  have text {a : Word} {n : Nat} := script_native (body := body) (i := i) (input := input)
    (pk := pk) (a := a) (n := n)
    (E := nativeWord (laden body i input pk items) flags i pk.length amount) r
  have cases' : k = 0 ∨ k = 1 := by omega
  rcases cases' with rfl | rfl
  · exact {
      lined := by decide
      record := ⟨record 0 lt, native_word (k := 55) (by decide), native_word (k := 56) (by decide),
        native_word (k := 57) (by decide)⟩
      size := ⟨le_rfl, by change 0 < _; decide, by change 0 < _; decide⟩
      code := ⟨(text (a := 0xc000) (n := 0) (by decide) (by decide)).1, nofun⟩ }
  have text := text (a := 0x9000) (n := pk.length) (by decide) (by change 0x9000 + _ ≤ _; omega)
  exact {
    lined := by decide
    record := ⟨record 1 lt, native_word (k := 58) (by decide), native_word (k := 59) (by decide),
      native_word (k := 60) (by decide)⟩
    size := ⟨le_rfl, by change pk.length < _; omega, by change pk.length < _; omega⟩
    code := ⟨text.1, fun j lt => (text.2 j lt).trans
      (Spend.SplitFixture.lockingWith l.front j lt)⟩ }

/-- The engine holds the amount and the cached hashes. -/
theorem native_given (r : Room ledge items) (few : items.flatten.length ≤ 2 ^ 40)
    (value : UInt64.ofBitVec amount = ctx.amount) :
    WitnessGiven permissions ctx (spot 0) granted
      (nativeBoard ctx.tx.body i input pk items flags amount) := by
  have cache : readLE (nativeBoard ctx.tx.body i input pk items flags amount) (spot 0 + 96) 8 =
      WitnessFixture.cache ledge := native_word (k := 12) (by decide)
  have at_ : (spot 0 + 416).toNat = 0x40001a0 := by decide
  refine {
    own := ⟨seat_reach (by decide) fun x lo hi => .inr (.inr (by omega)),
      early (by decide) (by decide)⟩
    amount := (congrArg UInt64.ofBitVec (native_word (k := 52) (by decide))).trans value
    present := by rw [cache]; decide
    hashes := ?_ }
  rw [cache]
  exact WitnessFixture.cached_hashes r (ledge_installed r few) (ledge_above few)

/-- The engine refers to the witness and to the bytes of the program. -/
theorem native_input (l : Fits body i input [] pk) (r : Room ledge items)
    (few : items.flatten.length ≤ 2 ^ 40) (found : witnessProgram? pk = some (0, program)) :
    WitnessInput permissions (spot 0) i 0x9002 program ledge (things ledge items items.length)
      items.length granted (nativeBoard body i input pk items flags amount) := by
  obtain ⟨spans, -, lined, -, many, record⟩ :=
    native_body (flags := flags) (amount := amount) l r
  obtain ⟨shape, -, high⟩ := program_shape found
  have code := (native_listed (flags := flags) (amount := amount) l r 1 (by decide)).code
  change Span _ 0x9000 pk.length ∧ ∀ k (h : k < pk.length),
    nativeBoard body i input pk items flags amount (0x9000 + word k) = pk[k].toBitVec at code
  have long : pk.length = program.length + 2 := by rw [shape]; rfl
  exact {
    tx := spans
    lined := lined
    index := ⟨early (by decide) (by decide), native_word (k := 9) (by decide), by
      rw [many]
      exact (List.getElem?_eq_some_iff.mp l.selected).choose⟩
    slice := by
      rw [record, WitnessFixture.things_length]
      exact WitnessFixture.slice_at (ledge_installed r few)
    witness := WitnessFixture.witnessed r (ledge_installed r few) (ledge_above few)
    few := by rw [WitnessFixture.things_length]; exact r.2.2.1
    bytes := by
      refine ⟨code.1.field 2 program.length (by omega), fun j lt => ?_⟩
      have := code.2 (2 + j) (by omega)
      rw [show (0x9000 : Word) + word (2 + j) = 0x9002 + word j by
        rw [word, word, BitVec.ofNat_add, ← BitVec.add_assoc]; rfl] at this
      refine this.trans (congrArg UInt8.toBitVec ?_)
      simp only [shape, Nat.add_comm 2 j, List.getElem_cons_succ]
    some := ⟨by decide, by omega⟩ }

/-- The engine holds a version-zero program, and its list of two scripts is full. -/
theorem native_program {j : Job} (l : Fits body i input [] pk) (r : Room ledge items)
    (few : items.flatten.length ≤ 2 ^ 40) (found : witnessProgram? pk = some (0, program))
    (perms : j.p = permissions) (place : j.pl = sceneAt 1 0x9000 pk.length) (I : w.I = granted) :
    ProgramAt j w i 0x9002 program ledge (things ledge items items.length) items.length 2
      (nativeBoard body i input pk items flags amount) := by
  have long : pk.length - 2 = program.length := by rw [(program_shape found).1]; rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [perms, place, I]
    exact native_input l r few found
  · rw [place]
    exact ⟨native_word (k := 49) (by decide),
      (native_word (k := 50) (by decide)).trans (congrArg word long),
      native_word (k := 48) (by decide)⟩
  have at_ : (spot 55).toNat = 0x40001b8 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [place]
    exact native_word (k := 18) (by decide)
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

/-- The words of the engine at the start of the output script. -/
theorem native_dawning {base : Memory} :
    Dawning (nativeWord base flags i n amount) flags 1 0x9000 n where
  flags := rfl
  scripts := ⟨rfl, rfl⟩
  index := ⟨rfl, by decide⟩
  token := ⟨rfl, rfl, rfl⟩
  position := rfl
  main := ⟨rfl, rfl⟩
  alt := ⟨rfl, rfl⟩
  zero := by
    simp only [blanks, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
      and_true]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Model
