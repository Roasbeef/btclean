import BtcLean.Impl.ISA.RV64.HashProgram
import BtcLean.Impl.ISA.RV64.ModelMemory

/-!
  # The hash functions in the example memory on RV64

  The runtime of the example also writes its own records, which lie between the
  images. The hash functions have to stay in memory while it does so.

  Checked claims:
  * The example memory holds SHA-1, SHA-256, RIPEMD-160 and Hash160 of btcd with
    their constants, and neither the program nor the runtime writes to them.
-/

namespace BtcLean.Impl.ISA.RV64.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)
open BtcLean.Impl.ISA.RV64.Reflect (CodeNumeral)
open BtcLean.Impl.ISA.RV64.Runtime
open BtcLean.Impl.ISA.Symbolic (Shown)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {c : Scene} {base v : Word} {n j : Nat}

/-- The permissions of the program and of its runtime. The runtime also writes the
records of the allocator. -/
def shared : Permissions where
  readable := permissions.readable
  writable x := permissions.writable x ∨ arena.Record x
  executable := permissions.executable
  protectedCode x run write := by
    rcases write with write | mine
    · exact permissions.protectedCode x run write
    have := records mine
    change x.toNat < 0x400000 at run
    omega

/-- The program alone has fewer permissions. -/
theorem shared_looser : permissions.Looser shared := ⟨fun _ h => h, fun _ h => h, fun _ h => .inl h⟩

/-- No one writes to a low range. -/
private theorem kept_low (low : Low base n) : Symbolic.Fixed shared.writable (base, n) := by
  rintro x hit (write | mine)
  · have := low
    unfold Low at this
    change 0x4000000 ≤ x.toNat at write
    have near : (x - base).toNat < n := hit
    rw [BitVec.toNat_sub] at near
    omega
  have := records mine
  have near : (x - base).toNat < n := hit
  rw [BitVec.toNat_sub] at near
  unfold Low at low
  omega

/-- An image of the list is loaded. -/
private theorem image_loaded (l : c.Fits) {i : CodeImage}
    (mem : (code.any fun t => t.1 == i.base && t.2.toList == i.bytes.toList) = true) :
    Wide.Loaded shared i c.start := by
  obtain ⟨⟨a, bytes⟩, here, same⟩ := List.any_eq_true.mp mem
  obtain ⟨rfl, rfl⟩ : a = i.base ∧ bytes = i.bytes := by simpa using same
  exact ⟨(linked l here).2.2, (linked l here).1⟩

/-- A block function is loaded. -/
private theorem block_loaded (l : c.Fits) {b : CodeNumeral} (mem : numeral b ∈ fields)
    (low : b.base + b.size ≤ 0x400000) : b.Loaded shared c.start := by
  have size : b.bytes.size = b.size := Array.size_ofFn
  refine ⟨fun i lt => loaded l (field_mem mem) i (lt.trans_eq size), ?_, fun i lt => ?_⟩
  · rw [size, BitVec.toNat_ofNat]
    omega
  change (BitVec.ofNat 64 b.base + BitVec.ofNat 64 i).toNat < 0x400000
  rw [size] at lt
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- Four bytes make a number of 32 bits. -/
private theorem half_of {m : Memory} {a : Word} {v : BitVec 32}
    (bytes : ∀ j : Nat, j < 4 → m (a + word j) = (v >>> (8 * j)).truncate 8) :
    (readLE m a 4).truncate 32 = v := by
  have b0 := bytes 0 (by decide)
  have b1 := bytes 1 (by decide)
  have b2 := bytes 2 (by decide)
  have b3 := bytes 3 (by decide)
  simp only [readLE, word] at b0 b1 b2 b3 ⊢
  rw [b0, b1, b2, b3]
  bv_decide

/-- The round constants of SHA-256 are in memory. -/
private theorem rounds_loaded (l : c.Fits) (i : Nat) (lt : i < 64) :
    (readLE c.start (GoSha256.constants.1 + BitVec.ofNat 64 (4 * i)) 4).truncate 32 =
      BtcLean.Sha256.roundConstants[i]!.toBitVec := by
  refine half_of fun j hj => ?_
  have := loaded l (field_mem (s := rounds) (by simp [fields])) (4 * i + j)
    (by change 4 * i + j < 256; omega)
  rw [show rounds.byte (4 * i + j) = _ from rfl] at this
  rw [BitVec.add_assoc, word, ← BitVec.ofNat_add]
  refine this.trans ?_
  dsimp only [rounds]
  rw [show (4 * i + j) / 4 = i by omega, show (4 * i + j) % 4 = j by omega]

/-- The tables of RIPEMD-160 are in memory. -/
private theorem orders_loaded (l : c.Fits) (i : Nat) (lt : i < 320) :
    readLE c.start (GoRipemd160.tables.1 + BitVec.ofNat 64 (8 * i)) 8 =
      BitVec.ofNat 64 (Reflect.nth 0 i GoRipemd160.tableEntries) := by
  refine word_of fun j hj => ?_
  have := loaded l (field_mem (s := orders) (by simp [fields])) (8 * i + j)
    (by change 8 * i + j < 2560; omega)
  rw [BitVec.add_assoc, word, ← BitVec.ofNat_add]
  refine this.trans ?_
  dsimp only [orders]
  rw [show (8 * i + j) / 8 = i by omega, show (8 * i + j) % 8 = j by omega]

/-- A constant range can be read. -/
private theorem low_shown {al : Nat} (low : Low base n) (lined : base.toNat % al = 0) :
    Shown shared.readable al (base, n) := ⟨lined, low.held.mono fun _ => given_readable⟩

/-- The copy function is loaded. -/
private theorem move_loaded (l : c.Fits) : Wide.Loaded shared (GoMoveRV64.image .memmove) c.start :=
  image_loaded l (by decide +kernel)

/-- The hash functions are loaded. -/
theorem hash_program (l : c.Fits) : HashProgram shared c.start where
  hash160 := {
    code := fun k => by cases k <;> exact image_loaded l (by decide +kernel)
    sha := {
      methods := fun k => by
        cases k <;> exact image_loaded l (by decide +kernel)
      block := {
        code := block_loaded l (by simp [fields]) (by decide)
        table := low_shown (by unfold Low; decide) (by decide)
        tableFixed := kept_low (by unfold Low; decide)
        tableValue := rounds_loaded l }
      move := move_loaded l }
    ripemd := {
      methods := fun k => by
        cases k <;> exact image_loaded l (by decide +kernel)
      block := {
        code := block_loaded l (by simp [fields]) (by decide)
        table := low_shown (by unfold Low; decide) (by decide)
        tableFixed := kept_low (by unfold Low; decide)
        tableValue := orders_loaded l }
      move := move_loaded l } }
  sha1 := {
    methods := fun k => by
      cases k <;> exact image_loaded l (by decide +kernel)
    block := block_loaded l (by simp [fields]) (by decide)
    move := move_loaded l
    flag := low_shown (by unfold Low; decide) (by decide)
    flagFixed := kept_low (by unfold Low; decide)
    off := by
      have zero := loaded l (field_mem (s := .image 0xa9b7d3 #[0]) (by simp [fields])) 0
        (by decide)
      have zero : c.start 0xa9b7d3 = 0 := (congrArg c.start (BitVec.add_zero _)).symm.trans zero
      simp only [readLE]
      rw [show (0xa9b7d3#64 + BitVec.ofNat 64 0 : Word) = 0xa9b7d3 from rfl, zero]
      rfl }

end BtcLean.Impl.ISA.RV64.Model
