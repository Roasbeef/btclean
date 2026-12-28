import BtcLean.Impl.ISA.X86.HashProgram
import BtcLean.Impl.ISA.X86.ModelMemory

/-!
  # The hash functions in the example memory on x86-64

  The runtime of the example also writes its own records, which lie between the images. The hash
  functions have to stay in memory while it does so.

  Checked claims:
  * The example memory holds SHA-1, SHA-256, RIPEMD-160 and Hash160 of btcd with their constants,
    and neither the program nor the runtime writes to them.
  * The bytes about the processor select the functions without special instructions.
  * So does every memory that keeps the linked program.
-/

namespace BtcLean.Impl.ISA.X86.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)
open BtcLean.Impl.ISA.RV64.Reflect (CodeNumeral)
open BtcLean.Impl.ISA.Symbolic (Shown Fixed)
open BtcLean.Impl.ISA.Tokenizer (word)
open Wide (reads writes)

set_option maxRecDepth 65536

variable {body : TxBody} {i : Nat} {input : TxIn} {sig pk : List UInt8} {m : Memory}
  {base v : Word} {n j : Nat}

/-- The permissions of the program and of its runtime. The runtime also writes the records of the
allocator, and only the text section can run. -/
def hashShared : Permissions where
  readable := permissions.readable
  writable x := permissions.writable x ∨ arena.Record x
  executable x := x.toNat < 0xf00000
  protectedCode x run write := by
    rcases write with write | mine
    · have : 0x4000000 ≤ x.toNat := write.1
      omega
    have := records mine
    omega

/-- The program alone writes less. -/
theorem hashShared_looser : permissions.Looser hashShared where
  read _ h := h
  run x h := Nat.lt_trans (m := 0xf00000) h (by decide)
  write _ h := .inl h

/-- No one writes to a low range. -/
private theorem kept_low (low : Low base n) : Fixed (writes hashShared) (base, n) := by
  rintro x hit ⟨-, write | mine⟩
  · have := low
    unfold Low at this
    change 0x4000000 ≤ x.toNat ∧ _ at write
    have near : (x - base).toNat < n := hit
    rw [BitVec.toNat_sub] at near
    omega
  have := records mine
  have near : (x - base).toNat < n := hit
  rw [BitVec.toNat_sub] at near
  unfold Low at low
  omega

/-- A constant range can be read. -/
private theorem low_shown {al : Nat} (low : Low base n) (lined : base.toNat % al = 0) :
    Shown (reads hashShared) al (base, n) := ⟨lined, low.read⟩

section

variable (l : Fits body i input sig pk) (same : ∀ x, Rooted x → m x = start body i input sig pk x)

include l same

/-- An image of the list is loaded. -/
private theorem image_loaded {i : CodeImage}
    (mem : (code.any fun t => t.1 == i.base && t.2.toList == i.bytes.toList) = true) :
    Wide.Loaded hashShared i m := by
  obtain ⟨⟨a, bytes⟩, here, eq⟩ := List.any_eq_true.mp mem
  obtain ⟨rfl, rfl⟩ : a = i.base ∧ bytes = i.bytes := by simpa using eq
  have low := code_low _ here
  obtain ⟨-, root, text⟩ := linked_root l here
  dsimp only at low root text
  exact ⟨fun j lt => (same _ (root.2 j lt)).trans (text j lt),
    interval (by omega) fun x lo hi => ⟨show x.toNat < 2 ^ 47 by omega,
      show x.toNat < 0xf00000 by omega⟩⟩

/-- The bytes of a segment of the linked program. -/
private theorem part_loaded {s : Segment} (mem : s ∈ fields) (low : Low s.start s.size)
    (top : s.start.toNat + s.size ≤ 0x1000000) (base : 0xf000 ≤ s.start.toNat) (lt : j < s.size) :
    m (s.start + word j) = s.byte j :=
  (same _ ((low.root base top).2 j lt).2).trans (loaded l (field_mem mem) j lt)

/-- A block function is loaded. -/
private theorem block_loaded {b : CodeNumeral} (mem : numeral b ∈ fields)
    (first : 0xf000 ≤ b.base) (low : b.base + b.size ≤ 0xf00000) :
    b.Loaded (Wide.user hashShared) m := by
  have size : b.bytes.size = b.size := Array.size_ofFn
  have at_ : (BitVec.ofNat 64 b.base).toNat = b.base := by
    rw [BitVec.toNat_ofNat]
    omega
  have inside : Low (numeral b).start (numeral b).size := by
    change Low (BitVec.ofNat 64 b.base) b.size
    unfold Low
    omega
  refine ⟨fun j lt => part_loaded l same mem inside ?_ ?_ (lt.trans_eq size), ?_⟩
  · change (BitVec.ofNat 64 b.base).toNat + b.size ≤ _
    omega
  · change _ ≤ (BitVec.ofNat 64 b.base).toNat
    omega
  rw [size]
  exact interval (by omega) fun x lo hi => ⟨show x.toNat < 2 ^ 47 by omega,
    show x.toNat < 0xf00000 by omega⟩

omit l same in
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

omit l same in
/-- Eight bytes make a word. -/
private theorem word_of {m : Memory} {a v : Word}
    (bytes : ∀ j : Nat, j < 8 → m (a + word j) = (v >>> (8 * j)).truncate 8) :
    readLE m a 8 = v := by
  have b0 := bytes 0 (by decide)
  have b1 := bytes 1 (by decide)
  have b2 := bytes 2 (by decide)
  have b3 := bytes 3 (by decide)
  have b4 := bytes 4 (by decide)
  have b5 := bytes 5 (by decide)
  have b6 := bytes 6 (by decide)
  have b7 := bytes 7 (by decide)
  simp only [readLE, word] at b0 b1 b2 b3 b4 b5 b6 b7 ⊢
  rw [b0, b1, b2, b3, b4, b5, b6, b7]
  bv_decide

/-- The round constants of SHA-256 are in memory. -/
private theorem rounds_loaded (i : Nat) (lt : i < 64) :
    (readLE m (GoSha256.constants.1 + BitVec.ofNat 64 (4 * i)) 4).truncate 32 =
      BtcLean.Sha256.roundConstants[i]!.toBitVec := by
  refine half_of fun j hj => ?_
  have := part_loaded l same (s := rounds) (j := 4 * i + j) (by simp [fields])
    (by unfold Low; decide) (by decide) (by decide) (by change 4 * i + j < 256; omega)
  rw [BitVec.add_assoc, word, ← BitVec.ofNat_add]
  refine this.trans ?_
  dsimp only [rounds]
  rw [show (4 * i + j) / 4 = i by omega, show (4 * i + j) % 4 = j by omega]

/-- The tables of RIPEMD-160 are in memory. -/
private theorem orders_loaded (i : Nat) (lt : i < 320) :
    readLE m (GoRipemd160.tables.1 + BitVec.ofNat 64 (8 * i)) 8 =
      BitVec.ofNat 64 (Reflect.nth 0 i RV64.GoRipemd160.tableEntries) := by
  refine word_of fun j hj => ?_
  have := part_loaded l same (s := orders) (j := 8 * i + j) (by simp [fields])
    (by unfold Low; decide) (by decide) (by decide) (by change 8 * i + j < 2560; omega)
  rw [BitVec.add_assoc, word, ← BitVec.ofNat_add]
  refine this.trans ?_
  dsimp only [orders]
  rw [show (8 * i + j) / 8 = i by omega, show (8 * i + j) % 8 = j by omega]

/-- The copy function is loaded. -/
private theorem move_loaded : Wide.Loaded hashShared (GoMoveAMD64.image .memmove) m :=
  image_loaded l same (by decide +kernel)

/-- The bytes about the processor are zero. -/
private theorem cpu_loaded (lt : j < 4) : m (0xfeabbf + word j) = 0 := by
  have := part_loaded l same (s := .image 0xfeabbf #[0, 0, 0, 0]) (j := j) (by simp [fields])
    (by unfold Low; decide) (by decide) (by decide) lt
  refine this.trans ?_
  interval_cases j <;> rfl

omit l same in
/-- A byte that is zero. -/
private theorem byte_zero {a : Word} (zero : m a = 0) : readLE m a 1 = 0#64 := by
  simp only [readLE]
  rw [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero _, zero]
  rfl

/-- The hash functions are loaded. -/
theorem hash_program : HashProgram hashShared tls thread m where
  hash160 := {
    code := fun k => by cases k; exact image_loaded l same (by decide +kernel)
    sha := {
      methods := fun k => by cases k <;> exact image_loaded l same (by decide +kernel)
      block := {
        code := block_loaded l same (by simp [fields]) (by decide) (by decide)
        table := low_shown (by unfold Low; decide) (by decide)
        tableFixed := kept_low (by unfold Low; decide)
        tableValue := rounds_loaded l same }
      move := move_loaded l same
      cpu := low_shown (by unfold Low; decide) (by decide)
      cpuFixed := kept_low (by unfold Low; decide)
      noAVX2 := byte_zero (cpu_loaded l same (j := 0) (by decide))
      noSHA := byte_zero (cpu_loaded l same (j := 1) (by decide)) }
    ripemd := {
      methods := fun k => by cases k <;> exact image_loaded l same (by decide +kernel)
      block := {
        code := block_loaded l same (by simp [fields]) (by decide) (by decide)
        table := low_shown (by unfold Low; decide) (by decide)
        tableFixed := kept_low (by unfold Low; decide)
        tableValue := orders_loaded l same }
      move := move_loaded l same } }
  sha1 := {
    methods := fun k => by cases k <;> exact image_loaded l same (by decide +kernel)
    block := block_loaded l same (by simp [fields]) (by decide) (by decide)
    move := move_loaded l same
    cpu := low_shown (by unfold Low; decide) (by decide)
    cpuFixed := kept_low (by unfold Low; decide)
    noAVX2 := byte_zero (cpu_loaded l same (j := 2) (by decide))
    noSHA := byte_zero (cpu_loaded l same (j := 3) (by decide))
    fips := low_shown (by unfold Low; decide) (by decide)
    fipsFixed := kept_low (by unfold Low; decide)
    noFips := byte_zero (part_loaded l same (s := .image 0xfeabc6 #[0]) (j := 0)
      (by simp [fields]) (by unfold Low; decide) (by decide) (by decide) (by decide)) }
  slot := low_shown (by unfold Low; decide) (by decide)
  slotFixed := kept_low (by unfold Low; decide)
  routine := word_of fun j lt => part_loaded l same (s := .field 0xf000 thread) (by simp [fields])
    (by unfold Low; decide) (by decide) (by decide) lt

end

end BtcLean.Impl.ISA.X86.Model
