import BtcLean.Impl.ISA.RV64.CoreCacheLoaded
import BtcLean.Impl.ISA.RV64.CoreShortHash.Program

/-!
  # The block functions of the hashes in the concrete memory on RV64

  The loader of the P2SH proofs has the methods of the hash objects. The caller
  supplies the block functions, the pointer to the one of SHA-256 and the tables
  of the padding at their linked addresses.

  Checked claims:
  * `hash_program`: this memory has the code and the constants of the proofs
    about the hash functions, whatever else the caller puts under the parts.
  * `hashed_kept`: the parts leave the caller's own objects and the
    transaction alone.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash.Loaded

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment interval)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.Sha (slice)
open BtcLean.Impl.ISA.Core (ShortHash)
open CoreSha256 (transformSlot guardSlot padTable)

set_option maxRecDepth 65536

variable {m : Memory} {empty : Bool} {sig pk : List UInt8} {a x v : Word}

/-- The segment with the bytes of a block function. -/
def codeSegment (c : Reflect.CodeNumeral) : Segment :=
  ⟨BitVec.ofNat 64 c.base, c.size, fun i => BitVec.ofNat 8 (c.code >>> (8 * i))⟩

/-- The table of the padding: the byte 0x80 and 63 zeros. -/
def padBytes : Array (BitVec 8) := #[0x80] ++ Array.replicate 63 0

/-- The tables of the padding. Each of the three hashes has its own one. -/
def padTables : List Word := [0x9b1810, 0x9b1850, padTable]

/-- The block functions and their data in the order of their addresses. -/
def hashParts : List Segment := blockCodes.map codeSegment ++
  padTables.map (.image · padBytes) ++ [.field transformSlot 6691628]

/-- The functions that the parsers of libsecp256k1 call, and their constants. -/
def parsedParts : List Segment :=
  parserCodes.map codeSegment ++ parserWords.map fun w => .field w.1 w.2

/-- The caller's memory with these parts and with the parts of the parsers. -/
def hashed (m : Memory) : Memory :=
  Segment.loadWith (Segment.loadWith m parsedParts) hashParts

/-- The parts of the parsers do not overlap. -/
private theorem parsedOrdered : Segment.ordered 0 parsedParts = true := by decide +kernel

/-- Their addresses. -/
private def parsedRanges : List (Nat × Nat) :=
  parsedParts.map fun s => (s.start.toNat, s.start.toNat + s.size)

private theorem parsedFree : Free parsedRanges := by decide +kernel

/-- The other parts are elsewhere. -/
private theorem parsedAlone :
    throwParts.all (misses parsedRanges) = true ∧ cachingParts.all (misses parsedRanges) = true ∧
      hashParts.all (misses parsedRanges) = true := by decide +kernel

/-- The parts of the parsers lie in the low part of the memory. -/
private theorem parsedPlace : ∀ s ∈ parsedParts,
    0x60000 ≤ s.start.toNat ∧ s.start.toNat + s.size ≤ 0x1000000 := by decide +kernel

/-- The parts do not overlap. -/
private theorem hashOrdered : Segment.ordered 0 hashParts = true := by decide +kernel

/-- Their addresses. -/
private def hashRanges : List (Nat × Nat) :=
  hashParts.map fun s => (s.start.toNat, s.start.toNat + s.size)

private theorem hashFree : Free hashRanges := by decide +kernel

/-- The parts of an exception and of the checker with a cache are elsewhere. -/
private theorem hashAlone :
    throwParts.all (misses hashRanges) = true ∧ cachingParts.all (misses hashRanges) = true := by
  decide +kernel

/-- All parts lie in the low part of the memory. -/
private theorem hashPlace : ∀ s ∈ hashParts,
    0x60000 ≤ s.start.toNat ∧ s.start.toNat + s.size ≤ 0x1000000 := by decide +kernel

/-- The stack, the script objects and the transaction stay as they are. -/
theorem hashed_kept (away : x.toNat < 0x60000 ∨ 0x1000000 ≤ x.toNat) : hashed m x = m x := by
  have outside {ls : List Segment} (place : ∀ s ∈ ls,
      0x60000 ≤ s.start.toNat ∧ s.start.toNat + s.size ≤ 0x1000000) :
      ∀ s ∈ ls, s.size ≤ (x - s.start).toNat := fun s listed => by
    have := place s listed
    rw [BitVec.toNat_sub]
    omega
  exact (Segment.outsideWith (outside hashPlace)).trans
    (Segment.outsideWith (outside parsedPlace))

/-- Each part is in memory after the loader has run. -/
private theorem part (small : pk.length ≤ 10000) {s : Segment} (listed : s ∈ hashParts) {j : Nat}
    (lt : j < s.size) :
    memory (thrown (cached (hashed m))) empty sig pk (s.start + word j) = s.byte j := by
  have place := hashPlace _ listed
  have at_ : (s.start + word j).toNat = s.start.toNat + j := by
    rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have range := List.mem_map_of_mem (f := fun s : Segment =>
    (s.start.toNat, s.start.toNat + s.size)) listed
  have away {ls : List Segment} (all : ls.all (misses hashRanges) = true) {t : Segment}
      (other : t ∈ ls) : t.size ≤ (s.start + word j - t.start).toNat := by
    have := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp all t other) _ range)
    dsimp only at this
    rw [BitVec.toNat_sub, at_]
    omega
  exact (free_of hashFree small range (at_ ▸ Nat.le_add_right _ _)
    (at_ ▸ Nat.add_lt_add_left lt _)).trans ((Segment.outsideWith fun t => away hashAlone.1).trans
      ((Segment.outsideWith fun t => away hashAlone.2).trans
        (Segment.installedWith hashOrdered listed j lt)))

/-- A listed word has its value. -/
private theorem word_part (small : pk.length ≤ 10000) (listed : Segment.field a v ∈ hashParts) :
    readLE (memory (thrown (cached (hashed m))) empty sig pk) a 8 = v := by
  have byte (j : Nat) (lt : j < 8) := part (m := m) (empty := empty) (sig := sig) small listed lt
  simp only [Segment.field, word] at byte
  simp only [readLE, byte 0 (by decide), byte 1 (by decide), byte 2 (by decide),
    byte 3 (by decide), byte 4 (by decide), byte 5 (by decide), byte 6 (by decide),
    byte 7 (by decide)]
  bv_decide

/-- Each part of the parsers is in memory after the loader has run. -/
theorem parsed_byte (small : pk.length ≤ 10000) {s : Segment} (listed : s ∈ parsedParts) {j : Nat}
    (lt : j < s.size) :
    memory (thrown (cached (hashed m))) empty sig pk (s.start + word j) = s.byte j := by
  have place := parsedPlace _ listed
  have at_ : (s.start + word j).toNat = s.start.toNat + j := by
    rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have range := List.mem_map_of_mem (f := fun s : Segment =>
    (s.start.toNat, s.start.toNat + s.size)) listed
  have away {ls : List Segment} (all : ls.all (misses parsedRanges) = true) {t : Segment}
      (other : t ∈ ls) : t.size ≤ (s.start + word j - t.start).toNat := by
    have := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp all t other) _ range)
    dsimp only at this
    rw [BitVec.toNat_sub, at_]
    omega
  exact (free_of parsedFree small range (at_ ▸ Nat.le_add_right _ _)
    (at_ ▸ Nat.add_lt_add_left lt _)).trans ((Segment.outsideWith fun t => away parsedAlone.1).trans
      ((Segment.outsideWith fun t => away parsedAlone.2.1).trans
        ((Segment.outsideWith fun t => away parsedAlone.2.2).trans
          (Segment.installedWith parsedOrdered listed j lt))))

/-- A linked block function is in executable memory. -/
theorem block_loaded (small : pk.length ≤ 10000) {c : Reflect.CodeNumeral} (listed : c ∈ blockCodes)
    (place : 0x60000 ≤ c.base ∧ c.base + c.size ≤ 0x1000000) :
    c.Loaded permissions (memory (thrown (cached (hashed m))) empty sig pk) := by
  have size : c.bytes.size = c.size := Array.size_ofFn
  have base : (BitVec.ofNat 64 c.base).toNat = c.base := by
    rw [BitVec.toNat_ofNat]
    omega
  refine ⟨fun j lt => ?_, ?_⟩
  · rw [size] at lt
    refine (part small (List.mem_append_left _
      (List.mem_append_left _ (List.mem_map_of_mem listed))) lt).trans ?_
    rw [getElem!_pos _ _ (by rwa [size])]
    simp only [Reflect.CodeNumeral.bytes, Array.getElem_ofFn]
    rfl
  · rw [size]
    exact interval (by omega) fun x lo hi =>
      ⟨by omega, by omega, .inr ⟨c, List.mem_append_left _ listed, by omega, by omega⟩⟩

/-- A table of the padding has its bytes. -/
private theorem table_bytes (small : pk.length ≤ 10000) (listed : a ∈ padTables) :
    slice (memory (thrown (cached (hashed m))) empty sig pk) a 64 =
      0x80 :: List.replicate 63 0 := by
  have byte (j : Nat) (lt : j < 64) := part (m := m) (empty := empty) (sig := sig) small
    (s := .image a padBytes) (List.mem_append_left _
      (List.mem_append_right _ (List.mem_map_of_mem (f := (Segment.image · padBytes)) listed))) lt
  refine (congrArg List.ofFn (funext fun j => congrArg UInt8.ofBitVec (byte j j.isLt))).trans ?_
  change List.ofFn (fun j : Fin 64 => UInt8.ofBitVec padBytes[j.val]!) = _
  decide +kernel

/-- An address of the low part of the memory is not on the stack. -/
private theorem lowFixed {n : Nat} (place : 0x282d4 ≤ a.toNat ∧ a.toNat + n ≤ 0x1000000 ∨
    a.toNat + n ≤ 0x17470) : Fixed permissions.writable (a, n) := by
  rintro x hit (⟨lo, hi⟩ | ⟨lo, -⟩) <;>
  · simp only [Hits] at hit
    bv_omega

/-- The memory has the code and the constants of the SHA-256 proofs. -/
private theorem sha_program (small : pk.length ≤ 10000) :
    CoreSha256.Program permissions 0x6028 (memory (thrown (cached (hashed m))) empty sig pk) where
  methods k := by
    cases k with
    | construct => exact hashServices small .construct
    | write => exact hashServices small .write
    | finalize => exact hashServices small .finalize
    | reset => exact hashServices small .reset
    | count => exact hashServices small .count
    | output => exact hashServices small .output
  transform := block_loaded small (by simp [blockCodes]) (by decide)
  pointer := ⟨by decide, readable (by decide)⟩
  pointerFixed := lowFixed (.inl (by decide))
  pointerValue := word_part small (by simp [hashParts])
  slot := ⟨by decide, readable (by decide)⟩
  slotFixed := lowFixed (.inl (by decide))
  slotValue := field (j := imageIndex guardSlot) small rfl (by decide)
  guard := ⟨by decide, readable (by decide)⟩
  guardFixed := lowFixed (.inr (by decide))
  table := ⟨by decide, readable (by decide)⟩
  tableFixed := lowFixed (.inl (by decide))
  tableValue := table_bytes small (by simp [padTables])
  low x h := by
    rcases h with h | h | h <;> omega

/-- The methods of SHA-1 and RIPEMD-160. -/
private theorem shortServices (small : pk.length ≤ 10000) (k : CoreShortHash.Service)
    (h : ShortHash) : Mapped (k.base h) (k.code h) (memory m empty sig pk) ∧
      TextAccess permissions (k.base h) (k.code h).size := by
  have listed : (parts empty pk)[imageIndex (k.base h)]? =
      some (.image (k.base h) (k.code h)) := by
    cases k <;> cases h <;> rfl
  have ok : (k.base h).toNat % 2 = 0 ∧ 0x60000 ≤ (k.base h).toNat ∧
      (k.base h).toNat + (k.code h).size ≤ 0x1000000 := by
    cases k <;> cases h <;> decide +kernel
  refine ⟨image small listed ?_, executable ?_ ok⟩
  · cases k <;> cases h <;> decide +kernel
  · cases k <;> cases h <;> simp [codes, CoreShortHash.Service.base, CoreShortHash.Service.code,
      CoreEval.Code.base, CoreEval.Code.image]

/-- The memory has the code and the constants of the proofs about the hash
functions. -/
theorem hash_program (small : pk.length ≤ 10000) (h : ShortHash) :
    CoreShortHash.Program h permissions 0x6028
      (memory (thrown (cached (hashed m))) empty sig pk) where
  common := sha_program small
  methods k := by
    cases h <;> exact shortServices small k _
  block := by
    cases h
    · exact block_loaded (c := CoreRipemd160.transformCode) small (by simp [blockCodes])
        (by decide)
    · exact block_loaded (c := CoreSha1.transformCode) small (by simp [blockCodes]) (by decide)
  table := by
    cases h <;> exact ⟨by decide, readable (by decide)⟩
  tableFixed := by
    cases h <;> exact lowFixed (.inl (by decide))
  tableValue := by
    cases h <;> exact table_bytes small (by simp [padTables])

end BtcLean.Impl.ISA.RV64.CoreScriptHash.Loaded
