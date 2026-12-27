import BtcLean.Impl.ISA.X86.CacheLoadedClass
import BtcLean.Impl.ISA.X86.HashParts

/-!
  # The programs of the hashes in the concrete memory on x86-64

  Checked claims:
  * `sha_program`, `hash_program`: the memory of a Taproot spend has the code
    and the constants of the proofs about the hash functions, with any
    signature cache.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash.Loaded

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core (LoadedCache ShortHash)
open BtcLean.Impl.ISA.Core.Sha (slice)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment interval)
open BtcLean.Impl.ISA.RV64.Reflect (CodeNumeral)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (CheckContext)
open Verify.SequencePool (permissions executable imageIndex readable)
open Wide (Canonical reads user writes)

set_option maxRecDepth 65536

variable {seen : Option LoadedCache} {ctx : CheckContext} {coin : Coin}
  {items : List (List UInt8)} {m : Memory}
  {empty : Bool} {sig pk : List UInt8} {a v : Word} {n : Nat}

/-- The parts of the Taproot rules are elsewhere. -/
private theorem hashTap : tapParts.all (misses hashRanges) = true := by decide +kernel

/-- Each part is in memory after the loader has run. -/
private theorem part (small : pk.length ≤ 10000) {s : Segment} (listed : s ∈ hashParts) {j : Nat}
    (lt : j < s.size) :
    memory (carried (thrown (tapped (cached (hashed m))))) empty sig pk (s.start + word j) =
      s.byte j := by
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
      ((Segment.outsideWith fun t => away hashTap).trans
        ((Segment.outsideWith fun t => away hashAlone.2).trans
          (Segment.installedWith hashOrdered listed j lt))))

/-- A listed word has its value. -/
private theorem word_part (small : pk.length ≤ 10000) (listed : Segment.field a v ∈ hashParts) :
    readLE (memory (carried (thrown (tapped (cached (hashed m))))) empty sig pk) a 8 = v := by
  have byte (j : Nat) (lt : j < 8) := part (m := m) (empty := empty) (sig := sig) small listed lt
  simp only [Segment.field, word] at byte
  simp only [readLE, byte 0 (by decide), byte 1 (by decide), byte 2 (by decide),
    byte 3 (by decide), byte 4 (by decide), byte 5 (by decide), byte 6 (by decide),
    byte 7 (by decide)]
  bv_decide

/-- An address of the low part of the memory can be read. -/
private theorem shown {al : Nat} (aligned : a.toNat % al = 0) (fit : a.toNat + n ≤ 0x90000000) :
    Shown (reads permissions) al (a, n) :=
  ⟨aligned, by
    change UserSpan permissions.readable a n
    exact interval (by omega) fun x _ hi => ⟨by omega, .inl (hi.trans_le fit)⟩⟩

/-- An address above the stack and below the heap is never written. -/
private theorem unwritten (place : 0x2a000 ≤ a.toNat ∧ a.toNat + n ≤ 0x4000000) :
    Fixed (writes permissions) (a, n) := by
  rintro x hit ⟨-, ⟨-, hi⟩ | ⟨lo, -⟩ | ⟨lo, -⟩⟩ <;>
  · change (x - a).toNat < n at hit
    have arena : Verify.SequencePool.arenaStart = 0x20000000000 := rfl
    bv_omega

/-- The stack guard at 0x6028 is never written. -/
private theorem guardUnwritten : Fixed (writes permissions) ((0x6000 : Word) + 40#64, 8) := by
  rintro x hit ⟨-, ⟨-, -, clear⟩ | ⟨lo, -⟩ | ⟨lo, -⟩⟩ <;>
  · change (x - ((0x6000 : Word) + 40#64)).toNat < 8 at hit
    have arena : Verify.SequencePool.arenaStart = 0x20000000000 := rfl
    bv_omega

/-- A linked block function is in executable memory. -/
theorem block_loaded (small : pk.length ≤ 10000) {c : CodeNumeral} (listed : c ∈ blockCodes)
    (place : 0x50000 ≤ c.base ∧ c.base + c.size ≤ 0xc00000) :
    c.Loaded (user permissions)
      (memory (carried (thrown (tapped (cached (hashed m))))) empty sig pk) := by
  have size : c.bytes.size = c.size := Array.size_ofFn
  have base : (BitVec.ofNat 64 c.base).toNat = c.base := by
    rw [BitVec.toNat_ofNat]
    omega
  refine ⟨fun j lt => ?_, ?_⟩
  · rw [size] at lt
    refine (part small (List.mem_append_left _
      (List.mem_append_left _ (List.mem_map_of_mem listed))) lt).trans ?_
    rw [getElem!_pos _ _ (by rwa [size])]
    simp only [CodeNumeral.bytes, Array.getElem_ofFn]
    rfl
  · rw [size]
    exact interval (by omega) fun x lo hi =>
      ⟨show x.toNat < 2 ^ 47 by omega, by omega, by omega⟩

/-- A table of the padding has its bytes. -/
private theorem table_bytes (small : pk.length ≤ 10000) (listed : a ∈ padTables) :
    slice (memory (carried (thrown (tapped (cached (hashed m))))) empty sig pk) a 64 =
      0x80 :: List.replicate 63 0 := by
  have byte (j : Nat) (lt : j < 64) := part (m := m) (empty := empty) (sig := sig) small
    (s := .image a padBytes) (List.mem_append_left _
      (List.mem_append_right _ (List.mem_map_of_mem (f := (Segment.image · padBytes)) listed))) lt
  refine (congrArg List.ofFn (funext fun j => congrArg UInt8.ofBitVec (byte j j.isLt))).trans ?_
  change List.ofFn (fun j : Fin 64 => UInt8.ofBitVec padBytes[j.val]!) = _
  decide +kernel

/-- A word of a loaded table. -/
private theorem table_word {code : Array (BitVec 8)} (loaded : Mapped a code m) (i : Nat)
    (fit : i + 8 ≤ code.size) (short : code.size ≤ 32) :
    readLE m (a + BitVec.ofNat 64 i) 8 =
      readLE (fun x => code[x.toNat]!) (BitVec.ofNat 64 i) 8 := by
  have byte (j : Nat) (lt : j < 8) : m (a + BitVec.ofNat 64 i + BitVec.ofNat 64 j) =
      code[(BitVec.ofNat 64 i + BitVec.ofNat 64 j).toNat]! := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact loaded (i + j) (by omega)
  simp only [readLE, byte 0 (by decide), byte 1 (by decide), byte 2 (by decide),
    byte 3 (by decide), byte 4 (by decide), byte 5 (by decide), byte 6 (by decide),
    byte 7 (by decide)]

/-- The program is linked below the canonical limit. -/
private theorem canonical {b : Word} {k : Nat} (text : UserSpan permissions.executable b k) :
    RV64.Span (fun x => Canonical x ∧ permissions.executable x) b k := by
  refine ⟨text.1, fun j lt => ⟨?_, (text.2 j lt).2⟩⟩
  have := (text.2 j lt).2.2
  exact show BitVec.toNat _ < 2 ^ 47 by omega

/-- The initial words of SHA-256 are in the loader's part. -/
private theorem shaWords (small : pk.length ≤ 10000) :
    Mapped coreAMD64Sha256IVBase coreAMD64Sha256IV (memory m empty sig pk) :=
  image (j := imageIndex coreAMD64Sha256IVBase) small rfl (by decide +kernel)

/-- So are the initial words of the two short hashes. -/
private theorem shortWords (small : pk.length ≤ 10000) :
    Mapped coreAMD64Ripemd160IVBase coreAMD64Ripemd160IV (memory m empty sig pk) :=
  image (j := imageIndex coreAMD64Ripemd160IVBase) small rfl (by decide +kernel)

/-- The memory has the code and the constants of the SHA-256 proofs. -/
theorem sha_program (small : pk.length ≤ 10000) :
    CoreSha256.Program permissions 0x6000 (tapMemory seen ctx coin items empty sig pk) where
  methods k := by
    have all (k : CoreSha.Service) := hashServices (seen := seen) (ctx := ctx) (coin := coin)
      (items := items) (empty := empty) (sig := sig) small k
    cases k with
    | construct => exact ⟨(all .construct).1, canonical (all .construct).2⟩
    | write => exact ⟨(all .write).1, canonical (all .write).2⟩
    | finalize => exact ⟨(all .finalize).1, canonical (all .finalize).2⟩
    | reset => exact ⟨(all .reset).1, canonical (all .reset).2⟩
    | count => exact ⟨(all .count).1, canonical (all .count).2⟩
    | output => exact ⟨(all .output).1, canonical (all .output).2⟩
  transform := block_loaded small (by simp [blockCodes]) (by decide)
  pointer := shown (by decide) (by decide)
  pointerFixed := unwritten (by decide)
  pointerValue := word_part small (by simp [hashParts])
  initial := shown (by decide) (by decide)
  initialFixed := unwritten (by decide)
  initial0 := by
    have := table_word (shaWords (m := carried (revealed seen ctx coin items)) (empty := empty)
      (sig := sig) small) 0 (by decide) (by decide)
    rw [BitVec.add_zero] at this
    exact this.trans (by decide +kernel)
  initial8 := (table_word (shaWords small) 8 (by decide) (by decide)).trans (by decide +kernel)
  initial16 := (table_word (shaWords small) 16 (by decide) (by decide)).trans (by decide +kernel)
  initial24 := (table_word (shaWords small) 24 (by decide) (by decide)).trans (by decide +kernel)
  guard := shown (by decide) (by decide)
  guardFixed := guardUnwritten
  table := shown (by decide) (by decide)
  tableFixed := unwritten (by decide)
  tableValue := table_bytes small (by simp [padTables])

/-- The memory has the code and the constants of the proofs about SHA-1 and
RIPEMD-160. -/
theorem hash_program (small : pk.length ≤ 10000) (h : ShortHash) :
    CoreShortHash.Program h permissions 0x6000 (tapMemory seen ctx coin items empty sig pk) where
  methods k := by
    have curveHash (a : Word) (code : Array (BitVec 8))
        (listed : (Verify.SequencePool.parts pk)[imageIndex a]? = some (.image a code))
        (gap : Core.LongUnlock.Away a code.size)
        (ok : 0x50000 ≤ a.toNat ∧ a.toNat + code.size ≤ 0xc00000) :
        Wide.Loaded permissions ⟨a, code⟩ (tapMemory seen ctx coin items empty sig pk) :=
      ⟨image small listed gap, canonical (executable ok.1 ok.2)⟩
    have more (k : Interpreter.Helper) :
        Wide.Loaded permissions ⟨k.base, k.image⟩ (tapMemory seen ctx coin items empty sig pk) := by
      have one := helpers (m := revealed seen ctx coin items) (empty := empty) (sig := sig) small k
      exact ⟨one.1, canonical one.2⟩
    cases h <;> cases k
    · exact curveHash _ _ rfl (by decide +kernel) (by decide +kernel)
    · exact curveHash _ _ rfl (by decide +kernel) (by decide +kernel)
    · exact curveHash _ _ rfl (by decide +kernel) (by decide +kernel)
    · exact more .sha1Construct
    · exact more .sha1Write
    · exact more .sha1Finalize
  block := by
    cases h
    · exact block_loaded (c := CoreRipemd160.transformCode) small (by simp [blockCodes])
        (by decide)
    · exact block_loaded (c := CoreSha1.transformCode) small (by simp [blockCodes]) (by decide)
  guard := shown (by decide) (by decide)
  guardFixed := guardUnwritten
  initial := shown (by decide) (by decide)
  initialFixed := unwritten (by decide)
  initial0 := by
    have := table_word (shortWords (m := carried (revealed seen ctx coin items)) (empty := empty)
      (sig := sig) small) 0 (by decide) (by decide)
    rw [BitVec.add_zero] at this
    exact this.trans (by decide +kernel)
  initial8 := (table_word (shortWords small) 8 (by decide) (by decide)).trans (by decide +kernel)
  table := by
    cases h <;> exact shown (by decide) (by decide)
  tableFixed := by
    cases h <;> exact unwritten (by decide)
  tableValue := by
    cases h <;> exact table_bytes small (by simp [padTables])

end BtcLean.Impl.ISA.X86.ScriptHash.Loaded
