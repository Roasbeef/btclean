import BtcLean.Impl.ISA.RV64.CoreHashLoaded
import BtcLean.Impl.ISA.RV64.CoreParsersPlaced

/-!
  # The loaded image has the linked parsers of libsecp256k1

  The image of a spend has the four parsers that VerifyScript calls, the functions that they
  call and their constants at their linked addresses.

  Checked claims:
  * `parsers_loaded`: the memory of the loaded caller has the code and the constants of the
    parsers, and its permissions fit them.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash.Loaded

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment interval)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Tape (Pool Program look worth)
open CoreSpend (SecpService)
open CoreSecp

variable {m : Memory} {empty : Bool} {sig pk : List UInt8}

/-- A function that a parser calls is in executable memory. -/
private theorem called (small : pk.length ≤ 10000) {c : Reflect.CodeNumeral}
    (listed : c ∈ parserCodes) (place : 0x60000 ≤ c.base ∧ c.base + c.size ≤ 0x1000000) :
    Mapped (BitVec.ofNat 64 c.base) c.bytes (memory (thrown (cached (hashed m))) empty sig pk) ∧
      Span permissions.executable (BitVec.ofNat 64 c.base) c.bytes.size := by
  have size : c.bytes.size = c.size := Array.size_ofFn
  have base : (BitVec.ofNat 64 c.base).toNat = c.base := by
    rw [BitVec.toNat_ofNat]
    omega
  refine ⟨fun j lt => ?_, ?_⟩
  · rw [size] at lt
    refine (parsed_byte small (List.mem_append_left _ (List.mem_map_of_mem listed)) lt).trans ?_
    rw [getElem!_pos _ _ (by rwa [size])]
    simp only [Reflect.CodeNumeral.bytes, Array.getElem_ofFn]
    rfl
  · rw [size]
    exact interval (by omega) fun x lo hi =>
      ⟨by omega, by omega, .inr ⟨c, List.mem_append_right _ listed, by omega, by omega⟩⟩

/-- The code of the parsers is the code of the image. -/
private theorem key_code : ecPubkeyParseCode.bytes = SecpService.key.image :=
  Array.toList_inj.mp (by decide +kernel)

private theorem compact_code :
    ecdsaSignatureParseCompactCode.bytes = SecpService.compact.image :=
  Array.toList_inj.mp (by decide +kernel)

private theorem normalize_code :
    ecdsaSignatureNormalizeCode.bytes = SecpService.normalize.image :=
  Array.toList_inj.mp (by decide +kernel)

private theorem xonly_code : xonlyPubkeyParseCode.bytes = XOnly.Service.parse.code :=
  Array.toList_inj.mp (by decide +kernel)

/-- A parser itself is in executable memory. -/
private theorem entered (small : pk.length ≤ 10000) (k : SecpService) {c : Reflect.CodeNumeral}
    (base : BitVec.ofNat 64 c.base = k.base) (bytes : c.bytes = k.image) :
    Mapped (BitVec.ofNat 64 c.base) c.bytes (memory (thrown (cached (hashed m))) empty sig pk) ∧
      Span permissions.executable (BitVec.ofNat 64 c.base) c.bytes.size := by
  rw [base, bytes]
  have found := (curve (m := thrown (cached (hashed m))) (empty := empty) (sig := sig)
    small).code k
  exact ⟨found.1, found.2.2⟩

/-- A constant word of a parser. -/
private theorem constant_word (small : pk.length ≤ 10000) {a v : Word}
    (listed : (a, v) ∈ parserWords) :
    readLE (memory (thrown (cached (hashed m))) empty sig pk) a 8 = v := by
  have byte (j : Nat) (lt : j < 8) := parsed_byte (m := m) (empty := empty) (sig := sig) small
    (s := .field a v) (List.mem_append_right _
      (List.mem_map_of_mem (f := fun w : Word × Word => Segment.field w.1 w.2) listed)) lt
  simp only [Segment.field, word] at byte
  simp only [readLE, byte 0 (by decide), byte 1 (by decide), byte 2 (by decide),
    byte 3 (by decide), byte 4 (by decide), byte 5 (by decide), byte 6 (by decide),
    byte 7 (by decide)]
  bv_decide

/-- The canary pointer and the canary. -/
private def symbols (m : Memory) : Nat → Word
  | 0 => 0x6028
  | 1 => readLE m 0x6028 8
  | _ => 0

/-- A constant word of the image. -/
private def held (off : Nat) : Tape.Content → Bool
  | .addr b v => b.beq 0 && parserWords.contains (BitVec.ofNat 64 off, BitVec.ofNat 64 v)
  | _ => false

/-- A table with the one address of a symbol. -/
private def single (row : List Tape.Content) (b : Nat) : Bool :=
  match row with
  | [.addr b' v] => b'.beq b && v.beq 0
  | _ => false

private theorem single_eq {row : List Tape.Content} {b : Nat} (h : single row b = true) :
    row = [.addr b 0] := by
  unfold single at h
  split at h
  · rw [Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, Nat.eq_of_beq_eq_true h.2]
  · contradiction

/-- The tables that the image has: the canary, the canary pointer and the constants. -/
private def known (e : Pool) : Bool :=
  if e.base = 35 then decide (e.offset = 0) && single e.row 36
  else decide (e.base = 0) &&
    if e.offset = 0xd04a98 then single e.row 35
    else decide (0x60000 ≤ e.offset ∧ e.offset + 8 * e.row.length ≤ 0x1000000 ∧
        e.offset % 8 = 0) &&
      (List.range e.row.length).all fun k => (e.row[k]?.map (held (e.offset + 8 * k))).getD false

/-- A memory with the constants and the canary pointer of the image has each known table. -/
private theorem table {mem : Memory} (pointer_at : readLE mem (BitVec.ofNat 64 0xd04a98) 8 = 0x6028)
    (words_at : ∀ a v, (a, v) ∈ parserWords → readLE mem a 8 = v) {e : Pool}
    (ok : known e = true) :
    (Span (fun x => permissions.readable x ∧ ¬permissions.writable x) (e.address (symbols mem))
        (8 * e.row.length) ∧ (e.address (symbols mem)).toNat % 8 = 0) ∧
      ∀ (k : Nat) (c : Tape.Content), e.row[k]? = some c →
        readLE mem (e.address (symbols mem) + BitVec.ofNat 64 (8 * k)) 8 =
          worth (symbols mem) c := by
  have fixed {a : Word} {n : Nat} (place : 0 < a.toNat ∧ a.toNat + n ≤ 0x17470 ∨
      0x60000 ≤ a.toNat ∧ a.toNat + n ≤ 0x1000000) :
      Span (fun x => permissions.readable x ∧ ¬permissions.writable x) a n :=
    interval (by omega) fun x lo hi => by
      refine ⟨.inl ⟨by omega, by omega⟩, fun write => ?_⟩
      rcases write with ⟨low, high⟩ | ⟨low, high⟩ <;> omega
  obtain ⟨base, off, row⟩ := e
  unfold known at ok
  dsimp only at ok
  split at ok
  · rename_i canary
    rw [Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨rfl, words⟩ := ok
    subst canary
    obtain rfl := single_eq words
    have at_ : (⟨35, 0, [.addr 36 0]⟩ : Pool).address (symbols mem) = 0x6028 := rfl
    refine ⟨⟨at_ ▸ fixed (.inl (by decide)), at_ ▸ by decide⟩, fun k c found => ?_⟩
    cases k with
    | succ k => cases found
    | zero =>
      cases found
      have value : worth (symbols mem) (.addr 36 0) = readLE mem 0x6028 8 := BitVec.add_zero _
      rw [value, at_]
      rfl
  rw [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨rfl, ok⟩ := ok
  have at_ (row : List Tape.Content) :
      (⟨0, off, row⟩ : Pool).address (symbols mem) = BitVec.ofNat 64 off := by
    change 0 + BitVec.ofNat 64 off = _
    exact BitVec.zero_add _
  have number (small : off < 2 ^ 64) : (BitVec.ofNat 64 off).toNat = off :=
    (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt small)
  split at ok
  · rename_i pointer
    obtain rfl := single_eq ok
    have below : off < 2 ^ 64 := by omega
    refine ⟨?_, fun k c found => ?_⟩
    · dsimp only
      rw [at_, number below]
      exact ⟨fixed (.inr ⟨by omega, by simp only [List.length_singleton]; omega⟩), by omega⟩
    · cases k with
      | succ k => cases found
      | zero =>
        cases found
        have value : worth (symbols mem) (.addr 35 0) = 0x6028 := rfl
        rw [value, at_, Nat.mul_zero, BitVec.add_zero, pointer]
        exact pointer_at
  rw [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨low, high, even⟩, words⟩ := ok
  have below : off < 2 ^ 64 := by omega
  refine ⟨?_, fun k c found => ?_⟩
  · dsimp only
    rw [at_, number below]
    exact ⟨fixed (.inr ⟨by omega, by omega⟩), even⟩
  · dsimp only at found
    have lt := (List.getElem?_eq_some_iff.mp found).1
    have one := List.all_eq_true.mp words k (List.mem_range.mpr lt)
    rw [found] at one
    change held (off + 8 * k) c = true at one
    unfold held at one
    split at one
    · rename_i b v
      rw [Bool.and_eq_true] at one
      obtain rfl := Nat.eq_of_beq_eq_true one.1
      rw [at_, ← BitVec.ofNat_add]
      refine (words_at _ _ (List.contains_iff_mem.mp one.2)).trans ?_
      have value : worth (symbols mem) (.addr 0 v) = 0 + BitVec.ofNat 64 v := rfl
      rw [value]
      exact (BitVec.zero_add _).symm
    · contradiction

/-- A program whose functions and tables the image has is loaded. -/
private theorem loaded (small : pk.length ≤ 10000) {P : Program}
    (texts : ∀ c ∈ P.texts,
      Mapped (BitVec.ofNat 64 c.base) c.bytes (memory (thrown (cached (hashed m))) empty sig pk) ∧
        Span permissions.executable (BitVec.ofNat 64 c.base) c.bytes.size)
    (tables : P.pools.all known = true) :
    ∃ g, P.Loaded g (memory (thrown (cached (hashed m))) empty sig pk) ∧
      P.Permitted g permissions := by
  have each (e : Pool) (mem : e ∈ P.pools) :=
    table (mem := memory (thrown (cached (hashed m))) empty sig pk)
      (field (a := 0xd04a98) (j := imageIndex 0xd04a98) small rfl (by decide))
      (fun _ _ listed => constant_word small listed) (List.all_eq_true.mp tables e mem)
  have null : ¬permissions.readable 0 := by
    change ¬((0 < (0 : Word).toNat ∧ _) ∨ _)
    decide
  exact ⟨_, ⟨fun c mem => (texts c mem).1, fun e mem => (each e mem).2⟩,
    ⟨null, fun c mem => (texts c mem).2⟩, fun e mem => (each e mem).1⟩

private theorem key_loaded (small : pk.length ≤ 10000) :
    ∃ g, keyProgram.Loaded g (memory (thrown (cached (hashed m))) empty sig pk) ∧
      keyProgram.Permitted g permissions := by
  have texts : keyProgram.texts = [ecPubkeyParseCode, feImplSetB32ModCode, geSetXoVarCode,
      pubkeySaveCode, feMulInnerCode, feSqrInnerCode, feSqrtCode, feImplNormalizeCode,
      feImplNormalizeVarCode, feImplNormalizesToZeroCode] := rfl
  refine loaded small (fun c mem => ?_) (by decide +kernel)
  rw [texts] at mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact entered small .key (c := ecPubkeyParseCode) (by decide +kernel) key_code
  · exact called small (c := feImplSetB32ModCode) (by simp [parserCodes]) (by decide)
  · exact called small (c := geSetXoVarCode) (by simp [parserCodes]) (by decide)
  · exact called small (c := pubkeySaveCode) (by simp [parserCodes]) (by decide)
  · exact called small (c := feMulInnerCode) (by simp [parserCodes]) (by decide)
  · exact called small (c := feSqrInnerCode) (by simp [parserCodes]) (by decide)
  · exact called small (c := feSqrtCode) (by simp [parserCodes]) (by decide)
  · exact called small (c := feImplNormalizeCode) (by simp [parserCodes]) (by decide)
  · exact called small (c := feImplNormalizeVarCode) (by simp [parserCodes]) (by decide)
  · exact called small (c := feImplNormalizesToZeroCode) (by simp [parserCodes]) (by decide)

private theorem compact_loaded (small : pk.length ≤ 10000) :
    ∃ g, compactProgram.Loaded g (memory (thrown (cached (hashed m))) empty sig pk) ∧
      compactProgram.Permitted g permissions := by
  refine loaded small (fun c mem => ?_) (by decide +kernel)
  simp only [compactProgram, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact entered small .compact (c := ecdsaSignatureParseCompactCode) (by decide +kernel)
      compact_code
  · exact called small (by simp [parserCodes]) (by decide)

private theorem normalize_loaded (small : pk.length ≤ 10000) :
    ∃ g, normalizeProgram.Loaded g (memory (thrown (cached (hashed m))) empty sig pk) ∧
      normalizeProgram.Permitted g permissions := by
  refine loaded small (fun c mem => ?_) (by decide +kernel)
  simp only [normalizeProgram, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact entered small .normalize (c := ecdsaSignatureNormalizeCode) (by decide +kernel)
      normalize_code
  · exact called small (by simp [parserCodes]) (by decide)

private theorem xonly_loaded (small : pk.length ≤ 10000) :
    ∃ g, xonlyProgram.Loaded g (memory (thrown (cached (hashed m))) empty sig pk) ∧
      xonlyProgram.Permitted g permissions := by
  have texts : xonlyProgram.texts = [xonlyPubkeyParseCode, feImplSetB32ModCode, geSetXoVarCode,
      pubkeySaveCode, feMulInnerCode, feSqrInnerCode, feSqrtCode, feImplNormalizeCode,
      feImplNormalizeVarCode, feImplNormalizesToZeroCode] := rfl
  refine loaded small (fun c mem => ?_) (by decide +kernel)
  rw [texts] at mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have base : BitVec.ofNat 64 xonlyPubkeyParseCode.base = XOnly.Service.parse.base := by
      decide +kernel
    rw [base, xonly_code]
    have found := (xonlyCode (m := thrown (cached (hashed m))) (empty := empty) (sig := sig)
      small).code .parse
    exact ⟨found.1, found.2.2⟩
  · exact called small (c := feImplSetB32ModCode) (by simp [parserCodes]) (by decide)
  · exact called small (c := geSetXoVarCode) (by simp [parserCodes]) (by decide)
  · exact called small (c := pubkeySaveCode) (by simp [parserCodes]) (by decide)
  · exact called small (c := feMulInnerCode) (by simp [parserCodes]) (by decide)
  · exact called small (c := feSqrInnerCode) (by simp [parserCodes]) (by decide)
  · exact called small (c := feSqrtCode) (by simp [parserCodes]) (by decide)
  · exact called small (c := feImplNormalizeCode) (by simp [parserCodes]) (by decide)
  · exact called small (c := feImplNormalizeVarCode) (by simp [parserCodes]) (by decide)
  · exact called small (c := feImplNormalizesToZeroCode) (by simp [parserCodes]) (by decide)

/-- The memory of the loaded caller has the code and the constants of the parsers. -/
theorem parsers_loaded (small : pk.length ≤ 10000) :
    ParsersLoaded permissions (memory (thrown (cached (hashed m))) empty sig pk) :=
  ⟨key_loaded small, compact_loaded small, normalize_loaded small, xonly_loaded small⟩

end BtcLean.Impl.ISA.RV64.CoreScriptHash.Loaded
