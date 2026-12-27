import BtcLean.Impl.ISA.RV64.ProgramEntry
import BtcLean.Impl.ISA.RV64.SpendProgram

/-!
  # A concrete state for the spend of a witness program on RV64

  The theorems about P2WPKH and P2WSH in btcd assume much about the code, the memory, the
  stack, the Go runtime and the cryptographic library. If two assumptions
  contradicted each other, the theorems would say nothing. Here is one concrete
  state for each witness program of version zero and each witness of one to three
  items of at most 520 bytes.

  Checked claims:
  * The concrete state meets all assumptions about NewEngine and Execute.
-/

namespace BtcLean.Impl.ISA.RV64.Example

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Execute (invoke)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.Runtime
open BtcLean.Impl.ISA.RV64.ScriptHash (checkArea)
open BtcLean.Impl.ISA.RV64.WitnessKeyHash
open BtcLean.Serialize (CountedList encodeElems)
open BtcLean.Script.Sighash (inputCommitments)

set_option maxRecDepth 32768

variable {op : UInt8} {digest : List UInt8} {flags : Script.Flags}

/-- The locking script of an output to a witness program of version zero. -/
def program (op : UInt8) (digest : List UInt8) : List UInt8 := 0 :: op :: digest

/-- The three cached hashes of a transaction. -/
def sums (body : TxBody) : List UInt8 :=
  Sha256.sha256d (encodeElems ((inputCommitments body).map Prod.fst)) ++
    (Sha256.sha256d (encodeElems ((inputCommitments body).map Prod.snd)) ++
      Sha256.sha256d (encodeElems body.outputs.val))

/-- Each hash has 32 bytes. -/
theorem sums_length (body : TxBody) : (sums body).length = 96 := by
  simp [sums, Sha256.sha256d_length]

/-- The transaction of the concrete memory without its witness. -/
def stripped (op : UInt8) (digest : List UInt8) (wit : Wit) : TxBody :=
  Spend.TxRead.body (mem [] (program op digest) wit) tx

/-- The hashes and the bytes after them fit. -/
theorem supplied_full (op : UInt8) (digest : List UInt8) (wit : Wit) :
    (sums (stripped op digest wit) ++ wit.sums.drop 96).length ≤ 256 := by
  have full := wit.full
  rw [List.length_append, sums_length, List.length_drop]
  omega

/-- The witness data of the memory, with the hashes of the transaction. What
`wit` has after the place of the three hashes stays. -/
def supplied (op : UInt8) (digest : List UInt8) (wit : Wit) : Wit :=
  wit.stamp (sums (stripped op digest wit) ++ wit.sums.drop 96) (supplied_full op digest wit)

/-- The concrete memory of a spend of a witness program. -/
abbrev segwitMem (op : UInt8) (digest : List UInt8) (wit : Wit) : Memory :=
  mem [] (program op digest) (supplied op digest wit)

/-- The registers at the entry of NewEngine, for an output of `pay`. The fetcher
is `obj`, of the type `itab`. -/
def fetchRegs (op : UInt8) (flags : Script.Flags) (pay itab obj : Word) (j : Nat) : Word :=
  if j = 1 then 0x10000 else if j = 2 then old + 200 else if j = 8 then pay
  else if j = 9 then itab else if j = 10 then 0x40020000
  else if j = 11 ∨ j = 12 then word (op.toNat + 2) else if j = 13 then tx
  else if j = 15 then (Spend.btcdFlagWord flags).zeroExtend 64
  else if j = 17 then 0x40000500 else if j = 18 then obj else if j = 27 then thread else 0

/-- The registers without a fetcher. -/
abbrev segwitRegs (op : UInt8) (flags : Script.Flags) : Nat → Word := fetchRegs op flags 5000 0 0

/-- The unlocking script is empty. -/
theorem none_short : ([] : List UInt8).length ≤ 10000 := Nat.zero_le _

/-- A witness program is short. -/
theorem program_short (size : digest.length = op.toNat)
    (range : 2 ≤ op.toNat ∧ op.toNat ≤ 40) : (program op digest).length ≤ 10000 := by
  simp only [program, List.length_cons, size]
  omega

private theorem program_parses (size : digest.length = op.toNat)
    (range : 2 ≤ op.toNat ∧ op.toNat ≤ 40) : Spend.Parses (program op digest) :=
  (Spend.parses_cons _ _).mpr ⟨⟨0, []⟩, _, rfl,
    (Spend.parses_cons _ _).mpr ⟨_, _, Execute.programToken size range, Spend.parses_nil⟩⟩

/-- A part of a range of bytes. -/
theorem part {m : Memory} {a : Word} {l : List UInt8} (off n : Nat)
    (held : ∀ i (hi : i < l.length), m (a + word i) = l[i].toBitVec) (fits : off + n ≤ l.length)
    (small : l.length < 2 ^ 64) :
    ShaReply.argument m (a + word off) (word n) = (l.drop off).take n := by
  have size : ((l.drop off).take n).length = n := by
    rw [List.length_take, List.length_drop]
    omega
  refine ShaReply.reads (by rw [size]) (by omega) fun j hj => ?_
  rw [size] at hj
  rw [BitVec.add_assoc, word, word, ← BitVec.ofNat_add]
  refine (held (off + j) (by omega)).trans ?_
  simp

section

variable (size : digest.length = op.toNat) (range : 2 ≤ op.toNat ∧ op.toNat ≤ 40) (wit : Wit)

include size range

private theorem body_eq : Spend.TxRead.body (segwitMem op digest wit) tx = stripped op digest wit :=
  body_stamp none_short (program_short size range) (supplied_full op digest wit)

private theorem held_piece {t : Word × Array (BitVec 8)}
    (at_ : t ∈ spend [] (program op digest) (supplied op digest wit)) :
    Mapped t.1 t.2 (segwitMem op digest wit) :=
  (spend_mapped none_short (program_short size range) at_).1

/-- The bytes of a part of the spend. -/
theorem bytes_at {a : Word} {l : List UInt8}
    (at_ : (a, octets l) ∈ spend [] (program op digest) (supplied op digest wit)) :
    ∀ i (hi : i < l.length), segwitMem op digest wit (a + word i) = l[i].toBitVec :=
  fun _ hi => octet (held_piece size range wit at_) hi

/-- The cached hashes are those of the transaction. -/
theorem cached_hashes : CachedHashes (fun x => access.readable x ∧ Input x)
  (segwitMem op digest wit)
    0x40000500 (stripped op digest wit) := by
  have total := sums_length (stripped op digest wit)
  have held (i : Nat) (hi : i < (sums (stripped op digest wit)).length) :
      segwitMem op digest wit (0x40000500 + word i) =
        (sums (stripped op digest wit))[i].toBitVec :=
    (bytes_at size range wit (a := 0x40000500)
      (l := sums (stripped op digest wit) ++ wit.sums.drop 96)
      (by simp [spend, supplied, Wit.stamp]) i (by rw [List.length_append]; omega)).trans
      (by rw [List.getElem_append_left hi])
  have a := part 0 32 held (by omega) (by omega)
  have b := part 32 32 held (by omega) (by omega)
  have c := part 64 32 held (by omega) (by omega)
  have len := Sha256.sha256d_length
  refine ⟨(high_input (by decide) (by decide)).mono fun _ input => ⟨trivial, input⟩, ?_, ?_, ?_⟩
  · refine (by simpa [word] using a : _ = _).trans ?_
    simp [sums, len]
  · refine (show _ = _ from b).trans ?_
    simp [sums, len]
  · refine (show _ = _ from c).trans ?_
    rw [sums, ← List.append_assoc, List.drop_left' (by simp [len]),
      List.take_of_length_le (len _).le]

/-- The words of the three witness headers. -/
theorem header_word {i : Nat} (hi : i < 9) : readLE (segwitMem op digest wit)
    (0x40000400 + BitVec.ofNat 64 (8 * i)) 8 =
      ([0x40001000, BitVec.ofNat 64 wit.sig.length, BitVec.ofNat 64 wit.sig.length,
        0x40002000, BitVec.ofNat 64 wit.key.length, BitVec.ofNat 64 wit.key.length,
        0x40003000, BitVec.ofNat 64 wit.script.length,
        BitVec.ofNat 64 wit.script.length] : List Word)[i] := by
  have at_ : ((0x40000400 : Word), Pinned.words [0x40001000, BitVec.ofNat 64 wit.sig.length,
      BitVec.ofNat 64 wit.sig.length, 0x40002000, BitVec.ofNat 64 wit.key.length,
      BitVec.ofNat 64 wit.key.length, 0x40003000, BitVec.ofNat 64 wit.script.length,
      BitVec.ofNat 64 wit.script.length]) ∈ spend [] (program op digest) (supplied op digest wit)
        := by
    simp [spend, supplied, Wit.stamp]
  exact Pinned.read_words (held_piece size range wit at_) hi

/-- The concrete state meets the common assumptions about NewEngine and
Execute, with or without a fetcher. -/
theorem programBase {pay : UInt64} {itab obj : Word} (few : 0 < wit.count.val)
    (rules : flags.p2sh = true ∧ flags.witness = true) {other : Tx}
    {coins : List TxOut} (body : other.body = stripped op digest wit)
    (amount : ∃ out, coins[0]? = some out ∧ out.value = pay) :
    ProgramBase access Live Input respond arena.strict
      (hashes [] (program op digest) (supplied op digest wit)) silent silent
      0x10000 0x1000 64 0x1000 32 0x1000 0x1000 op wit.count
      (segwitMem op digest wit) (fetchRegs op flags pay.toBitVec itab obj)
      old 0x10000 0x40000400 (word wit.count) (arguments none_short (program_short size range))
        digest flags
      ⟨coins, 0, other⟩ := by
  have one := none_short
  have most := wit.count.isLt
  have two := program_short size range
  have total : (program op digest).length = op.toNat + 2 := by
    simp [program, size]
  have start := started one two (wit := supplied op digest wit)
  obtain ⟨ours, theirs⟩ := script_spans one two
  have span : Span Input tx 64 := high_input (by decide) (by decide)
  have record := fun i (hi : i < 12) => input_word one two (wit := supplied op digest wit) hi
  exact {
    top := rfl
    even := (by decide : (0x10000 : Word) &&& ~~~1 = 0x10000 ∧ (0x10000 : Word) &&& ~~~1 = 0x10000)
    mask := by
      change ((Spend.btcdFlagWord flags).zeroExtend 64).truncate 32 = _
      simp
    rules := rules
    caches := ⟨.none silent.bare rfl, by change (0x40000500 : Word) ≠ 0; decide⟩
    size := ⟨by change (0x40020000 : Word) ≠ 0; decide, by
      rw [show (0 :: op :: digest).length = op.toNat + 2 from total]; rfl⟩
    hash := size
    range := range
    unlockAt := parse_input one two ours (fun _ => unlocking_byte one two) one Spend.parses_nil
    lockAt := by
      have parsed := parse_input one two (wit := supplied op digest wit) theirs
        (fun _ => locking_byte one two) two (program_parses size range)
      rw [total] at parsed
      exact parsed
    setup := setup one two
    parser := parser one two
    builder := builder one two
    lookup := code_live one two (by pick_image)
    guard := ⟨⟨(by decide : (thread + 16).toNat % 8 = 0),
      readable (a := thread + 16) (by decide)⟩, by
      change (readLE _ (thread + 16) 8).toNat < _
      rw [guard_zero one two]
      decide⟩
    stack := stack one two
    free := free
    source := ⟨readable (a := tx) (by decide), (by decide : tx.toNat % 8 = 0),
      span.mono fun _ => .inl,
      off_frame span (by decide) (by decide)⟩
    observed := witness_fields one two
    objects := objects start
    apart := fun vm pair t via =>
      have h := pair_within start via
      ⟨arena_clear h.1, arena_clear h.2.1⟩
    allocations := allocations start
    inputs := fun x input => ⟨.inl input, input.off (by decide) (by decide)⟩
    script := ⟨theirs, readable theirs.1⟩
    spans := spans one two
    aligned := aligned one two
    sized := sized one two
    body := (body_eq size range wit).trans body.symm
    held := by
      change readLE _ (Spend.TxRead.entry _ (tx + 8) 0 + _) 8 = _ ∧
        readLE _ (Spend.TxRead.entry _ (tx + 8) 0 + _) 8 = _ ∧
        readLE _ (Spend.TxRead.entry _ (tx + 8) 0 + _) 8 = _
      rw [entry_in one two]
      exact ⟨record 8 (by decide), record 9 (by decide), record 10 (by decide)⟩
    witness := ⟨high_input (by decide) (by change 0x40000400 + _ ≤ 0x50000000; omega),
      readable (by change 0x40000400 + _ ≤ 2 ^ 64; omega), by decide⟩
    hashes := by
      rw [show Tx.body _ = stripped op digest wit from body]
      exact cached_hashes size range wit
    amount := by
      obtain ⟨out, at_, value⟩ := amount
      simp [Script.SpendContext.amount, at_, value, fetchRegs]
    tools := tools one two
    handlers := handlers one two
    verify := verify one two
    dup := code_linked one two (by pick_image)
    program := verify_tools one two
    serves := witness_tools one two
    images := images one two
    depths := depths
    deep := by decide
    services := services.1
    concats := (services (unlocking := []) (locking := []) (wit := .none)).2 }

/-- The concrete state meets all assumptions about NewEngine and Execute. -/
theorem programEntry {cost : Nat} (few : 0 < wit.count.val) (enough : cost ≤ 0x7f0000)
    (rules : flags.p2sh = true ∧ flags.witness = true) {other : Tx}
    {coins : List TxOut} (body : other.body = stripped op digest wit)
    (amount : ∃ out, coins[0]? = some out ∧ out.value = 5000) :
    ProgramEntry access Live Input respond arena.strict
      (hashes [] (program op digest) (supplied op digest wit)) silent silent
      0x10000 0x1000 64 0x1000 32 0x1000 0x1000 op wit.count
      cost (segwitMem op digest wit) (segwitRegs op flags)
      old 0x10000 0x40000400 (word wit.count) (arguments none_short (program_short size range))
        digest flags
      ⟨coins, 0, other⟩ where
  toProgramBase := programBase size range wit few rules body amount
  bare := rfl
  later vm pair main alt s ret := by
    obtain ⟨_, allocated, -, last, ok⟩ := ret
    obtain ⟨ready, left⟩ := world none_short (program_short size range) Spend.parses_nil allocated
      last ok
    exact ⟨ready, enough.trans left,
      GoBump.strict_cached usable.1 (lt_of_lt_of_le (by decide) left)⟩

/-- The inputs of the transaction. -/
theorem inputs_eq : (stripped op digest wit).inputs.val =
    [Spend.TxRead.input (segwitMem op digest wit) 0x40000200] := by
  rw [← body_eq size range wit]
  exact inputs_list none_short (program_short size range)

end

/-- The transaction of the concrete memory. Its input has the given witness. -/
def segwitSpending (op : UInt8) (digest : List UInt8) (wit : Wit) (held : WitnessStack)
    (some_ : held.NonEmpty) : Tx :=
  .segwit (stripped op digest wit).version
    ⟨[⟨Spend.TxRead.input (segwitMem op digest wit) 0x40000200, held⟩], by simp⟩
    (stripped op digest wit).outputs (stripped op digest wit).lockTime
    ⟨_, List.mem_singleton_self _, some_⟩

/-- The body of this transaction. -/
theorem spending_body {op : UInt8} {digest : List UInt8} {wit : Wit} {held : WitnessStack}
    {some_ : held.NonEmpty} (size : digest.length = op.toNat)
    (range : 2 ≤ op.toNat ∧ op.toNat ≤ 40) :
    (segwitSpending op digest wit held some_).body = stripped op digest wit := by
  have eq : (⟨[Spend.TxRead.input (segwitMem op digest wit) 0x40000200], by simp⟩ :
      CountedList TxIn) = (stripped op digest wit).inputs :=
    Subtype.ext (inputs_eq size range wit).symm
  change TxBody.mk _ _ _ _ = _
  simp only [List.map_cons, List.map_nil]
  rw [eq]

end BtcLean.Impl.ISA.RV64.Example
