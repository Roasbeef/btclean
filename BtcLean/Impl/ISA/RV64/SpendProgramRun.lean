import BtcLean.Impl.ISA.RV64.ProgramSpend
import BtcLean.Impl.ISA.RV64.SpendProgram

/-!
  # The assumptions of the P2WPKH theorem hold together on RV64

  The theorem about P2WPKH in btcd assumes much about the code, the memory, the
  stack, the Go runtime and the cryptographic library. If two assumptions
  contradicted each other, the theorem would say nothing. Here is one concrete
  state for each signature, each key and each hash. It meets all assumptions.

  Checked claims:
  * The concrete state meets all assumptions about NewEngine and Execute.
  * Started in this state, btcd answers as the Script rule. No assumption about
    the memory, the stack or the runtime is left.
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

variable {digest sig key : List UInt8} {flags : Script.Flags}

/-- The locking script of a P2WPKH output. -/
def program (digest : List UInt8) : List UInt8 := 0 :: 0x14 :: digest

/-- The three cached hashes of a transaction. -/
def sums (body : TxBody) : List UInt8 :=
  Sha256.sha256d (encodeElems ((inputCommitments body).map Prod.fst)) ++
    (Sha256.sha256d (encodeElems ((inputCommitments body).map Prod.snd)) ++
      Sha256.sha256d (encodeElems body.outputs.val))

/-- Each hash has 32 bytes. -/
theorem sums_length (body : TxBody) : (sums body).length = 96 := by
  simp [sums, Sha256.sha256d_length]

/-- A signature and a key, with empty hashes. -/
def items (short : sig.length ≤ 520 ∧ key.length ≤ 520) : Wit where
  count := 2
  sig := sig
  key := key
  sums := List.replicate 96 0
  sigShort := short.1
  keyShort := short.2
  full := List.length_replicate

/-- The transaction of the concrete memory without its witness. -/
def stripped (digest : List UInt8) (short : sig.length ≤ 520 ∧ key.length ≤ 520) : TxBody :=
  Spend.TxRead.body (mem [] (program digest) (items short)) tx

/-- The witness data of the memory, with the hashes of the transaction. -/
def supplied (digest : List UInt8) (short : sig.length ≤ 520 ∧ key.length ≤ 520) : Wit :=
  (items short).stamp (sums (stripped digest short)) (sums_length _)

/-- The concrete memory of a P2WPKH spend. -/
abbrev segwitMem (digest : List UInt8) (short : sig.length ≤ 520 ∧ key.length ≤ 520) : Memory :=
  mem [] (program digest) (supplied digest short)

/-- The registers at the entry of NewEngine. -/
def segwitRegs (flags : Script.Flags) (j : Nat) : Word :=
  if j = 1 then 0x10000 else if j = 2 then old + 200 else if j = 8 then 5000
  else if j = 10 then 0x40020000 else if j = 11 ∨ j = 12 then 22 else if j = 13 then tx
  else if j = 15 then (Spend.btcdFlagWord flags).zeroExtend 64
  else if j = 17 then 0x40000500 else if j = 27 then thread else 0

private theorem none_short : ([] : List UInt8).length ≤ 10000 := Nat.zero_le _

private theorem program_short (size : digest.length = 20) : (program digest).length ≤ 10000 := by
  simp [program, size]

private theorem program_parses (size : digest.length = 20) : Spend.Parses (program digest) := by
  have read : Script.Token.read 0x14 digest = some (⟨0x14, digest⟩, []) := by
    simp [Script.Token.read, Script.Token.directPushLength, Script.Token.lengthFieldSize,
      Serialize.decodeBitVecLE, size, List.take_of_length_le, List.drop_of_length_le]
  exact (Spend.parses_cons _ _).mpr ⟨⟨0, []⟩, _, rfl,
    (Spend.parses_cons _ _).mpr ⟨_, _, read, Spend.parses_nil⟩⟩

/-- A part of a range of bytes. -/
private theorem part {m : Memory} {a : Word} {l : List UInt8} (off n : Nat)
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

variable (size : digest.length = 20) (short : sig.length ≤ 520 ∧ key.length ≤ 520)

include size

private theorem body_eq : Spend.TxRead.body (segwitMem digest short) tx = stripped digest short :=
  body_stamp none_short (program_short size) (sums_length _)

private theorem held_piece {t : Word × Array (BitVec 8)}
    (at_ : t ∈ spend [] (program digest) (supplied digest short)) :
    Mapped t.1 t.2 (segwitMem digest short) :=
  (spend_mapped none_short (program_short size) at_).1

private theorem bytes_at {a : Word} {l : List UInt8}
    (at_ : (a, octets l) ∈ spend [] (program digest) (supplied digest short)) :
    ∀ i (hi : i < l.length), segwitMem digest short (a + word i) = l[i].toBitVec :=
  fun _ hi => octet (held_piece size short at_) hi

/-- The cached hashes are those of the transaction. -/
theorem cached_hashes : CachedHashes (fun x => access.readable x ∧ Input x) (segwitMem digest short)
    0x40000500 (stripped digest short) := by
  have held := bytes_at size short (a := 0x40000500) (l := sums (stripped digest short))
    (by simp [spend, supplied, Wit.stamp])
  have total := sums_length (stripped digest short)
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

/-- The words of the two witness headers. -/
private theorem header_word {i : Nat} (hi : i < 6) : readLE (segwitMem digest short)
    (0x40000400 + BitVec.ofNat 64 (8 * i)) 8 =
      ([0x40001000, BitVec.ofNat 64 sig.length, BitVec.ofNat 64 sig.length,
        0x40002000, BitVec.ofNat 64 key.length, BitVec.ofNat 64 key.length] : List Word)[i] := by
  have at_ : ((0x40000400 : Word), Pinned.words [0x40001000, BitVec.ofNat 64 sig.length,
      BitVec.ofNat 64 sig.length, 0x40002000, BitVec.ofNat 64 key.length,
      BitVec.ofNat 64 key.length]) ∈ spend [] (program digest) (supplied digest short) := by
    simp [spend, supplied, Wit.stamp, items]
  exact Pinned.read_words (held_piece size short at_) hi

/-- The concrete state meets all assumptions about NewEngine and Execute. -/
theorem programEntry (rules : flags.p2sh = true ∧ flags.witness = true) {other : Tx}
    {coins : List TxOut} (body : other.body = stripped digest short)
    (amount : ∃ out, coins[0]? = some out ∧ out.value = 5000) :
    ProgramEntry access Live Input respond arena.strict
      (hashes [] (program digest) (supplied digest short)) silent silent
      0x10000 0x1000 64 0x1000 32 0x1000 0x1000 (segwitMem digest short) (segwitRegs flags)
      old 0x10000 0x40000400 2 (arguments none_short (program_short size)) digest flags
      ⟨coins, 0, other⟩ := by
  have one := none_short
  have two := program_short size
  have total : (program digest).length = 22 := by simp [program, size]
  have start := started one two (wit := supplied digest short)
  obtain ⟨ours, theirs⟩ := script_spans one two
  have span : Span Input tx 64 := high_input (by decide) (by decide)
  have record := fun i (hi : i < 12) => input_word one two (wit := supplied digest short) hi
  exact {
    top := rfl
    even := (by decide : (0x10000 : Word) &&& ~~~1 = 0x10000 ∧ (0x10000 : Word) &&& ~~~1 = 0x10000)
    mask := by
      change ((Spend.btcdFlagWord flags).zeroExtend 64).truncate 32 = _
      simp
    rules := rules
    caches := ⟨rfl, by change (0x40000500 : Word) ≠ 0; decide, rfl⟩
    size := ⟨by change (0x40020000 : Word) ≠ 0; decide, by
      rw [show (0 :: 0x14 :: digest).length = 22 from total]; rfl⟩
    hash := size
    unlockAt := parse_input one two ours (fun _ => unlocking_byte one two) one Spend.parses_nil
    lockAt := by
      have parsed := parse_input one two (wit := supplied digest short) theirs
        (fun _ => locking_byte one two) two (program_parses size)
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
    body := (body_eq size short).trans body.symm
    held := by
      change readLE _ (Spend.TxRead.entry _ (tx + 8) 0 + _) 8 = _ ∧
        readLE _ (Spend.TxRead.entry _ (tx + 8) 0 + _) 8 = _ ∧
        readLE _ (Spend.TxRead.entry _ (tx + 8) 0 + _) 8 = _
      rw [entry_in one two]
      exact ⟨record 8 (by decide), record 9 (by decide), record 10 (by decide)⟩
    witness := ⟨high_input (by decide) (by decide), readable (by decide), by decide⟩
    hashes := by
      rw [show Tx.body _ = stripped digest short from body]
      exact cached_hashes size short
    amount := by
      obtain ⟨out, at_, value⟩ := amount
      simp [Script.SpendContext.amount, at_, value, segwitRegs]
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
    concats := (services (unlocking := []) (locking := []) (wit := .none)).2
    later := fun vm pair main alt s ret => by
      obtain ⟨_, allocated, -, last, ok⟩ := ret
      obtain ⟨ready, left⟩ := world one two Spend.parses_nil allocated last ok
      exact ⟨ready, program_room.trans left,
        GoBump.strict_cached usable.1 (lt_of_lt_of_le (by decide) left)⟩ }

private theorem inputs_eq : (stripped digest short).inputs.val =
    [Spend.TxRead.input (segwitMem digest short) 0x40000200] := by
  rw [← body_eq size short]
  exact inputs_list none_short (program_short size)

end

/-- The transaction of the concrete memory. Its input has the two witness
items. -/
def segwitSpending (digest : List UInt8) (short : sig.length ≤ 520 ∧ key.length ≤ 520) : Tx :=
  .segwit (stripped digest short).version
    ⟨[⟨Spend.TxRead.input (segwitMem digest short) 0x40000200,
      ⟨[⟨sig, by omega⟩, ⟨key, by omega⟩], by simp⟩⟩], by simp⟩
    (stripped digest short).outputs (stripped digest short).lockTime
    ⟨_, List.mem_singleton_self _, by simp [WitnessStack.NonEmpty]⟩

/-- btcd's NewEngine and Execute, started in the concrete state, answer as the
Script rule for every signature and key of at most 520 bytes. No assumption
about the memory, the stack or the runtime is left. -/
theorem runs_program {coin : Coin} (size : digest.length = 20)
    (short : sig.length ≤ 520 ∧ key.length ≤ 520)
    (rules : flags.p2sh = true ∧ flags.witness = true) (yes : Script.castToBool digest = true)
    (pays : coin.output.scriptPubKey.code.val = program digest)
    (amount : coin.output.value = 5000) :
    ∃ vm pair main alt s,
      ReturnedProgram access Live respond old vm pair main alt (segwitRegs flags)
        (segwitMem digest short) 0x40010000 (word 0) digest.length s ∧
      Served access (library arena) (fun t => t.pc = 0x10000 ∧ t.regs 2 = old + 200 ∧
        (t.regs 10 == 0) = Script.scriptCheck flags [coin] 0 (segwitSpending digest short))
        (invoke s 0x10000) := by
  have list := inputs_eq size short
  have body : (segwitSpending digest short).body = stripped digest short := by
    have eq : (⟨[Spend.TxRead.input (segwitMem digest short) 0x40000200], by simp⟩ :
        CountedList TxIn) = (stripped digest short).inputs := Subtype.ext list.symm
    change TxBody.mk _ _ _ _ = _
    simp only [List.map_cons, List.map_nil]
    rw [eq]
  have h := programEntry size short rules (coins := [coin].map Coin.output) body
    ⟨coin.output, rfl, amount⟩
  rw [← responds]
  have words := fun i (hi : i < 6) => header_word size short hi
  have item (a : Word) (l : List UInt8) (lo : 0x40000000 ≤ a.toNat)
      (hi : a.toNat + 520 ≤ 0x40010000) (small : l.length ≤ 520)
      (at_ : (a, octets l) ∈ spend [] (program digest) (supplied digest short)) :
      Span Input a l.length ∧ Span access.readable a l.length ∧
        ∀ i (hi : i < l.length), segwitMem digest short (a + word i) = l[i].toBitVec :=
    ⟨high_input (le_trans (by decide) lo) (by omega), readable (by omega),
      bytes_at size short at_⟩
  exact agree_witnessKeyHash (sigPtr := 0x40001000) (keyPtr := 0x40002000)
    (sigCap := sig.length) (keyCap := key.length) (sig := sig) (key := key) h
    (by rw [body, list]; rfl)
    (by rw [body, list]; rfl) rfl
    (input_script none_short (program_short size)) pays rfl yes
    ⟨by simpa using words 0 (by decide), words 1 (by decide), words 2 (by decide)⟩
    ⟨by simpa [word] using words 3 (by decide), words 4 (by decide), words 5 (by decide)⟩
    (item _ _ (by decide) (by decide) short.1 (by simp [spend, supplied, Wit.stamp, items]))
    (item _ _ (by decide) (by decide) short.2 (by simp [spend, supplied, Wit.stamp, items]))
    short ⟨⟨le_rfl, by omega⟩, le_rfl, by omega⟩

end BtcLean.Impl.ISA.RV64.Example
