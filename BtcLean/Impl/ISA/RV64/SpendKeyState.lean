import BtcLean.Impl.ISA.RV64.SpendSegwitState
import BtcLean.Impl.ISA.RV64.SpendTaproot

/-!
  # A concrete state for a Taproot key spend on RV64

  The theorem about the Taproot key spend in btcd assumes much about the code,
  the memory, the stack, the Go runtime and the BIP340 package. If two
  assumptions contradicted each other, the theorem would say nothing. Here is
  one concrete state for each output key, each signature of at most 520 bytes
  and each annex of at most 520 bytes.

  The caller passes no fetcher. The hash type of the signature must therefore
  not be ANYONECANPAY.

  Checked claims:
  * The concrete state meets all assumptions about NewEngine and Execute.
-/

namespace BtcLean.Impl.ISA.RV64.Example

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.Runtime
open BtcLean.Impl.ISA.RV64.WitnessKeyPath
open BtcLean.Impl.ISA.Taproot (Given WitnessLast parsed parsed_long parsed_other parsed_short)
open BtcLean.Serialize (CountedList)
open BtcLean.Script.Sighash (inputCommitments)
open BtcLean.Script.Sighash.Taproot
open BtcLean.Script.Taproot (annex?)

set_option maxRecDepth 32768

variable {key sig : List UInt8} {annex : Option (List UInt8)} {flags : Script.Flags}

/-- The locking script of a Taproot output. -/
def keyLock (key : List UInt8) : List UInt8 := 0x51 :: 0x20 :: key

/-- The eight cached hashes of a transaction. The key spend reads the last
five. The first three belong to version zero. -/
def keySums (body : TxBody) (outs : List TxOut) : List UInt8 :=
  List.replicate 96 0 ++ (shaPrevouts (inputCommitments body) ++
    (shaSequences (inputCommitments body) ++ (shaOutputs body.outputs.val ++
      (shaScriptPubKeys outs ++ shaAmounts outs))))

private theorem sha_size {l : List UInt8} : (Sha256.sha256 l).length = 32 := Sha256.sha256_length _

/-- Each hash has 32 bytes. -/
theorem keySums_length (body : TxBody) (outs : List TxOut) : (keySums body outs).length = 256 := by
  simp [keySums, shaPrevouts, shaSequences, shaOutputs, shaScriptPubKeys, shaAmounts, sha_size]

/-- The last five hashes of the cache at 0x40000500. -/
def Summed (m : Memory) (body : TxBody) (outs : List TxOut) : Prop :=
  ShaReply.argument m (0x40000500 + 96) 32 = shaPrevouts (inputCommitments body) ∧
    ShaReply.argument m (0x40000500 + 128) 32 = shaSequences (inputCommitments body) ∧
    ShaReply.argument m (0x40000500 + 160) 32 = shaOutputs body.outputs.val ∧
    ShaReply.argument m (0x40000500 + 192) 32 = shaScriptPubKeys outs ∧
    ShaReply.argument m (0x40000500 + 224) 32 = shaAmounts outs

private theorem summed {m : Memory} {body : TxBody} {outs : List TxOut}
    (held : ∀ i (hi : i < (keySums body outs).length),
      m (0x40000500 + word i) = (keySums body outs)[i].toBitVec) : Summed m body outs := by
  have total := keySums_length body outs
  have get (off : Nat) (fits : off + 32 ≤ 256) := part off 32 held (by omega) (by omega)
  refine ⟨(get 96 (by decide)).trans ?_, (get 128 (by decide)).trans ?_,
    (get 160 (by decide)).trans ?_, (get 192 (by decide)).trans ?_,
    (get 224 (by decide)).trans ?_⟩
  all_goals simp [keySums, List.drop_append, List.drop_eq_nil_of_le,
    shaPrevouts, shaSequences, shaOutputs, shaScriptPubKeys, shaAmounts, sha_size]

/-- The witness of a key spend: the signature and at most one annex. -/
def keyItems (sig : List UInt8) (annex : Option (List UInt8)) : List (List UInt8) :=
  sig :: annex.toList

/-- The witness data in the memory, with empty hashes. -/
def keyWit (short : sig.length ≤ 520) (small : ∀ a ∈ annex, a.length ≤ 520) : Wit where
  count := annex.elim 1 fun _ => 2
  sig := sig
  key := annex.getD []
  script := []
  sums := []
  sigShort := short
  keyShort := by cases annex <;> simp_all
  scriptShort := by simp
  full := by simp

/-- The transaction of the concrete memory without its witness. -/
def keyBody (key : List UInt8) (wit : Wit) : TxBody :=
  Spend.TxRead.body (mem [] (keyLock key) wit) tx

/-- The witness data of the memory, with the hashes of the transaction and of
the spent outputs. -/
def keySupplied (key : List UInt8) (outs : List TxOut) (wit : Wit) : Wit :=
  wit.stamp (keySums (keyBody key wit) outs) (keySums_length _ _).le

/-- The concrete memory of a Taproot key spend. -/
abbrev keyMem (key : List UInt8) (outs : List TxOut) (wit : Wit) : Memory :=
  mem [] (keyLock key) (keySupplied key outs wit)

/-- The heap has enough room for Execute. -/
theorem key_room (annex : Option (List UInt8)) :
    arena.strict.charge 9 + arena.strict.charge 24 + keyCost arena.strict 600 annex ≤ 0x7f0000 := by
  have less : (Taproot.annexChoice 0 annex).length ≤ 1 := by
    cases annex <;> simp [Taproot.annexChoice]
  have cost := Nat.mul_le_mul_left (Taproot.annexCost arena.strict 600) less
  have rest : arena.strict.charge 9 + arena.strict.charge 24 + (arena.strict.charge 72 +
      (Taproot.buildCost arena.strict 600 + (arena.strict.charge 32 + (arena.strict.charge 64 +
        Taproot.annexCost arena.strict 600 * 1 + Taproot.bodyCost arena.strict 600) + 600) +
          arena.strict.charge 24)) ≤ 0x7f0000 := by decide +kernel
  exact (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right
      (Nat.add_le_add_left cost _) _) _) _) _) _) _) _).trans rest

/-- A signature whose last byte is no ANYONECANPAY type has no such type. -/
theorem parsed_all {kind : UInt8} {body : List UInt8} (h : parsed key sig = some (kind, body))
    (whole : ∀ t, sig[64]? = some t → anyoneCanPay t = false) : anyoneCanPay kind = false := by
  by_cases short : sig.length = 64
  · rw [parsed_short short] at h
    split at h
    · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
      decide
    cases h
  by_cases long : sig.length = 65
  · rw [parsed_long long] at h
    split at h
    · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
      exact whole _ (List.getElem?_eq_getElem _)
    cases h
  rw [parsed_other short long] at h
  cases h

section

variable (size : key.length = 32) (wit : Wit) (outs : List TxOut)

include size

/-- The locking script is short. -/
theorem keyLock_short : (keyLock key).length ≤ 10000 := by
  simp [keyLock, size]

private theorem lock_parses : Spend.Parses (keyLock key) :=
  (Spend.parses_cons _ _).mpr ⟨⟨0x51, []⟩, _, rfl,
    (Spend.parses_cons _ _).mpr ⟨_, _, Execute.programToken (op := 0x20) size (by decide),
      Spend.parses_nil⟩⟩

private theorem key_body : Spend.TxRead.body (keyMem key outs wit) tx = keyBody key wit :=
  body_stamp none_short (keyLock_short size) (keySums_length _ _).le

private theorem key_piece {t : Word × Array (BitVec 8)}
    (at_ : t ∈ spend [] (keyLock key) (keySupplied key outs wit)) :
    Mapped t.1 t.2 (keyMem key outs wit) :=
  (spend_mapped none_short (keyLock_short size) at_).1

private theorem key_bytes {a : Word} {l : List UInt8}
    (at_ : (a, octets l) ∈ spend [] (keyLock key) (keySupplied key outs wit)) :
    ∀ i (hi : i < l.length), keyMem key outs wit (a + word i) = l[i].toBitVec :=
  fun _ hi => octet (key_piece size wit outs at_) hi

/-- The cached hashes are those of the transaction and of the spent outputs. -/
theorem key_hashes : Summed (keyMem key outs wit) (keyBody key wit) outs :=
  summed (key_bytes size wit outs (a := 0x40000500) (l := keySums (keyBody key wit) outs)
    (by simp [spend, keySupplied, Wit.stamp]))

private theorem key_word {i : Nat} (hi : i < 9) : readLE (keyMem key outs wit)
    (0x40000400 + BitVec.ofNat 64 (8 * i)) 8 =
      ([0x40001000, BitVec.ofNat 64 wit.sig.length, BitVec.ofNat 64 wit.sig.length,
        0x40002000, BitVec.ofNat 64 wit.key.length, BitVec.ofNat 64 wit.key.length,
        0x40003000, BitVec.ofNat 64 wit.script.length,
        BitVec.ofNat 64 wit.script.length] : List Word)[i] := by
  have at_ : ((0x40000400 : Word), Pinned.words [0x40001000, BitVec.ofNat 64 wit.sig.length,
      BitVec.ofNat 64 wit.sig.length, 0x40002000, BitVec.ofNat 64 wit.key.length,
      BitVec.ofNat 64 wit.key.length, 0x40003000, BitVec.ofNat 64 wit.script.length,
      BitVec.ofNat 64 wit.script.length]) ∈ spend [] (keyLock key) (keySupplied key outs wit) := by
    simp [spend, keySupplied, Wit.stamp]
  exact Pinned.read_words (key_piece size wit outs at_) hi

end

private theorem seen {a : Word} {n : Nat} (lo : 0x30000000 ≤ a.toNat)
    (hi : a.toNat + n ≤ 0x50000000) : Span (fun x => access.readable x ∧ Input x) a n :=
  (high_input lo hi).mono fun _ input => ⟨trivial, input⟩

/-- The arguments of verifyTaprootKeySpend describe the spend, for every memory
that holds these parts. -/
private theorem args_of {m : Memory} {other : Tx} {coin : TxOut} (size : key.length = 32)
    (short : sig.length ≤ 520) (small : ∀ a ∈ annex, a.length ≤ 520)
    (whole : ∀ t, sig[64]? = some t → anyoneCanPay t = false)
    (lock : ∀ i (hi : i < (keyLock key).length),
      m (0x40020000 + word i) = (keyLock key)[i].toBitVec)
    (signature : ∀ i (hi : i < sig.length), m (0x40001000 + word i) = sig[i].toBitVec)
    (ptr : readLE m 0x40000400 8 = 0x40001000)
    (len : readLE m (0x40000400 + 8) 8 = word sig.length)
    (cap : readLE m (0x40000400 + 16) 8 = word sig.length)
    (spans : Spend.TxRead.Spans (fun x => access.readable x ∧ Input x) m tx)
    (lined : Spend.TxRead.Aligned m tx) (one : Spend.TxRead.count m (tx + 8) = 1)
    (first : Spend.TxRead.entry m (tx + 8) 0 = 0x40000200)
    (paid : Spend.TxRead.entry m (tx + 32) 0 = 0x40000300)
    (pays : Spend.TxRead.count m (0x40000300 + 8) = 34)
    (last : WitnessLast (fun x => access.readable x ∧ Input x) m 0x40000200 (keyItems sig annex))
    (body : other.body = Spend.TxRead.body m tx)
    (sums : Summed m other.body [coin]) :
    Taproot.KeySpend access Input m (asked m (segwitRegs 0x20 flags) 0x40000400)
      ⟨[coin], 0, other⟩ (keyItems sig annex) key sig 600 := by
  have wide : (keyLock key).length = 34 := by simp [keyLock, size]
  rw [body] at sums
  obtain ⟨prevouts, sequences, outputs, scripts, amounts⟩ := sums
  exact {
    keyAt := {
      size := by rw [size]; rfl
      room := by rw [size]; change 32 ≤ (word 34 + -2 : Word).toNat; decide
      span := by rw [size]; exact seen (a := 0x40020000 + 2) (by decide) (by decide)
      bytes := by
        rw [size]
        refine (part 2 32 lock (by omega) (by omega)).trans ?_
        exact List.take_of_length_le size.le }
    sigAt := {
      size := len
      room := by
        change _ ≤ (readLE _ (0x40000400 + 16) 8).toNat
        rw [cap, word, BitVec.toNat_ofNat]
        omega
      span := by
        change Span _ (readLE _ 0x40000400 8) _
        rw [ptr]
        exact seen (by decide) (by change 0x40001000 + _ ≤ _; omega)
      bytes := by
        change ShaReply.argument _ (readLE _ 0x40000400 8) _ = _
        rw [ptr]
        exact ShaReply.reads rfl (by omega) signature }
    short := ⟨by omega, by omega⟩
    full := fun _ => by change (0x40020000 + 2 : Word) ≠ 0; decide
    cache := rfl
    tx := spans
    lined := lined
    index := ⟨rfl, by change 0 < Spend.TxRead.count m (tx + 8); rw [one]; decide⟩
    body := body
    witnessAt := by
      change WitnessLast _ m (Spend.TxRead.entry m (tx + 8) 0) _
      rw [first]
      exact last
    annex := fun a here => by
      have bound : a.length ≤ 520 := by
        obtain ⟨-, last, -⟩ := (Script.Taproot.annex?_eq_some_iff _ _).mp here
        rcases List.mem_cons.mp (List.mem_of_getLast? last) with rfl | mem
        · exact short
        · exact small a (Option.mem_toList.mp mem)
      have := CompactSize.encode_length_le (UInt64.ofNat a.length)
      rw [Script.Sighash.serializeScriptCode, List.length_append]
      omega
    given := fun kind rest found => by
      have all := parsed_all found whole
      exact {
        tx := spans
        lined := lined
        index := ⟨rfl, by change 0 < Spend.TxRead.count _ (tx + 8); rw [one]; decide⟩
        type := by change kind.toUInt32.toBitVec = _; simp
        spent := one.symm
        every := fun _ => ⟨by change (0x40000500 : Word) ≠ 0; decide,
          seen (a := 0x40000500 + 96) (by decide) (by decide),
          prevouts, amounts, scripts,
          sequences⟩
        outputs := fun _ _ => ⟨by change (0x40000500 : Word) ≠ 0; decide,
          seen (a := 0x40000500 + 160) (by decide) (by decide), outputs⟩
        prev := fun yes => absurd yes (by rw [all]; decide)
        single := fun _ _ => by
          change Spend.TxRead.count _ (Spend.TxRead.entry _ (tx + 32) 0 + 8) < _
          rw [paid, pays]
          decide
        most := by decide } }

section

variable (size : key.length = 32) (short : sig.length ≤ 520)
  (small : ∀ a ∈ annex, a.length ≤ 520) (outs : List TxOut)

include size

private theorem last_item : WitnessLast (fun x => access.readable x ∧ Input x)
    (keyMem key outs (keyWit short small)) 0x40000200 (keyItems sig annex) := by
  have one := none_short
  have two := keyLock_short size
  have record := fun i (hi : i < 12) =>
    input_word one two (wit := keySupplied key outs (keyWit short small)) hi
  have words := fun i (hi : i < 9) => key_word size (keyWit short small) outs hi
  cases annex with
  | none => exact {
      count := record 9 (by decide)
      fits := by change 24 * 1 < _; decide
      aligned := fun two => absurd two (by change ¬2 ≤ 1; decide)
      header := fun two => absurd two (by change ¬2 ≤ 1; decide)
      item := fun _ two => absurd two (by change ¬2 ≤ 1; decide)
      place := fun _ two => absurd two (by change ¬2 ≤ 1; decide) }
  | some a =>
    have bound : a.length ≤ 520 := small a rfl
    have last : Taproot.lastItem (keyMem key outs (keyWit short small)) 0x40000200
        (keyItems sig (some a)) = 0x40000418 := by
      rw [Taproot.lastItem, show readLE _ (0x40000200 + 64) 8 = 0x40000400 from
        record 8 (by decide)]
      rfl
    have ptr : readLE (keyMem key outs (keyWit short small)) 0x40000418 8 = 0x40002000 :=
      words 3 (by decide)
    have len : readLE (keyMem key outs (keyWit short small)) (0x40000418 + 8) 8 = word a.length :=
      words 4 (by decide)
    have cap : readLE (keyMem key outs (keyWit short small)) (0x40000418 + 16) 8 = word a.length :=
      words 5 (by decide)
    have bytes := key_bytes size (keyWit short small) outs (a := 0x40002000) (l := a)
      (by simp [spend, keySupplied, Wit.stamp, keyWit])
    exact {
      count := record 9 (by decide)
      fits := by change 24 * 2 < _; decide
      aligned := fun _ => by rw [last]; decide
      header := fun _ => by rw [last]; exact seen (by decide) (by decide)
      item := fun b _ eq => by
        obtain rfl : a = b := by simpa [keyItems] using eq
        rw [last]
        refine ⟨len, ?_, ?_, ?_⟩
        · rw [cap, word, BitVec.toNat_ofNat]
          omega
        · rw [ptr]
          exact seen (by decide) (by change 0x40002000 + _ ≤ _; omega)
        · rw [ptr]
          exact ShaReply.reads rfl (by omega) bytes
      place := fun _ _ _ _ => by rw [last, ptr]; decide }

/-- The arguments of verifyTaprootKeySpend describe the spend. -/
private theorem key_args {other : Tx} {coin : TxOut}
    (whole : ∀ t, sig[64]? = some t → anyoneCanPay t = false)
    (body : other.body = keyBody key (keyWit short small)) :
    Taproot.KeySpend access Input (keyMem key [coin] (keyWit short small))
      (asked (keyMem key [coin] (keyWit short small)) (segwitRegs 0x20 flags) 0x40000400)
      ⟨[coin], 0, other⟩ (keyItems sig annex) key sig 600 := by
  have one := none_short
  have two := keyLock_short size
  have words := fun i (hi : i < 9) => key_word size (keyWit short small) [coin] hi
  exact args_of size short small whole
    (key_bytes size (keyWit short small) [coin] (a := 0x40020000) (l := keyLock key)
      (by simp [spend]))
    (key_bytes size (keyWit short small) [coin] (a := 0x40001000) (l := sig)
      (by simp [spend, keySupplied, Wit.stamp, keyWit]))
    (by simpa using words 0 (by decide)) (words 1 (by decide)) (words 2 (by decide))
    (spans_of one two (fun lo hi => seen (by omega) (by omega)) fun lo hi =>
      seen (by omega) (by omega))
    (aligned one two) (count_ins one two) (entry_in one two) (entry_out one two)
    ((size_out one two).trans (by simp [keyLock, size])) (last_item size short small [coin])
    (body.trans (key_body size (keyWit short small) [coin]).symm)
    (by rw [body]; exact key_hashes size (keyWit short small) [coin])

/-- The concrete state meets all assumptions about NewEngine and Execute. -/
theorem taprootEntry {other : Tx} {coin : TxOut}
    (whole : ∀ t, sig[64]? = some t → anyoneCanPay t = false)
    (tag : ∀ a ∈ annex, a.head? = some Script.Taproot.annexTag)
    (rules : flags.p2sh = true ∧ flags.witness = true ∧ flags.taproot = true)
    (yes : Script.castToBool key = true)
    (body : other.body = keyBody key (keyWit short small)) :
    KeyEntry access Live Input respond arena.strict 0x10000 0x10000 0x1000 600 600
      (keyMem key [coin] (keyWit short small)) (segwitRegs 0x20 flags) old 0x10000 0x40000400
      (arguments none_short (keyLock_short size)) flags ⟨[coin], 0, other⟩ (keyItems sig annex)
      key sig := by
  have one := none_short
  have two := keyLock_short size
  have wide : (keyLock key).length = 34 := by simp [keyLock, size]
  have start := started one two (wit := keySupplied key [coin] (keyWit short small))
  have ours := (script_spans one two).1
  have theirs := (script_spans one two).2
  have span : Span Input tx 64 := high_input (by decide) (by decide)
  have number : (keySupplied key [coin] (keyWit short small)).count.val =
      (keyItems sig annex).length := by
    cases annex <;> rfl
  have few : (keyItems sig annex).length ≤ 2 := by cases annex <;> simp [keyItems]
  exact {
    top := rfl
    even := (by decide : (0x10000 : Word) &&& ~~~1 = 0x10000 ∧ (0x10000 : Word) &&& ~~~1 = 0x10000)
    mask := by
      change ((Spend.btcdFlagWord flags).zeroExtend 64).truncate 32 = _
      simp
    rules := rules
    cache := by change (0x40000500 : Word) ≠ 0; decide
    fetcher := rfl
    length := ⟨by change (0x40020000 : Word) ≠ 0; decide, by
      rw [show (0x51 :: 0x20 :: key).length = 34 from wide]; rfl⟩
    size := size
    yes := yes
    unlockAt := parse_input one two ours (fun _ => unlocking_byte one two) one Spend.parses_nil
    lockAt := by
      have parsed := parse_input one two (wit := keySupplied key [coin] (keyWit short small)) theirs
        (fun _ => locking_byte one two) two (lock_parses size)
      rw [wide] at parsed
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
    bound := high_input (a := thread + 16) (by decide) (by decide)
    stack := stack one two
    free := free
    source := ⟨readable (a := tx) (by decide), (by decide : tx.toNat % 8 = 0),
      span.mono fun _ => .inl,
      off_frame span (by decide) (by decide)⟩
    observed := by
      rw [← number]
      exact witness_fields one two
    objects := objects start
    apart := fun vm pair t via =>
      have h := pair_within start via
      ⟨arena_clear h.1, arena_clear h.2.1⟩
    allocations := allocations start
    inputs := fun x input => ⟨.inl input, input.off (by decide) (by decide)⟩
    script := theirs
    args := key_args size short small whole body
    table := by
      change readLE _ (Spend.TxRead.entry _ (tx + 8) 0 + 64) 8 = _
      rw [entry_in one two]
      exact input_word one two (i := 8) (by decide)
    rows := seen (by decide) (by change 0x40000400 + _ ≤ _; omega)
    rowsAligned := by decide
    shape := by
      cases annex with
      | none => exact .inl rfl
      | some a =>
        refine .inr ⟨a, rfl, (Script.Taproot.annex?_eq_some_iff _ _).mpr ⟨le_rfl, rfl, tag a rfl⟩⟩
    tools := tools one two
    push := push_code one two
    program := code_linked one two (by pick_image)
    spends := code_linked one two (by pick_image)
    build := taproot_tools one two
    deep := by decide
    steady := responds ▸ Runtime.steady usable
    boxes := responds ▸ Runtime.boxes usable
    later := fun vm pair main alt s ret => by
      obtain ⟨_, allocated, -, last, ok⟩ := ret
      obtain ⟨ready, left⟩ := world one two Spend.parses_nil allocated last ok
      exact ⟨ready, (key_room _).trans left,
        GoBump.strict_cached usable.1 (lt_of_lt_of_le (by decide) left)⟩ }

end

end BtcLean.Impl.ISA.RV64.Example
