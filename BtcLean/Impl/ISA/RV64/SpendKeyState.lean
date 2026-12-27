import BtcLean.Impl.ISA.RV64.SpendSegwitState
import BtcLean.Impl.ISA.RV64.SpendTaproot

/-!
  # A concrete memory for a Taproot key spend on RV64

  The theorem about the Taproot key spend in btcd assumes much about the code,
  the memory, the stack, the Go runtime and the BIP340 package. If two
  assumptions contradicted each other, the theorem would say nothing. Here is
  one concrete memory for each output key, each signature of at most 520 bytes
  and each annex of at most 520 bytes. It has room for a fetcher.

  Checked claims:
  * The arguments of the Taproot verifier describe the spend.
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

/-- The bytes at the place of the third witness item. The witness of a key spend
has at most two items, so this place is free for the fetcher of the caller. -/
abbrev Spare := {l : List UInt8 // l.length ≤ 520}

/-- Nothing is there without a fetcher. -/
def Spare.none : Spare := ⟨[], by decide⟩

/-- The witness data in the memory, with empty hashes. -/
def keyWit (short : sig.length ≤ 520) (small : ∀ a ∈ annex, a.length ≤ 520) (extra : Spare) :
    Wit where
  count := annex.elim 1 fun _ => 2
  sig := sig
  key := annex.getD []
  script := extra.val
  sums := []
  sigShort := short
  keyShort := by cases annex <;> simp_all
  scriptShort := extra.property
  full := by simp

/-- The registers at the entry of NewEngine, with the fetcher `obj` of the type
`itab`. Without a fetcher both are zero. -/
abbrev keyRegs (flags : Script.Flags) (itab obj : Word) : Nat → Word :=
  fetchRegs 0x20 flags 5000 itab obj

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
    arena.strict.charge 9 + arena.strict.charge 24 + keyCost arena.strict toll annex ≤
      0x7f0000 := by
  have less : (Taproot.annexChoice 0 annex).length ≤ 1 := by
    cases annex <;> simp [Taproot.annexChoice]
  have cost := Nat.mul_le_mul_left (Taproot.annexCost arena.strict toll) less
  have rest : arena.strict.charge 9 + arena.strict.charge 24 + (arena.strict.charge 72 +
      (Taproot.buildCost arena.strict toll + (arena.strict.charge 32 + (arena.strict.charge 64 +
        Taproot.annexCost arena.strict toll * 1 + Taproot.bodyCost arena.strict toll) + toll) +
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

private theorem key_body : Spend.TxRead.body (keyMem key outs wit) tx = keyBody key wit :=
  body_stamp none_short (keyLock_short size) (keySums_length _ _).le

private theorem key_piece {t : Word × Array (BitVec 8)}
    (at_ : t ∈ spend [] (keyLock key) (keySupplied key outs wit)) :
    Mapped t.1 t.2 (keyMem key outs wit) :=
  (spend_mapped none_short (keyLock_short size) at_).1

/-- A list of the memory lies at its place. -/
theorem key_bytes {a : Word} {l : List UInt8}
    (at_ : (a, octets l) ∈ spend [] (keyLock key) (keySupplied key outs wit)) :
    ∀ i (hi : i < l.length), keyMem key outs wit (a + word i) = l[i].toBitVec :=
  fun _ hi => octet (key_piece size wit outs at_) hi

/-- The cached hashes are those of the transaction and of the spent outputs. -/
theorem key_hashes : Summed (keyMem key outs wit) (keyBody key wit) outs :=
  summed (key_bytes size wit outs (a := 0x40000500) (l := keySums (keyBody key wit) outs)
    (by simp [spend, keySupplied, Wit.stamp]))

/-- The headers of the witness items. -/
theorem key_word {i : Nat} (hi : i < 9) : readLE (keyMem key outs wit)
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

/-- The inputs above the stack can be read. -/
theorem seen {a : Word} {n : Nat} (lo : 0x30000000 ≤ a.toNat)
    (hi : a.toNat + n ≤ 0x50000000) : Span (fun x => access.readable x ∧ Input x) a n :=
  (high_input lo hi).mono fun _ input => ⟨trivial, input⟩

/-- The entry of the signed input in the table at `q` describes the output
`coin`, and the slice of its script has the capacity for the script. The table has `n`
entries. -/
def Paid (J : Word → Prop) (m : Memory) (q n : Word) (coin : TxOut) : Prop :=
  0 < n.toNat ∧ n.toNat < 2 ^ 63 ∧ q.toNat % 8 = 0 ∧ Span (fun x => access.readable x ∧ J x) q 8 ∧
    readLE m q 8 ≠ 0 ∧ (readLE m q 8).toNat % 8 = 0 ∧
    Span (fun x => access.readable x ∧ J x) (readLE m q 8) 32 ∧
    Span (fun x => access.readable x ∧ J x) (readLE m (readLE m q 8 + 8) 8)
      (Spend.TxRead.count m (readLE m q 8 + 8)) ∧
    400 + Spend.TxRead.count m (readLE m q 8 + 8) ≤ 600 ∧
    coin = Spend.TxRead.output m (readLE m q 8) ∧
    Spend.TxRead.count m (readLE m q 8 + 8) ≤ (readLE m (readLE m q 8 + 24) 8).toNat ∧
    (readLE m (readLE m q 8 + 24) 8).toNat < 2 ^ 63

/-- The arguments of verifyTaprootKeySpend describe the spend, for every memory
that holds these parts. -/
private theorem args_of {m : Memory} {J : Word → Prop} {itab obj q n : Word} {other : Tx}
    {coin : TxOut} (wide : ∀ x, Input x → J x) (size : key.length = 32)
    (short : sig.length ≤ 520) (small : ∀ a ∈ annex, a.length ≤ 520)
    (known : ∀ kind rest, parsed key sig = some (kind, rest) → anyoneCanPay kind = true →
      Paid J m q n coin)
    (lock : ∀ i (hi : i < (keyLock key).length),
      m (0x40020000 + word i) = (keyLock key)[i].toBitVec)
    (signature : ∀ i (hi : i < sig.length), m (0x40001000 + word i) = sig[i].toBitVec)
    (ptr : readLE m 0x40000400 8 = 0x40001000)
    (len : readLE m (0x40000400 + 8) 8 = word sig.length)
    (cap : readLE m (0x40000400 + 16) 8 = word sig.length)
    (spans : Spend.TxRead.Spans (fun x => access.readable x ∧ J x) m tx)
    (lined : Spend.TxRead.Aligned m tx) (one : Spend.TxRead.count m (tx + 8) = 1)
    (first : Spend.TxRead.entry m (tx + 8) 0 = 0x40000200)
    (paid : Spend.TxRead.entry m (tx + 32) 0 = 0x40000300)
    (pays : Spend.TxRead.count m (0x40000300 + 8) = 34)
    (roomy : readLE m (0x40000300 + 24) 8 = 34)
    (last : WitnessLast (fun x => access.readable x ∧ J x) m 0x40000200 (keyItems sig annex))
    (body : other.body = Spend.TxRead.body m tx)
    (sums : Summed m other.body [coin]) :
    Taproot.KeySpend access (Responds respond) arena.strict 0x1000 toll J m
      (askedWith m (keyRegs flags itab obj) 0x40000400 q n) ⟨[coin], 0, other⟩
      (keyItems sig annex) key sig 600 := by
  have total : (keyLock key).length = 34 := by simp [keyLock, size]
  rw [body] at sums
  have seen {a : Word} {n : Nat} (lo : 0x30000000 ≤ a.toNat) (hi : a.toNat + n ≤ 0x50000000) :
      Span (fun x => access.readable x ∧ J x) a n :=
    (seen lo hi).mono fun x at_ => ⟨at_.1, wide x at_.2⟩
  obtain ⟨prevouts, sequences, outputs, scripts, amounts⟩ := sums
  exact {
    keyAt := {
      size := by rw [size]; rfl
      room := by
        rw [size]
        change 32 ≤ (word 34 + -2 : Word).toNat ∧ (word 34 + -2 : Word).toNat < 2 ^ 63
        decide
      span := by rw [size]; exact seen (a := 0x40020000 + 2) (by decide) (by decide)
      bytes := by
        rw [size]
        refine (part 2 32 lock (by omega) (by omega)).trans ?_
        exact List.take_of_length_le size.le }
    sigAt := {
      size := len
      room := by
        change _ ≤ (readLE _ (0x40000400 + 16) 8).toNat ∧
          (readLE _ (0x40000400 + 16) 8).toNat < 2 ^ 63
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
    cache := .none (responds ▸ schnorr) rfl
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
        prev := fun yes => by
          obtain ⟨some_, few, even, cell, full, lined, record, lock, short, eq, roomy⟩ :=
            known kind rest found yes
          have at_ : Taproot.slot (Taproot.spendArgs kind (askedWith m (keyRegs flags itab obj)
              0x40000400 q n)) 0 = q := BitVec.add_zero q
          rw [at_]
          exact ⟨some_, few, even, cell, full, lined, record, lock, short, congrArg some eq,
            roomy⟩
        single := fun _ _ => by
          change Spend.TxRead.count _ (Spend.TxRead.entry _ (tx + 32) 0 + 8) < _ ∧
            Spend.TxRead.count _ (Spend.TxRead.entry _ (tx + 32) 0 + 8) ≤
              (readLE _ (Spend.TxRead.entry _ (tx + 32) 0 + 24) 8).toNat ∧
            (readLE _ (Spend.TxRead.entry _ (tx + 32) 0 + 24) 8).toNat < 2 ^ 63
          rw [paid, pays, roomy]
          decide
        most := by decide } }

section

variable (size : key.length = 32) (short : sig.length ≤ 520)
  (small : ∀ a ∈ annex, a.length ≤ 520) (extra : Spare)
  (outs : List TxOut)

include size

private theorem last_item : WitnessLast (fun x => access.readable x ∧ Input x)
    (keyMem key outs (keyWit short small extra)) 0x40000200 (keyItems sig annex) := by
  have one := none_short
  have two := keyLock_short size
  have record := fun i (hi : i < 12) =>
    input_word one two (wit := keySupplied key outs (keyWit short small extra)) hi
  have words := fun i (hi : i < 9) => key_word size (keyWit short small extra) outs hi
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
    have last : Taproot.lastItem (keyMem key outs (keyWit short small extra)) 0x40000200
        (keyItems sig (some a)) = 0x40000418 := by
      rw [Taproot.lastItem, show readLE _ (0x40000200 + 64) 8 = 0x40000400 from
        record 8 (by decide)]
      rfl
    have ptr : readLE (keyMem key outs (keyWit short small extra)) 0x40000418 8 = 0x40002000 :=
      words 3 (by decide)
    have len : readLE (keyMem key outs (keyWit short small extra)) (0x40000418 + 8) 8 =
        word a.length :=
      words 4 (by decide)
    have cap : readLE (keyMem key outs (keyWit short small extra)) (0x40000418 + 16) 8 =
        word a.length :=
      words 5 (by decide)
    have bytes := key_bytes size (keyWit short small extra) outs (a := 0x40002000) (l := a)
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

/-- The arguments of verifyTaprootKeySpend describe the spend, in every memory
`m` that holds the inputs of the concrete memory. The last hypothesis is about
the table of spent outputs. Only ANYONECANPAY needs it. -/
theorem key_args {other : Tx} {coin : TxOut} {m : Memory} {J : Word → Prop} {itab obj q n : Word}
    (body : other.body = keyBody key (keyWit short small extra))
    (same : ∀ x, Input x → m x = keyMem key [coin] (keyWit short small extra) x)
    (wide : ∀ x, Input x → J x)
    (known : ∀ kind rest, parsed key sig = some (kind, rest) → anyoneCanPay kind = true →
      Paid J m q n coin) :
    Taproot.KeySpend access (Responds respond) arena.strict 0x1000 toll J m
        (askedWith m (keyRegs flags itab obj) 0x40000400 q n) ⟨[coin], 0, other⟩
        (keyItems sig annex) key sig 600 ∧
      readLE m (Spend.TxRead.entry m (tx + 8) 0 + 64) 8 = 0x40000400 := by
  have one := none_short
  have two := keyLock_short size
  have words := fun i (hi : i < 9) => key_word size (keyWit short small extra) [coin] hi
  have both : ∀ x, access.readable x ∧ Input x →
      m x = keyMem key [coin] (keyWit short small extra) x := fun x at_ => same x at_.2
  have more : ∀ x, access.readable x ∧ Input x → access.readable x ∧ J x :=
    fun x at_ => ⟨at_.1, wide x at_.2⟩
  have reads (a : Word) (k : Nat) (lo : 0x30000000 ≤ a.toNat) (hi : a.toNat + k ≤ 0x50000000) :
      readLE m a k = readLE (keyMem key [coin] (keyWit short small extra)) a k :=
    Taproot.read_kept same (high_input lo hi)
  have bytes {a : Word} {l : List UInt8} (lo : 0x30000000 ≤ a.toNat)
      (hi : a.toNat + l.length ≤ 0x50000000)
      (held : ∀ i (hi : i < l.length),
        keyMem key [coin] (keyWit short small extra) (a + word i) = l[i].toBitVec) :
      ∀ i (hi : i < l.length), m (a + word i) = l[i].toBitVec :=
    fun i lt => (same _ ((high_input lo hi).2 i lt)).trans (held i lt)
  have hash {a : Word} {l : List UInt8} (lo : 0x30000000 ≤ a.toNat)
      (hi : a.toNat + 32 ≤ 0x50000000)
      (held : ShaReply.argument (keyMem key [coin] (keyWit short small extra)) a 32 = l) :
      ShaReply.argument m a 32 = l := by
    rw [← held]
    unfold ShaReply.argument
    congr 1
    funext j
    exact congrArg UInt8.ofBitVec (same _ ((high_input lo hi).2 j j.isLt))
  have cell {b v : Word} (lo : 0x30000000 ≤ b.toNat) (hi : b.toNat + 8 ≤ 0x50000000)
      (ptr : readLE (keyMem key [coin] (keyWit short small extra)) b 8 = v)
      (lo' : 0x30000000 ≤ v.toNat) (hi' : v.toNat + 8 ≤ 0x50000000) :
      Spend.TxRead.entry m b 0 =
        Spend.TxRead.entry (keyMem key [coin] (keyWit short small extra)) b 0 := by
    rw [Spend.TxRead.entry, Spend.TxRead.entry, reads b 8 lo hi, ptr]
    rw [show v + word (8 * 0) = v from BitVec.add_zero v]
    exact reads v 8 lo' hi'
  have number (b : Word) (lo : 0x30000000 ≤ (b + 8).toNat)
      (hi : (b + 8).toNat + 8 ≤ 0x50000000) : Spend.TxRead.count m b =
        Spend.TxRead.count (keyMem key [coin] (keyWit short small extra)) b :=
    congrArg BitVec.toNat (reads (b + 8) 8 lo hi)
  have spans : Spend.TxRead.Spans (fun x => access.readable x ∧ Input x)
      (keyMem key [coin] (keyWit short small extra)) tx :=
    spans_of one two (fun lo hi => seen (by omega) (by omega)) fun lo hi =>
      seen (by omega) (by omega)
  have record := fun i (hi : i < 12) =>
    input_word one two (wit := keySupplied key [coin] (keyWit short small extra)) hi
  have first : Spend.TxRead.entry m (tx + 8) 0 = 0x40000200 :=
    (cell (v := 0x40000100) (by decide) (by decide) (header one two (i := 1) (by decide))
      (by decide) (by decide)).trans (entry_in one two)
  refine ⟨args_of wide size short small known
    (bytes (by decide) (by change 0x40020000 + _ ≤ _; omega)
      (key_bytes size (keyWit short small extra) [coin] (a := 0x40020000) (l := keyLock key)
        (by simp [spend])))
    (bytes (by decide) (by change 0x40001000 + _ ≤ _; omega)
      (key_bytes size (keyWit short small extra) [coin] (a := 0x40001000) (l := sig)
        (by simp [spend, keySupplied, Wit.stamp, keyWit])))
    ((reads _ 8 (by decide) (by decide)).trans (by simpa using words 0 (by decide)))
    ((reads _ 8 (by decide) (by decide)).trans (words 1 (by decide)))
    ((reads _ 8 (by decide) (by decide)).trans (words 2 (by decide)))
    ((spans.kept both).mono more) (Taproot.lined_kept (aligned one two) spans both)
    ((number _ (by decide) (by decide)).trans (count_ins one two)) first
    ((cell (v := 0x40000140) (by decide) (by decide) (header one two (i := 4) (by decide))
      (by decide) (by decide)).trans (entry_out one two))
    ((number _ (by decide) (by decide)).trans
      ((size_out one two).trans (by simp [keyLock, size])))
    ((reads _ 8 (by decide) (by decide)).trans
      ((output_word one two (i := 3) (by decide)).trans (by simp [keyLock, size])))
    ((last_item size short small extra [coin]).kept (seen (by decide) (by decide)) both more)
    ((body.trans (key_body size (keyWit short small extra) [coin]).symm).trans
      (spans.body both).symm) ?_, ?_⟩
  · rw [body]
    obtain ⟨a, b, c, d, e⟩ := key_hashes size (keyWit short small extra) [coin]
    exact ⟨hash (by decide) (by decide) a, hash (by decide) (by decide) b,
      hash (by decide) (by decide) c, hash (by decide) (by decide) d,
      hash (by decide) (by decide) e⟩
  · rw [first]
    exact (reads _ 8 (by decide) (by decide)).trans (record 8 (by decide))

end

end BtcLean.Impl.ISA.RV64.Example
