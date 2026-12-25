import BtcLean.Impl.ISA.X86.ScriptHashLoaded
import BtcLean.Impl.ISA.X86.WitnessAgree
import BtcLean.Impl.ISA.X86.WitnessLoadedCall

/-!
  # P2WPKH and P2WSH on x86-64 in one concrete memory

  The theorems on witness programs ask for a caller that meets a list of
  conditions. Here the caller is a fixed program image with the transaction,
  both scripts, the whole witness and the registers of the call. No condition
  on the machine state remains.

  Checked claims:
  * For every P2WPKH spend, and for every P2WSH spend around P2PK or P2PKH,
    the call returns the judgment of `scriptCheck` and stores the code of the
    reference error.
  * There are outside functions for which this holds, so the conditions on
    them can be met.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash.Loaded

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Spend (KeyScript SimpleScript inputSpend versionZeroScript)
open BtcLean.Impl.ISA.Core.SecpParse (Faithful pointBytes pairBytes faithful_example)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (Token payToPubKeyHashScript)
open BtcLean.Secp256k1 (Point)
open Verify.SequencePool (permissions)

variable {flags : Script.Flags} {f : Flags} {coins : List Coin} {i n k : Nat} {tx : Tx}
  {input : TxIn} {coin : Coin} {key : Token} {signature pubkey script inner : List UInt8}
  {program : List UInt8} {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}
  {H : Heap (Data permissions)} {lib : Library}

/-- Input `i` of a transaction with sizes for which the caller's memory has
room. -/
structure LoadedInput (coins : List Coin) (i : Nat) (tx : Tx) (input : TxIn) (coin : Coin) :
    Prop where
  /-- The transaction is not larger than a block. -/
  limits : Spend.TxLimits tx.body
  /-- There is one coin for each input. -/
  ordered : coins.length = tx.body.inputs.val.length
  /-- The input. -/
  selected : tx.body.inputs.val[i]? = some input
  /-- Its coin. -/
  spent : coins[i]? = some coin
  /-- The amount is not negative as a signed word. -/
  amount : coin.output.value.toBitVec.toNat < 2 ^ 63
  /-- The size of the locking script. -/
  small : coin.output.scriptPubKey.code.val.length ≤ 10000
  /-- The unlocking script fits in its page. -/
  short : input.scriptSig.code.val.length ≤ 3840
  /-- The size of the witness. -/
  witness : WitnessLimits (tx.inputWitness i)

/-- The input exists. -/
theorem LoadedInput.valid (h : LoadedInput coins i tx input coin) :
    i < tx.body.inputs.val.length :=
  (List.getElem?_eq_some_iff.mp h.selected).choose

/-- The amount of the coin is the amount of the spend. -/
theorem LoadedInput.paid (h : LoadedInput coins i tx input coin) :
    (inputSpend coins i tx).amount = coin.output.value := by
  simp [Script.SpendContext.amount, h.spent]

/-- Input `i` of a transaction spends an output with the version 0 program
`program`. The unlocking script has at most `n` simple tokens. -/
structure WitnessOutput (coins : List Coin) (i : Nat) (tx : Tx) (input : TxIn) (coin : Coin)
    (program : List UInt8) (n : Nat) : Prop extends LoadedInput coins i tx input coin where
  /-- The locking script. -/
  lock : coin.output.scriptPubKey.code.val = versionZeroScript program
  /-- The unlocking script has only simple tokens. -/
  simple : SimpleScript n input.scriptSig.code.val
  /-- There are not too many. -/
  tokens : n ≤ 35

/-- The caller is about to check input `i` of the transaction. -/
def witnessCaller (flags : Script.Flags) (f : Flags) (i : Nat) (tx : Tx) (input : TxIn)
    (coin : Coin) : State :=
  witnessStart flags f (carried (witnessed tx.body i coin (tx.inputWitness i)))
    input.scriptSig.code.val coin.output.scriptPubKey.code.val (tx.inputWitness i)

/-- What stays fixed during the call. -/
theorem witnessFixed (functions : Outside permissions H lib encode pair)
    (spent : LoadedInput coins i tx input coin)
    (held : Reserved H (witnessCaller flags f i tx input coin).mem) :
    VerifyFixed permissions H lib stack (witnessCaller flags f i tx input coin).mem
      (witnessCaller flags f i tx input coin).mem 0x6000
      (witnessCall flags input.scriptSig.code.val coin.output.scriptPubKey.code.val
        (tx.inputWitness i)) := by
  have all := fixed (flags := flags) functions.heap held spent.short spent.small
  have witness := witnessInput (ctx := inputSpend coins i tx) held spent.small spent.witness
  have count := spent.witness.count
  exact {
    ses := all.ses
    linked := all.linked
    frame := all.frame
    guard := all.guard
    user := all.user
    errInside := all.errInside
    errApart := all.errApart
    errSome := all.errSome
    sig := all.sig
    lock := all.lock
    witnessSome := (by decide : vectorAt ≠ 0)
    witnessRead := witness.read
    witnessOwned := witness.own
    witnessClear := ranges_apart (flags := flags) (sig := input.scriptSig.code.val)
      (pk := coin.output.scriptPubKey.code.val) (items := tx.inputWitness i) (a := vectorAt)
      (.inr (by decide)) (by decide)
    witnessEmpty := by
      refine (Eq.congr witness.last witness.first).trans ?_
      rw [rowsOf_length]
      constructor
      · intro same
        have := congrArg BitVec.toNat same
        rw [word, BitVec.toNat_add, BitVec.toNat_ofNat, show rowsAt.toNat = 0x3610000 from rfl]
          at this
        exact List.length_eq_zero_iff.mp (show (tx.inputWitness i).length = 0 by omega)
      · intro empty
        change tx.inputWitness i = [] at empty
        rw [empty]
        rfl
    static := all.static
    staticRead := all.staticRead
    staticClear := all.staticClear }

/-- The state is one at the entry. -/
theorem witnessEntry (spent : LoadedInput coins i tx input coin)
    (held : Reserved H (witnessCaller flags f i tx input coin).mem)
    (room : H.room (witnessCaller flags f i tx input coin).mem k) :
    VerifyEntry permissions H stack (witnessCaller flags f i tx input coin).mem 0x6000
      (witnessCall flags input.scriptSig.code.val coin.output.scriptPubKey.code.val
        (tx.inputWitness i)) [] k (witnessCaller flags f i tx input coin) := by
  have all := entry (flags := flags) (f := f) held room spent.small
  exact {
    pc := all.pc
    top := all.top
    tls := all.tls
    direction := all.direction
    saved := fun _ _ => rfl
    link := all.link
    sigArg := all.sigArg
    lockArg := all.lockArg
    witnessArg := rfl
    flagsArg := all.flagsArg
    checkerArg := rfl
    errArg := all.errArg
    work := all.work }

/-- The checker and the flags. -/
theorem witnessMain (spent : LoadedInput coins i tx input coin)
    (held : Reserved H (witnessCaller flags f i tx input coin).mem) :
    VerifySpend permissions H stack (witnessCaller flags f i tx input coin).mem
      (witnessCall flags input.scriptSig.code.val coin.output.scriptPubKey.code.val
        (tx.inputWitness i)) coreAMD64TransactionCheckerSlot Core.Legacy.transaction
      cacheAt (inputSpend coins i tx) flags where
  spend := spending (ctx := inputSpend coins i tx) spent.small spent.short spent.limits
    spent.valid spent.amount spent.paid spent.witness held
  entry := field (j := Verify.SequencePool.imageIndex coreAMD64TransactionCheckerSlot)
    spent.small rfl (by decide)
  entryRead := Verify.SequencePool.readable (by decide)
  entryOwn := held.owned (by decide)
  entryAway := apart (.inr (by decide)) (by decide)
  timelocks := timelocks spent.small held
  flagsArg := rfl

/-- The witness and the data of its signature hash. -/
theorem witnessSpend (spent : LoadedInput coins i tx input coin)
    (held : Reserved H (witnessCaller flags f i tx input coin).mem) :
    Witness.WitnessSpend permissions H stack (witnessCaller flags f i tx input coin).mem
      (witnessCall flags input.scriptSig.code.val coin.output.scriptPubKey.code.val
        (tx.inputWitness i)) coreAMD64TransactionCheckerSlot Core.Legacy.transaction
      cacheAt rowsAt (rowsOf (tx.inputWitness i)) (inputSpend coins i tx) where
  spend := spending (ctx := inputSpend coins i tx) spent.small spent.short spent.limits
    spent.valid spent.amount spent.paid spent.witness held
  input := witnessInput (ctx := inputSpend coins i tx) held spent.small spent.witness
  items := rowsOf_bytes

/-- P2WPKH, with any allocator that does not hand out the caller's memory. -/
theorem served_witnessKeyHash (functions : Outside permissions H lib encode pair)
    (faithful : Faithful encode pair)
    (held : Reserved H (witnessCaller flags f i tx input coin).mem)
    (room : H.room (witnessCaller flags f i tx input coin).mem (0 + scriptRequests 119 2 n))
    (spent : WitnessOutput coins i tx input coin program n) (size : program.length = 20)
    (p2sh : flags.p2sh = true) (on : flags.witness = true) :
    Served permissions lib (Judged flags coins i tx input coin)
      (witnessCaller flags f i tx input coin) :=
  agree_witnessKeyHash (services functions faithful held spent.small)
    (witnessFixed functions spent.toLoadedInput held) (witnessCode spent.small spent.witness)
    (witnessMain spent.toLoadedInput held) (witnessSpend spent.toLoadedInput held) p2sh on
    ⟨spent.ordered, spent.selected, spent.spent, rfl, rfl, rfl⟩
    (witnessEntry spent.toLoadedInput held room) spent.simple
    (spent.tokens.trans (by decide)) spent.lock size
    fun _ done => .done ⟨done.site.pc, done.site.top, done.value.trans (by split_ifs <;> rfl),
      done.status⟩

/-- P2WSH around P2PK. -/
theorem served_witnessPubKey (functions : Outside permissions H lib encode pair)
    (faithful : Faithful encode pair)
    (held : Reserved H (witnessCaller flags f i tx input coin).mem)
    (room : H.room (witnessCaller flags f i tx input coin).mem (0 + scriptRequests 50 2 n))
    (spent : WitnessOutput coins i tx input coin program n) (size : program.length = 32)
    (supplied : tx.inputWitness i = [signature, script]) (lock : KeyScript script key)
    (p2sh : flags.p2sh = true) (on : flags.witness = true) :
    Served permissions lib (Judged flags coins i tx input coin)
      (witnessCaller flags f i tx input coin) :=
  agree_witnessPubKey (services functions faithful held spent.small)
    (witnessFixed functions spent.toLoadedInput held) (witnessCode spent.small spent.witness)
    (witnessMain spent.toLoadedInput held) (witnessSpend spent.toLoadedInput held) p2sh on
    ⟨spent.ordered, spent.selected, spent.spent, rfl, rfl, rfl⟩
    (witnessEntry spent.toLoadedInput held room) spent.simple
    (spent.tokens.trans (by decide)) spent.lock size supplied lock
    fun _ done => .done ⟨done.site.pc, done.site.top, done.value.trans (by split_ifs <;> rfl),
      done.status⟩

/-- P2WSH around P2PKH. -/
theorem served_witnessScriptKeyHash (functions : Outside permissions H lib encode pair)
    (faithful : Faithful encode pair)
    (held : Reserved H (witnessCaller flags f i tx input coin).mem)
    (room : H.room (witnessCaller flags f i tx input coin).mem (0 + scriptRequests 120 2 n))
    (spent : WitnessOutput coins i tx input coin program n) (size : program.length = 32)
    (width : inner.length = 20)
    (supplied : tx.inputWitness i = [signature, pubkey, payToPubKeyHashScript inner])
    (p2sh : flags.p2sh = true) (on : flags.witness = true) :
    Served permissions lib (Judged flags coins i tx input coin)
      (witnessCaller flags f i tx input coin) :=
  agree_witnessScriptKeyHash (services functions faithful held spent.small)
    (witnessFixed functions spent.toLoadedInput held) (witnessCode spent.small spent.witness)
    (witnessMain spent.toLoadedInput held) (witnessSpend spent.toLoadedInput held) p2sh on
    ⟨spent.ordered, spent.selected, spent.spent, rfl, rfl, rfl⟩
    (witnessEntry spent.toLoadedInput held room) spent.simple
    (spent.tokens.trans (by decide)) spent.lock size width supplied
    fun _ done => .done ⟨done.site.pc, done.site.top, done.value.trans (by split_ifs <;> rfl),
      done.status⟩

/-- For every P2WPKH spend there are outside functions that meet their
contracts, and with them the call returns the judgment. -/
theorem exists_witnessKeyHash (spent : WitnessOutput coins i tx input coin program n)
    (size : program.length = 20) (p2sh : flags.p2sh = true) (on : flags.witness = true) :
    ∃ (H : Heap (Data permissions)) (lib : Library),
      Outside permissions H lib pointBytes pairBytes ∧
      Served permissions lib (Judged flags coins i tx input coin)
        (witnessCaller flags f i tx input coin) := by
  obtain ⟨H, lib, functions, held, room⟩ := outside (witnessCaller flags f i tx input coin).mem
    pointBytes pairBytes
  exact ⟨H, lib, functions, served_witnessKeyHash functions faithful_example held
    (room _ (by have := spent.tokens; unfold scriptRequests; omega)) spent size p2sh on⟩

/-- The same for P2WSH around P2PK. -/
theorem exists_witnessPubKey (spent : WitnessOutput coins i tx input coin program n)
    (size : program.length = 32) (supplied : tx.inputWitness i = [signature, script])
    (lock : KeyScript script key) (p2sh : flags.p2sh = true) (on : flags.witness = true) :
    ∃ (H : Heap (Data permissions)) (lib : Library),
      Outside permissions H lib pointBytes pairBytes ∧
      Served permissions lib (Judged flags coins i tx input coin)
        (witnessCaller flags f i tx input coin) := by
  obtain ⟨H, lib, functions, held, room⟩ := outside (witnessCaller flags f i tx input coin).mem
    pointBytes pairBytes
  exact ⟨H, lib, functions, served_witnessPubKey functions faithful_example held
    (room _ (by have := spent.tokens; unfold scriptRequests; omega)) spent size supplied lock
    p2sh on⟩

/-- The same for P2WSH around P2PKH. -/
theorem exists_witnessScriptKeyHash (spent : WitnessOutput coins i tx input coin program n)
    (size : program.length = 32) (width : inner.length = 20)
    (supplied : tx.inputWitness i = [signature, pubkey, payToPubKeyHashScript inner])
    (p2sh : flags.p2sh = true) (on : flags.witness = true) :
    ∃ (H : Heap (Data permissions)) (lib : Library),
      Outside permissions H lib pointBytes pairBytes ∧
      Served permissions lib (Judged flags coins i tx input coin)
        (witnessCaller flags f i tx input coin) := by
  obtain ⟨H, lib, functions, held, room⟩ := outside (witnessCaller flags f i tx input coin).mem
    pointBytes pairBytes
  exact ⟨H, lib, functions, served_witnessScriptKeyHash functions faithful_example held
    (room _ (by have := spent.tokens; unfold scriptRequests; omega)) spent size width supplied
    p2sh on⟩

end BtcLean.Impl.ISA.X86.ScriptHash.Loaded
