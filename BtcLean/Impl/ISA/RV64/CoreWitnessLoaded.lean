import BtcLean.Impl.ISA.Core.WitnessOutput
import BtcLean.Impl.ISA.RV64.CoreScriptHashLoaded
import BtcLean.Impl.ISA.RV64.CoreWitnessAgree
import BtcLean.Impl.ISA.RV64.CoreWitnessLoadedCall

/-!
  # P2WPKH and P2WSH on RV64 in one concrete memory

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

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash.Loaded

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Core (witnessUnits)
open BtcLean.Impl.ISA.Core.SecpParse (Faithful pointBytes pairBytes faithful_example)
open BtcLean.Impl.ISA.Core.WitnessLoader (LoadedInput Prepared WitnessOutput cacheAt checkerAt
  rowsAt rowsOf rowsOf_bytes vectorAt)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Spend (KeyScript)
open BtcLean.Script (inputCheck Token payToPubKeyHashScript)
open BtcLean.Secp256k1 (Point)
open CoreEval (TimelockMethods)
open CoreSpend (Data)

variable {flags : Script.Flags} {coins : List Coin} {i n k : Nat} {tx : Tx} {input : TxIn}
  {coin : Coin} {key : Token} {signature pubkey script inner program : List UInt8}
  {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}
  {H : Heap (Data permissions)} {lib : Library} {m : Memory} {table : Word}

/-- The caller is about to check input `i` of the transaction. -/
def witnessCaller (flags : Script.Flags) (i : Nat) (tx : Tx) (input : TxIn) (coin : Coin) :
    State :=
  witnessStart flags (witnessed tx.body i coin (tx.inputWitness i)) input.scriptSig.code.val
    coin.output.scriptPubKey.code.val (tx.inputWitness i)

/-- What stays fixed during the call, in any memory that has the objects of
the call. -/
theorem suppliedFixed (functions : Outside permissions H lib encode pair)
    (spent : LoadedInput coins i tx input coin)
    (h : Prepared (witnessStart flags m input.scriptSig.code.val
      coin.output.scriptPubKey.code.val (tx.inputWitness i)).mem table tx.body i coin
      (tx.inputWitness i))
    (held : Reserved H (witnessStart flags m input.scriptSig.code.val
      coin.output.scriptPubKey.code.val (tx.inputWitness i)).mem) :
    VerifyFixed permissions H lib stack
      (witnessStart flags m input.scriptSig.code.val coin.output.scriptPubKey.code.val
        (tx.inputWitness i)).mem
      (witnessStart flags m input.scriptSig.code.val coin.output.scriptPubKey.code.val
        (tx.inputWitness i)).mem
      (witnessCall flags input.scriptSig.code.val coin.output.scriptPubKey.code.val
        (tx.inputWitness i)) := by
  have all := fixed (flags := flags) functions.heap held spent.short spent.small
  have witness := suppliedInput held h spent.witness
  exact {
    ses := all.ses
    linked := all.linked
    frame := all.frame
    guard := all.guard
    even := all.even
    errInside := all.errInside
    errApart := all.errApart
    errSome := all.errSome
    errEven := all.errEven
    sig := all.sig
    lock := all.lock
    witnessSome := (by decide : vectorAt ≠ 0)
    witnessEven := witness.even
    witnessRead := witness.read
    witnessOwned := witness.own
    witnessClear := ranges_apart (flags := flags) (sig := input.scriptSig.code.val)
      (pk := coin.output.scriptPubKey.code.val) (items := tx.inputWitness i) (a := vectorAt)
      (.inr (by decide)) (by decide)
    witnessEmpty := h.empty spent.witness
    static := all.static
    staticRead := all.staticRead
    staticClear := all.staticClear
    third := all.third
    span := all.span
    most := all.most }

/-- What stays fixed during the call. -/
theorem witnessFixed (functions : Outside permissions H lib encode pair)
    (spent : LoadedInput coins i tx input coin)
    (held : Reserved H (witnessCaller flags i tx input coin).mem) :
    VerifyFixed permissions H lib stack (witnessCaller flags i tx input coin).mem
      (witnessCaller flags i tx input coin).mem
      (witnessCall flags input.scriptSig.code.val coin.output.scriptPubKey.code.val
        (tx.inputWitness i)) :=
  suppliedFixed functions spent
    (preparedCall (ctx := inputCheck none coins i tx) spent.small spent.witness spent.index) held

/-- The state is one at the entry, for any memory of the caller. -/
theorem suppliedEntry {sig pk : List UInt8} {items : List (List UInt8)}
    (held : Reserved H (witnessStart flags m sig pk items).mem)
    (room : H.room (witnessStart flags m sig pk items).mem k) :
    VerifyEntry permissions H stack (witnessStart flags m sig pk items).mem
      (witnessCall flags sig pk items) [] k (witnessStart flags m sig pk items) := by
  have all := entry (flags := flags) held room
  exact {
    pc := all.pc
    link := all.link
    top := all.top
    saved := fun _ _ => rfl
    sigArg := all.sigArg
    lockArg := all.lockArg
    witnessArg := rfl
    flagsArg := all.flagsArg
    checkerArg := rfl
    errArg := all.errArg
    work := all.work }

/-- The state is one at the entry. -/
theorem witnessEntry (held : Reserved H (witnessCaller flags i tx input coin).mem)
    (room : H.room (witnessCaller flags i tx input coin).mem k) :
    VerifyEntry permissions H stack (witnessCaller flags i tx input coin).mem
      (witnessCall flags input.scriptSig.code.val coin.output.scriptPubKey.code.val
        (tx.inputWitness i)) [] k (witnessCaller flags i tx input coin) :=
  suppliedEntry held room

/-- The checker and the flags, in any memory that has the checker and its
method table. -/
theorem suppliedMain {sig pk : List UInt8} {items : List (List UInt8)}
    {ctx : Script.CheckContext}
    (place : 0x282d4 ≤ table.toNat ∧ table.toNat + 64 ≤ 0x1000000 ∧ table.toNat % 8 = 0)
    (entry : readLE (witnessStart flags m sig pk items).mem table 8 = CoreSpend.checkRule)
    (timelocks : TimelockMethods permissions H stack (witnessStart flags m sig pk items).mem table)
    (spend : CoreSpend.Spending permissions H lib stack (witnessStart flags m sig pk items).mem
      checkerAt table Core.Legacy.transaction cacheAt ctx .base)
    (held : Reserved H (witnessStart flags m sig pk items).mem) :
    VerifySpend permissions H lib stack (witnessStart flags m sig pk items).mem
      (witnessCall flags sig pk items) table Core.Legacy.transaction cacheAt ctx flags where
  spend := spend
  entry := entry
  entryRead := access (by omega) (by omega) (by omega)
  entryOwn := held.owned (by omega)
  entryAway := apart (.inr (by omega)) (by omega)
  timelocks := timelocks
  flagsArg := rfl

/-- The checker and the flags. -/
theorem witnessMain (spent : LoadedInput coins i tx input coin)
    (held : Reserved H (witnessCaller flags i tx input coin).mem) :
    VerifySpend permissions H lib stack (witnessCaller flags i tx input coin).mem
      (witnessCall flags input.scriptSig.code.val coin.output.scriptPubKey.code.val
        (tx.inputWitness i)) methods Core.Legacy.transaction cacheAt (inputCheck none coins i tx)
      flags :=
  suppliedMain (by decide) (field (j := imageIndex methods) spent.small rfl (by decide))
    (timelockMethods spent.small held) (spending (ctx := inputCheck none coins i tx) spent.small
      spent.limits spent.valid spent.amount spent.paid spent.witness held) held

/-- The witness and the data of its signature hash. -/
theorem witnessSpend {zero : Prop} (spent : LoadedInput coins i tx input coin)
    (held : Reserved H (witnessCaller flags i tx input coin).mem) :
    CoreWitness.WitnessSpend permissions H lib stack (witnessCaller flags i tx input coin).mem
      (witnessCall flags input.scriptSig.code.val coin.output.scriptPubKey.code.val
        (tx.inputWitness i)) methods Core.Legacy.transaction cacheAt rowsAt
      (rowsOf (tx.inputWitness i)) (inputCheck none coins i tx) zero where
  spend _ _ := spending (ctx := inputCheck none coins i tx) spent.small spent.limits spent.valid
    spent.amount spent.paid spent.witness held
  input := witnessInput (ctx := inputCheck none coins i tx) held spent.small spent.witness
    spent.index
  items := rowsOf_bytes

/-- P2WPKH, with any allocator that does not hand out the caller's memory. -/
theorem served_witnessKeyHash (functions : Outside permissions H lib encode pair)
    (faithful : Faithful encode pair)
    (held : Reserved H (witnessCaller flags i tx input coin).mem)
    (room : H.room (witnessCaller flags i tx input coin).mem
      (0 + scriptRequests (24 * 5 + witnessUnits (tx.inputWitness i) + 1) (24 * 2) n (24 * n)))
    (spent : WitnessOutput coins i tx input coin program n) (few : n ≤ 33)
    (size : program.length = 20)
    (p2sh : flags.p2sh = true) (on : flags.witness = true) :
    Served permissions lib (Judged flags coins i tx input coin)
      (witnessCaller flags i tx input coin) :=
  agree_witnessKeyHash (services functions faithful held spent.small)
    (witnessFixed functions spent.toLoadedInput held) (witnessCode spent.small)
    (witnessMain spent.toLoadedInput held) (witnessSpend spent.toLoadedInput held) p2sh on
    ⟨spent.ordered, spent.selected, spent.spent, rfl, rfl, rfl⟩
    (witnessEntry held room) spent.simple
    (few.trans (by decide)) spent.lock size
    fun _ done => .done (.of_none ⟨done.site.pc, done.site.top, done.value, done.status⟩)

/-- P2WSH around P2PK. -/
theorem served_witnessPubKey (functions : Outside permissions H lib encode pair)
    (faithful : Faithful encode pair)
    (held : Reserved H (witnessCaller flags i tx input coin).mem)
    (room : H.room (witnessCaller flags i tx input coin).mem
      (0 + scriptRequests (24 * 2 + witnessUnits (tx.inputWitness i) + 1) (24 * 2) n (24 * n)))
    (spent : WitnessOutput coins i tx input coin program n) (few : n ≤ 33)
    (size : program.length = 32)
    (supplied : tx.inputWitness i = [signature, script]) (lock : KeyScript script key)
    (p2sh : flags.p2sh = true) (on : flags.witness = true) :
    Served permissions lib (Judged flags coins i tx input coin)
      (witnessCaller flags i tx input coin) :=
  agree_witnessPubKey (services functions faithful held spent.small)
    (witnessFixed functions spent.toLoadedInput held) (witnessCode spent.small)
    (witnessMain spent.toLoadedInput held) (witnessSpend spent.toLoadedInput held) p2sh on
    ⟨spent.ordered, spent.selected, spent.spent, rfl, rfl, rfl⟩
    (witnessEntry held room) spent.simple
    (few.trans (by decide)) spent.lock size supplied lock
    fun _ done => .done (.of_none ⟨done.site.pc, done.site.top, done.value, done.status⟩)

/-- P2WSH around P2PKH. -/
theorem served_witnessScriptKeyHash (functions : Outside permissions H lib encode pair)
    (faithful : Faithful encode pair)
    (held : Reserved H (witnessCaller flags i tx input coin).mem)
    (room : H.room (witnessCaller flags i tx input coin).mem
      (0 + scriptRequests (24 * 5 + witnessUnits (tx.inputWitness i) + 1) (24 * 2) n (24 * n)))
    (spent : WitnessOutput coins i tx input coin program n) (few : n ≤ 33)
    (size : program.length = 32)
    (width : inner.length = 20)
    (supplied : tx.inputWitness i = [signature, pubkey, payToPubKeyHashScript inner])
    (p2sh : flags.p2sh = true) (on : flags.witness = true) :
    Served permissions lib (Judged flags coins i tx input coin)
      (witnessCaller flags i tx input coin) :=
  agree_witnessScriptKeyHash (services functions faithful held spent.small)
    (witnessFixed functions spent.toLoadedInput held) (witnessCode spent.small)
    (witnessMain spent.toLoadedInput held) (witnessSpend spent.toLoadedInput held) p2sh on
    ⟨spent.ordered, spent.selected, spent.spent, rfl, rfl, rfl⟩
    (witnessEntry held room) spent.simple
    (few.trans (by decide)) spent.lock size width supplied
    fun _ done => .done (.of_none ⟨done.site.pc, done.site.top, done.value, done.status⟩)

/-- For every P2WPKH spend there are outside functions that meet their
contracts, and with them the call returns the judgment. -/
theorem exists_witnessKeyHash (spent : WitnessOutput coins i tx input coin program n) (few : n ≤ 33)
    (size : program.length = 20) (p2sh : flags.p2sh = true) (on : flags.witness = true) :
    ∃ (H : Heap (Data permissions)) (lib : Library),
      Outside permissions H lib pointBytes pairBytes ∧
      Served permissions lib (Judged flags coins i tx input coin)
        (witnessCaller flags i tx input coin) := by
  obtain ⟨H, lib, functions, held, room⟩ := outside (witnessCaller flags i tx input coin).mem
    pointBytes pairBytes
  exact ⟨H, lib, functions, served_witnessKeyHash functions faithful_example held
    (room _ (by have := spent.witness.units; unfold scriptRequests; omega)) spent few size p2sh on⟩

/-- The same for P2WSH around P2PK. -/
theorem exists_witnessPubKey (spent : WitnessOutput coins i tx input coin program n) (few : n ≤ 33)
    (size : program.length = 32) (supplied : tx.inputWitness i = [signature, script])
    (lock : KeyScript script key) (p2sh : flags.p2sh = true) (on : flags.witness = true) :
    ∃ (H : Heap (Data permissions)) (lib : Library),
      Outside permissions H lib pointBytes pairBytes ∧
      Served permissions lib (Judged flags coins i tx input coin)
        (witnessCaller flags i tx input coin) := by
  obtain ⟨H, lib, functions, held, room⟩ := outside (witnessCaller flags i tx input coin).mem
    pointBytes pairBytes
  exact ⟨H, lib, functions, served_witnessPubKey functions faithful_example held
    (room _ (by have := spent.witness.units; unfold scriptRequests; omega)) spent few size
    supplied lock p2sh on⟩

/-- The same for P2WSH around P2PKH. -/
theorem exists_witnessScriptKeyHash (spent : WitnessOutput coins i tx input coin program n)
    (few : n ≤ 33) (size : program.length = 32) (width : inner.length = 20)
    (supplied : tx.inputWitness i = [signature, pubkey, payToPubKeyHashScript inner])
    (p2sh : flags.p2sh = true) (on : flags.witness = true) :
    ∃ (H : Heap (Data permissions)) (lib : Library),
      Outside permissions H lib pointBytes pairBytes ∧
      Served permissions lib (Judged flags coins i tx input coin)
        (witnessCaller flags i tx input coin) := by
  obtain ⟨H, lib, functions, held, room⟩ := outside (witnessCaller flags i tx input coin).mem
    pointBytes pairBytes
  exact ⟨H, lib, functions, served_witnessScriptKeyHash functions faithful_example held
    (room _ (by have := spent.witness.units; unfold scriptRequests; omega)) spent few size
    width supplied p2sh on⟩

end BtcLean.Impl.ISA.RV64.CoreScriptHash.Loaded
