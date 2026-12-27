import BtcLean.Impl.ISA.Core.WitnessOutput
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

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Core.WitnessLoader (LoadedInput WitnessOutput cacheAt checkerAt rowsAt rowsOf
  rowsOf_bytes vectorAt)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Spend (KeyScript)
open BtcLean.Impl.ISA.Core.SecpParse (Faithful pointBytes pairBytes faithful_example)
open BtcLean.Script (Token inputCheck payToPubKeyHashScript)
open BtcLean.Secp256k1 (Point)
open Verify.SequencePool (permissions)

variable {flags : Script.Flags} {f : Flags} {coins : List Coin} {i n k : Nat} {tx : Tx}
  {input : TxIn} {coin : Coin} {key : Token} {signature pubkey script inner : List UInt8}
  {program : List UInt8} {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}
  {H : Heap (Data permissions)} {lib : Library}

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
  have witness := witnessInput (ctx := inputCheck none coins i tx) held spent.small spent.witness
    spent.index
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
    witnessEmpty := (preparedCall (ctx := inputCheck none coins i tx) spent.small spent.witness
      spent.index).empty spent.witness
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
    VerifySpend permissions H lib stack (witnessCaller flags f i tx input coin).mem
      (witnessCall flags input.scriptSig.code.val coin.output.scriptPubKey.code.val
        (tx.inputWitness i)) coreAMD64TransactionCheckerSlot Core.Legacy.transaction
      cacheAt (inputCheck none coins i tx) flags where
  spend := spending (ctx := inputCheck none coins i tx) spent.small spent.limits
    spent.valid spent.amount spent.paid spent.witness held
  entry := field (j := Verify.SequencePool.imageIndex coreAMD64TransactionCheckerSlot)
    spent.small rfl (by decide)
  entryRead := Verify.SequencePool.readable (by decide)
  entryOwn := held.owned (by decide)
  entryAway := apart (.inr (by decide)) (by decide)
  timelocks := timelocks spent.small held
  flagsArg := rfl

/-- The witness and the data of its signature hash. -/
theorem witnessSpend {zero : Prop} (spent : LoadedInput coins i tx input coin)
    (held : Reserved H (witnessCaller flags f i tx input coin).mem) :
    Witness.WitnessSpend permissions H lib stack (witnessCaller flags f i tx input coin).mem
      (witnessCall flags input.scriptSig.code.val coin.output.scriptPubKey.code.val
        (tx.inputWitness i)) coreAMD64TransactionCheckerSlot Core.Legacy.transaction
      cacheAt rowsAt (rowsOf (tx.inputWitness i)) (inputCheck none coins i tx) zero where
  spend _ _ := spending (ctx := inputCheck none coins i tx) spent.small spent.limits
    spent.valid spent.amount spent.paid spent.witness held
  input := witnessInput (ctx := inputCheck none coins i tx) held spent.small spent.witness
    spent.index
  items := rowsOf_bytes

/-- P2WPKH, with any allocator that does not hand out the caller's memory. -/
theorem served_witnessKeyHash (functions : Outside permissions H lib encode pair)
    (faithful : Faithful encode pair)
    (held : Reserved H (witnessCaller flags f i tx input coin).mem)
    (room : H.room (witnessCaller flags f i tx input coin).mem
      (0 + scriptRequests (23 * 5 + witnessUnits (tx.inputWitness i) + 1) 2 n))
    (spent : WitnessOutput coins i tx input coin program n) (few : n ≤ 35)
    (size : program.length = 20)
    (p2sh : flags.p2sh = true) (on : flags.witness = true) :
    Served permissions lib (Judged flags coins i tx input coin)
      (witnessCaller flags f i tx input coin) :=
  agree_witnessKeyHash (services functions faithful held spent.small)
    (witnessFixed functions spent.toLoadedInput held) (witnessCode spent.small spent.witness)
    (witnessMain spent.toLoadedInput held) (witnessSpend spent.toLoadedInput held) p2sh on
    ⟨spent.ordered, spent.selected, spent.spent, rfl, rfl, rfl⟩
    (witnessEntry spent.toLoadedInput held room) spent.simple
    (few.trans (by decide)) spent.lock size
    fun _ done => .done (.of_none ⟨done.site.pc, done.site.top,
      done.value.trans (by split_ifs <;> rfl), done.status⟩)

/-- P2WSH around P2PK. -/
theorem served_witnessPubKey (functions : Outside permissions H lib encode pair)
    (faithful : Faithful encode pair)
    (held : Reserved H (witnessCaller flags f i tx input coin).mem)
    (room : H.room (witnessCaller flags f i tx input coin).mem
      (0 + scriptRequests (23 * 2 + witnessUnits (tx.inputWitness i) + 1) 2 n))
    (spent : WitnessOutput coins i tx input coin program n) (few : n ≤ 35)
    (size : program.length = 32)
    (supplied : tx.inputWitness i = [signature, script]) (lock : KeyScript script key)
    (p2sh : flags.p2sh = true) (on : flags.witness = true) :
    Served permissions lib (Judged flags coins i tx input coin)
      (witnessCaller flags f i tx input coin) :=
  agree_witnessPubKey (services functions faithful held spent.small)
    (witnessFixed functions spent.toLoadedInput held) (witnessCode spent.small spent.witness)
    (witnessMain spent.toLoadedInput held) (witnessSpend spent.toLoadedInput held) p2sh on
    ⟨spent.ordered, spent.selected, spent.spent, rfl, rfl, rfl⟩
    (witnessEntry spent.toLoadedInput held room) spent.simple
    (few.trans (by decide)) spent.lock size supplied lock
    fun _ done => .done (.of_none ⟨done.site.pc, done.site.top,
      done.value.trans (by split_ifs <;> rfl), done.status⟩)

/-- P2WSH around P2PKH. -/
theorem served_witnessScriptKeyHash (functions : Outside permissions H lib encode pair)
    (faithful : Faithful encode pair)
    (held : Reserved H (witnessCaller flags f i tx input coin).mem)
    (room : H.room (witnessCaller flags f i tx input coin).mem
      (0 + scriptRequests (23 * 5 + witnessUnits (tx.inputWitness i) + 1) 2 n))
    (spent : WitnessOutput coins i tx input coin program n) (few : n ≤ 35)
    (size : program.length = 32)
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
    (few.trans (by decide)) spent.lock size width supplied
    fun _ done => .done (.of_none ⟨done.site.pc, done.site.top,
      done.value.trans (by split_ifs <;> rfl), done.status⟩)

/-- For every P2WPKH spend there are outside functions that meet their
contracts, and with them the call returns the judgment. -/
theorem exists_witnessKeyHash (spent : WitnessOutput coins i tx input coin program n) (few : n ≤ 35)
    (size : program.length = 20) (p2sh : flags.p2sh = true) (on : flags.witness = true) :
    ∃ (H : Heap (Data permissions)) (lib : Library),
      Outside permissions H lib pointBytes pairBytes ∧
      Served permissions lib (Judged flags coins i tx input coin)
        (witnessCaller flags f i tx input coin) := by
  obtain ⟨H, lib, functions, held, room⟩ := outside (witnessCaller flags f i tx input coin).mem
    pointBytes pairBytes
  exact ⟨H, lib, functions, served_witnessKeyHash functions faithful_example held
    (room _ (by
      have := spent.witness.units
      unfold scriptRequests runRequests
      omega)) spent few size p2sh on⟩

/-- The same for P2WSH around P2PK. -/
theorem exists_witnessPubKey (spent : WitnessOutput coins i tx input coin program n) (few : n ≤ 35)
    (size : program.length = 32) (supplied : tx.inputWitness i = [signature, script])
    (lock : KeyScript script key) (p2sh : flags.p2sh = true) (on : flags.witness = true) :
    ∃ (H : Heap (Data permissions)) (lib : Library),
      Outside permissions H lib pointBytes pairBytes ∧
      Served permissions lib (Judged flags coins i tx input coin)
        (witnessCaller flags f i tx input coin) := by
  obtain ⟨H, lib, functions, held, room⟩ := outside (witnessCaller flags f i tx input coin).mem
    pointBytes pairBytes
  exact ⟨H, lib, functions, served_witnessPubKey functions faithful_example held
    (room _ (by
      have := spent.witness.units
      unfold scriptRequests runRequests
      omega)) spent few size supplied lock
    p2sh on⟩

/-- The same for P2WSH around P2PKH. -/
theorem exists_witnessScriptKeyHash (spent : WitnessOutput coins i tx input coin program n)
    (few : n ≤ 35) (size : program.length = 32) (width : inner.length = 20)
    (supplied : tx.inputWitness i = [signature, pubkey, payToPubKeyHashScript inner])
    (p2sh : flags.p2sh = true) (on : flags.witness = true) :
    ∃ (H : Heap (Data permissions)) (lib : Library),
      Outside permissions H lib pointBytes pairBytes ∧
      Served permissions lib (Judged flags coins i tx input coin)
        (witnessCaller flags f i tx input coin) := by
  obtain ⟨H, lib, functions, held, room⟩ := outside (witnessCaller flags f i tx input coin).mem
    pointBytes pairBytes
  exact ⟨H, lib, functions, served_witnessScriptKeyHash functions faithful_example held
    (room _ (by
      have := spent.witness.units
      unfold scriptRequests runRequests
      omega)) spent few size width supplied
    p2sh on⟩

end BtcLean.Impl.ISA.X86.ScriptHash.Loaded
