import BtcLean.Impl.ISA.Core.LoadedInput
import BtcLean.Impl.ISA.Core.SpentLimits
import BtcLean.Impl.ISA.X86.TapSpendLoadedCall
import BtcLean.Impl.ISA.X86.TapSpendOutside
import BtcLean.Impl.ISA.X86.WitnessLoaded

/-!
  # P2TR on x86-64 in one concrete memory

  The caller is the fixed program image with the transaction, all spent
  outputs, the prepared hashes, both scripts, the whole witness, the code of
  the Taproot rules, the exception tables and the registers of the call. No
  condition on the machine state remains.

  Checked claims:
  * `tapFixed`, `tapEntry`, `tapMain`, `tapWitness`: the caller meets the
    conditions of VerifyScript at its entry, for every spend that fits and
    for every signature cache of the checker.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash.Loaded

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Core.TaprootLoader (SpentLimits)
open BtcLean.Impl.ISA.Core.WitnessLoader (LoadedInput cacheAt checkerAt rowsAt rowsOf
  rowsOf_bytes vectorAt)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Script (SignatureCache inputCheck)
open BtcLean.Secp256k1 (Point)
open Verify.SequencePool (permissions)

variable {flags : Script.Flags} {f : Flags} {coins : List Coin} {i k : Nat} {tx : Tx}
  {input : TxIn} {coin : Coin} {encode : Point → Vector UInt8 64}
  {pair : Nat → Nat → Vector UInt8 64} {H : Heap (Data permissions)} {lib : Library}
  {seen : Option LoadedCache} {known : Option SignatureCache}

/-- The caller is about to check input `i` of the transaction. Its memory has
the spent outputs of all inputs, the code of the Taproot rules and, if `seen`
is a signature cache, a checker with this cache. -/
def loadedCaller (seen : Option LoadedCache) (flags : Script.Flags) (f : Flags)
    (coins : List Coin) (i : Nat) (tx : Tx) (input : TxIn) (coin : Coin) : State :=
  witnessStart flags f
    (carried (revealed seen (inputCheck none coins i tx) coin (tx.inputWitness i)))
    input.scriptSig.code.val coin.output.scriptPubKey.code.val (tx.inputWitness i)

/-- The same with a checker that only reads its cache. -/
abbrev cachedCaller (known : Option SignatureCache) : Script.Flags → Flags → List Coin → Nat →
    Tx → TxIn → Coin → State := loadedCaller (known.map (LoadedCache.mk · false))

/-- The same with a checker without a cache. -/
abbrev tapCaller (flags : Script.Flags) (f : Flags) (coins : List Coin) (i : Nat) (tx : Tx)
    (input : TxIn) (coin : Coin) : State := loadedCaller none flags f coins i tx input coin

/-- What stays fixed during the call. -/
theorem tapFixed (functions : Outside permissions H lib encode pair)
    (spent : LoadedInput coins i tx input coin)
    (outputs : SpentLimits (coins.map Coin.output))
    (held : Reserved H (loadedCaller seen flags f coins i tx input coin).mem) :
    VerifyFixed permissions H lib stack (loadedCaller seen flags f coins i tx input coin).mem
      (loadedCaller seen flags f coins i tx input coin).mem 0x6000
      (witnessCall flags input.scriptSig.code.val coin.output.scriptPubKey.code.val
        (tx.inputWitness i)) := by
  have all := fixed (flags := flags) functions.heap held spent.short spent.small
  have witness := tapInput (seen := seen) (ctx := inputCheck none coins i tx) held spent.small
    outputs
    spent.witness spent.index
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
    witnessEmpty := (tapPrepared (seen := seen) (ctx := inputCheck none coins i tx) spent.small
      outputs
      spent.witness spent.index).empty spent.witness
    static := all.static
    staticRead := all.staticRead
    staticClear := all.staticClear }

/-- The state is one at the entry. -/
theorem tapEntry (spent : LoadedInput coins i tx input coin)
    (held : Reserved H (loadedCaller seen flags f coins i tx input coin).mem)
    (room : H.room (loadedCaller seen flags f coins i tx input coin).mem k) :
    VerifyEntry permissions H stack (loadedCaller seen flags f coins i tx input coin).mem 0x6000
      (witnessCall flags input.scriptSig.code.val coin.output.scriptPubKey.code.val
        (tx.inputWitness i)) [] k (loadedCaller seen flags f coins i tx input coin) := by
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
theorem tapMain (spent : LoadedInput coins i tx input coin)
    (outputs : SpentLimits (coins.map Coin.output))
    (sha : lib.Covers (CoreSha.library permissions)) (answers : Answers H lib seen known)
    (held : Reserved H (loadedCaller seen flags f coins i tx input coin).mem) :
    VerifySpend permissions H lib stack (loadedCaller seen flags f coins i tx input coin).mem
      (witnessCall flags input.scriptSig.code.val coin.output.scriptPubKey.code.val
        (tx.inputWitness i)) (methodsOf seen) Core.Legacy.transaction
      cacheAt (inputCheck known coins i tx) flags where
  spend := tapWitnessSpending (ctx := inputCheck known coins i tx) spent.small spent.limits
    spent.valid spent.amount spent.paid outputs spent.witness sha answers held
  entry := (methodsAt (ctx := inputCheck known coins i tx) spent.small).1
  entryRead := Verify.SequencePool.readable (by have := methodsPlace (seen := seen); omega)
  entryOwn := held.owned (by have := methodsPlace (seen := seen); omega)
  entryAway := apart (.inr (by have := methodsPlace (seen := seen); omega))
    (by have := methodsPlace (seen := seen); omega)
  timelocks := timelocksAt (ctx := inputCheck known coins i tx) spent.small held
  flagsArg := rfl

/-- The witness and the data of its signature hash. -/
theorem tapWitness {zero : Prop} (spent : LoadedInput coins i tx input coin)
    (outputs : SpentLimits (coins.map Coin.output))
    (sha : lib.Covers (CoreSha.library permissions)) (answers : Answers H lib seen known)
    (held : Reserved H (loadedCaller seen flags f coins i tx input coin).mem) :
    Witness.WitnessSpend permissions H lib stack
      (loadedCaller seen flags f coins i tx input coin).mem
      (witnessCall flags input.scriptSig.code.val coin.output.scriptPubKey.code.val
        (tx.inputWitness i)) (methodsOf seen) Core.Legacy.transaction
      cacheAt rowsAt (rowsOf (tx.inputWitness i)) (inputCheck known coins i tx) zero where
  spend := fun _ _ => tapWitnessSpending (ctx := inputCheck known coins i tx) spent.small
    spent.limits spent.valid spent.amount spent.paid outputs spent.witness sha answers held
  input := tapInput (seen := seen) (ctx := inputCheck none coins i tx) held spent.small outputs
    spent.witness
    spent.index
  items := rowsOf_bytes

end BtcLean.Impl.ISA.X86.ScriptHash.Loaded
