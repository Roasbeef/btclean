import BtcLean.Impl.ISA.X86.EarlySpendAgree
import BtcLean.Impl.ISA.X86.WitnessLoaded

/-!
  # Every spend before Taproot on x86-64 in one concrete memory

  The caller is the fixed program image of `WitnessLoaded` with the
  transaction, both scripts, the witness and the registers of the call.

  Checked claims:
  * For every spend in this memory that does not follow the Taproot rules the
    call returns the judgment of `scriptCheck` and stores the code of the
    reference error. The scripts may use every opcode.
  * The only conditions on the machine are those on the outside functions and
    on the room that the allocator has.
  * `served_beforeTaproot_every`: with a C++ exception runtime among the
    outside functions this also holds if a number is too long.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash.Loaded

open BtcLean.Impl.ISA.Core.SecpParse (Faithful)
open BtcLean.Impl.ISA.Core.WitnessLoader (LoadedInput)
open BtcLean.Impl.ISA.Spend (EarlySpend TaprootLock)
open BtcLean.Secp256k1 (Point)
open Verify.SequencePool (permissions)

set_option maxRecDepth 65536

variable {flags : Script.Flags} {f : Flags} {coins : List Coin} {i : Nat} {tx : Tx}
  {input : TxIn} {coin : Coin} {encode : Point → Vector UInt8 64}
  {pair : Nat → Nat → Vector UInt8 64} {H : Heap (Data permissions)} {F : Flight H}
  {lib : Library}

/-- Any spend before Taproot, with any allocator that does not hand out the
caller's memory. -/
theorem served_beforeTaproot (functions : Outside permissions H lib encode pair)
    (faithful : Faithful encode pair)
    (held : Reserved H (witnessCaller flags f i tx input coin).mem)
    (room : H.room (witnessCaller flags f i tx input coin).mem
      (0 + earlyRequests input.scriptSig.code.val coin.output.scriptPubKey.code.val
        (tx.inputWitness i)))
    (spent : LoadedInput coins i tx input coin)
    (covered : EarlySpend none flags coins i tx input coin) :
    Served permissions lib (Judged flags coins i tx input coin)
      (witnessCaller flags f i tx input coin) :=
  agree_beforeTaproot (services functions faithful held spent.small)
    (witnessFixed functions spent held) (witnessCode spent.small spent.witness)
    (witnessMain spent held) (witnessSpend spent held)
    ⟨spent.ordered, spent.selected, spent.spent, rfl, rfl, rfl⟩ (witnessEntry spent held room)
    covered fun _ done => .done (.of_none ⟨done.site.pc, done.site.top,
      done.value.trans (by split_ifs <;> rfl), done.status⟩)

/-- The same if a number may be too long. The outside functions then include a
C++ exception runtime. -/
theorem served_beforeTaproot_every (functions : Outside permissions H lib encode pair)
    (raise : lib.Covers (throwLibrary H F)) (faithful : Faithful encode pair)
    (held : Reserved H (witnessCaller flags f i tx input coin).mem)
    (room : H.room (witnessCaller flags f i tx input coin).mem
      (0 + earlyRequests input.scriptSig.code.val coin.output.scriptPubKey.code.val
        (tx.inputWitness i)))
    (spent : LoadedInput coins i tx input coin) (needs : flags.witness = true → flags.p2sh = true)
    (early : flags.witness = true → ¬TaprootLock flags coin.output.scriptPubKey.code.val) :
    Served permissions lib (Judged flags coins i tx input coin)
      (witnessCaller flags f i tx input coin) :=
  agree_beforeTaproot_every ⟨F, throwing raise spent.small held⟩
    (services functions faithful held spent.small)
    (witnessFixed functions spent held) (witnessCode spent.small spent.witness)
    (witnessMain spent held) (witnessSpend spent held) needs
    ⟨spent.ordered, spent.selected, spent.spent, rfl, rfl, rfl⟩ (witnessEntry spent held room)
    early fun _ done => .done (.of_none ⟨done.site.pc, done.site.top,
      done.value.trans (by split_ifs <;> rfl), done.status⟩)

end BtcLean.Impl.ISA.X86.ScriptHash.Loaded
