import BtcLean.Impl.ISA.Core.NestedOutput
import BtcLean.Impl.ISA.X86.NestedAgree
import BtcLean.Impl.ISA.X86.WitnessLoaded

/-!
  # P2WPKH and P2WSH inside P2SH on x86-64 in one concrete memory

  The caller is the same program image as for a bare witness program, with
  the transaction, both scripts, the whole witness and the registers of the
  call. No condition on the machine state remains.

  Checked claims:
  * For every P2WPKH spend inside P2SH, and for every P2WSH spend around
    P2PK or P2PKH inside P2SH, the call returns the judgment of
    `scriptCheck` and stores the code of the reference error.
  * There are outside functions for which this holds, so the conditions on
    them can be met.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash.Loaded

open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Core.WitnessLoader (NestedOutput)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Spend (KeyScript)
open BtcLean.Impl.ISA.Core.SecpParse (Faithful pointBytes pairBytes faithful_example)
open BtcLean.Script (Token payToPubKeyHashScript)
open BtcLean.Secp256k1 (Point)
open Verify.SequencePool (permissions)

variable {flags : Script.Flags} {f : Flags} {coins : List Coin} {i : Nat} {tx : Tx}
  {input : TxIn} {coin : Coin} {tokens : List Token} {redeem key : Token}
  {hash program signature pubkey script inner : List UInt8}
  {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}
  {H : Heap (Data permissions)} {lib : Library}

/-- The scripts of the call. -/
theorem nestedScripts (spent : NestedOutput coins i tx input coin tokens redeem hash
      program) :
    NestedInput (witnessCall flags input.scriptSig.code.val coin.output.scriptPubKey.code.val
      (tx.inputWitness i)) coins i tx input coin tokens redeem hash program where
  ordered := spent.ordered
  selected := spent.selected
  spent := spent.spent
  sig := rfl
  lock := rfl
  items := rfl
  unlock := spent.unlock
  small := spent.short.trans (by decide)
  few := by have := spent.few; omega
  pk := spent.lock
  width := spent.width
  nested := spent.nested

/-- P2WPKH inside P2SH, with any allocator that does not hand out the
caller's memory. -/
theorem served_nestedKeyHash (functions : Outside permissions H lib encode pair)
    (faithful : Faithful encode pair)
    (held : Reserved H (witnessCaller flags f i tx input coin).mem)
    (room : H.room (witnessCaller flags f i tx input coin).mem
      (0 + scriptRequests (23 * 5 + witnessUnits (tx.inputWitness i) + 50) 3 (tokens.length + 1)))
    (spent : NestedOutput coins i tx input coin tokens redeem hash program)
    (size : program.length = 20) (p2sh : flags.p2sh = true) (on : flags.witness = true) :
    Served permissions lib (Judged flags coins i tx input coin)
      (witnessCaller flags f i tx input coin) :=
  agree_nestedKeyHash (services functions faithful held spent.small)
    (witnessFixed functions spent.toLoadedInput held) (witnessCode spent.small spent.witness)
    (witnessMain spent.toLoadedInput held) (witnessSpend spent.toLoadedInput held) p2sh on
    (nestedScripts spent) (witnessEntry spent.toLoadedInput held room) size
    fun _ done => .done (.of_none ⟨done.site.pc, done.site.top,
      done.value.trans (by split_ifs <;> rfl), done.status⟩)

/-- P2WSH around P2PK inside P2SH. -/
theorem served_nestedPubKey (functions : Outside permissions H lib encode pair)
    (faithful : Faithful encode pair)
    (held : Reserved H (witnessCaller flags f i tx input coin).mem)
    (room : H.room (witnessCaller flags f i tx input coin).mem
      (0 + scriptRequests (23 * 2 + witnessUnits (tx.inputWitness i) + 50) 3 (tokens.length + 1)))
    (spent : NestedOutput coins i tx input coin tokens redeem hash program)
    (size : program.length = 32) (supplied : tx.inputWitness i = [signature, script])
    (lock : KeyScript script key) (p2sh : flags.p2sh = true) (on : flags.witness = true) :
    Served permissions lib (Judged flags coins i tx input coin)
      (witnessCaller flags f i tx input coin) :=
  agree_nestedPubKey (services functions faithful held spent.small)
    (witnessFixed functions spent.toLoadedInput held) (witnessCode spent.small spent.witness)
    (witnessMain spent.toLoadedInput held) (witnessSpend spent.toLoadedInput held) p2sh on
    (nestedScripts spent) (witnessEntry spent.toLoadedInput held room) size supplied lock
    fun _ done => .done (.of_none ⟨done.site.pc, done.site.top,
      done.value.trans (by split_ifs <;> rfl), done.status⟩)

/-- P2WSH around P2PKH inside P2SH. -/
theorem served_nestedScriptKeyHash (functions : Outside permissions H lib encode pair)
    (faithful : Faithful encode pair)
    (held : Reserved H (witnessCaller flags f i tx input coin).mem)
    (room : H.room (witnessCaller flags f i tx input coin).mem
      (0 + scriptRequests (23 * 5 + witnessUnits (tx.inputWitness i) + 50) 3 (tokens.length + 1)))
    (spent : NestedOutput coins i tx input coin tokens redeem hash program)
    (size : program.length = 32) (width : inner.length = 20)
    (supplied : tx.inputWitness i = [signature, pubkey, payToPubKeyHashScript inner])
    (p2sh : flags.p2sh = true) (on : flags.witness = true) :
    Served permissions lib (Judged flags coins i tx input coin)
      (witnessCaller flags f i tx input coin) :=
  agree_nestedScriptKeyHash (services functions faithful held spent.small)
    (witnessFixed functions spent.toLoadedInput held) (witnessCode spent.small spent.witness)
    (witnessMain spent.toLoadedInput held) (witnessSpend spent.toLoadedInput held) p2sh on
    (nestedScripts spent) (witnessEntry spent.toLoadedInput held room) size supplied width
    fun _ done => .done (.of_none ⟨done.site.pc, done.site.top,
      done.value.trans (by split_ifs <;> rfl), done.status⟩)

/-- For every P2WPKH spend inside P2SH there are outside functions that meet
their contracts, and with them the call returns the judgment. -/
theorem exists_nestedKeyHash (spent : NestedOutput coins i tx input coin tokens redeem hash
      program) (size : program.length = 20) (p2sh : flags.p2sh = true)
    (on : flags.witness = true) :
    ∃ (H : Heap (Data permissions)) (lib : Library),
      Outside permissions H lib pointBytes pairBytes ∧
      Served permissions lib (Judged flags coins i tx input coin)
        (witnessCaller flags f i tx input coin) := by
  obtain ⟨H, lib, functions, held, room⟩ := outside (witnessCaller flags f i tx input coin).mem
    pointBytes pairBytes
  exact ⟨H, lib, functions, served_nestedKeyHash functions faithful_example held
    (room _ (by
      have := spent.few
      have := spent.witness.units
      unfold scriptRequests runRequests
      omega)) spent size p2sh on⟩

/-- The same for P2WSH around P2PK. -/
theorem exists_nestedPubKey (spent : NestedOutput coins i tx input coin tokens redeem hash
      program) (size : program.length = 32) (supplied : tx.inputWitness i = [signature, script])
    (lock : KeyScript script key) (p2sh : flags.p2sh = true) (on : flags.witness = true) :
    ∃ (H : Heap (Data permissions)) (lib : Library),
      Outside permissions H lib pointBytes pairBytes ∧
      Served permissions lib (Judged flags coins i tx input coin)
        (witnessCaller flags f i tx input coin) := by
  obtain ⟨H, lib, functions, held, room⟩ := outside (witnessCaller flags f i tx input coin).mem
    pointBytes pairBytes
  exact ⟨H, lib, functions, served_nestedPubKey functions faithful_example held
    (room _ (by
      have := spent.few
      have := spent.witness.units
      unfold scriptRequests runRequests
      omega)) spent size supplied lock
    p2sh on⟩

/-- The same for P2WSH around P2PKH. -/
theorem exists_nestedScriptKeyHash (spent : NestedOutput coins i tx input coin tokens redeem
      hash program) (size : program.length = 32) (width : inner.length = 20)
    (supplied : tx.inputWitness i = [signature, pubkey, payToPubKeyHashScript inner])
    (p2sh : flags.p2sh = true) (on : flags.witness = true) :
    ∃ (H : Heap (Data permissions)) (lib : Library),
      Outside permissions H lib pointBytes pairBytes ∧
      Served permissions lib (Judged flags coins i tx input coin)
        (witnessCaller flags f i tx input coin) := by
  obtain ⟨H, lib, functions, held, room⟩ := outside (witnessCaller flags f i tx input coin).mem
    pointBytes pairBytes
  exact ⟨H, lib, functions, served_nestedScriptKeyHash functions faithful_example held
    (room _ (by
      have := spent.few
      have := spent.witness.units
      unfold scriptRequests runRequests
      omega)) spent size width supplied
    p2sh on⟩

end BtcLean.Impl.ISA.X86.ScriptHash.Loaded
