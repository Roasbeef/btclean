import BtcLean.Impl.ISA.Spend.KeyHashCoreStatus
import BtcLean.Impl.ISA.Spend.KeyHashGoObserved

/-!
  # Four public P2PKH decisions for a selected two-push input

  The transaction comes from the same weight-bounded block on both
  architectures. The ordered coins select the same output. The Go
  constructor can reject an unexpected witness before Execute.
  Core checks the witness only after a true locking result.

  Checked claims:
  * All four original callers receive the independent Script verdict.
  * Both Core error words agree, including the first failing check.
  * The verdict is read at the public ABI selected by each actual branch.
-/

namespace BtcLean.Impl.ISA.Spend.FlaggedConstructors

open BtcLean.Script BtcLean.Secp256k1
open BtcLean.Impl.Btcd.RiscV (readLE)
open X86.Verify.SequencePool.KeyHash (flagMemory flagRegisters LegacyScratch)
open X86.Verify.SequencePool.KeyHash.Backup (LoadedPair ReachedComparison)
open Core.SecpParse (Faithful)

set_option maxRecDepth 65536

variable {tx : Tx} {block : BtcLean.Block} {coins : List Coin} {i : Nat}
  {input : TxIn} {coin : Coin} {hash : List UInt8} {signature key : Token}
  {flags : Flags} {encode : Point → Vector UInt8 64}
  {compact : Nat → Nat → Vector UInt8 64}

/-- The same selected transaction and coins determine the loader,
the reachable return paths, the four public verdicts and both Core errors. -/
structure FourKeyHashObserved (encode : Point → Vector UInt8 64)
    (compact : Nat → Nat → Vector UInt8 64) (w : LegacyScratch)
    (flags : Flags) (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin)
    (hash : List UInt8) (signature key : Token) (size : hash.length = 20) (plain ok : Bool)
    (rv : Btcd.RiscV.State) (x : X86.State) (rc : Btcd.RiscV.State) (xc : X86.State) : Prop where
  /-- The actual btcd calls return on the selected constructor or Execute path. -/
  engines : GoKeyHashObserved flags tx i input coin hash signature key ok rv x
  /-- The two VerifyScript calls return after the corresponding cleanup paths. -/
  core : CoreKeyHashObserved encode compact w flags tx i input coin hash signature key size
    plain ok rc xc
  /-- The public Core registers and both caller error slots give the same decision. -/
  abi : (rc.regs 10 == 1) = ok ∧ (xc.regs 0 == 1) = ok ∧
    ((readLE rc.mem 0x4000 4).truncate 32 == 0) = ok ∧
    ((readLE xc.mem (flagRegisters flags 9) 4).truncate 32 == 0) = ok

/-- For every faithful Core object encoding and admitted scratch
choice, all four public calls on one input reach the Script verdict.
The two Go continuations also cover every allowed service response. -/
theorem agree_keyHash_four_with
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (combo : flags.witness = true → flags.p2sh = true)
    (rep : Faithful encode compact) (w : LegacyScratch) :
    GoKeyHash flags coins i tx input coin hash signature key ∧
    ∃ rv x rc xc, FourKeyHashObserved encode compact w flags tx i input coin hash
      signature key size (scriptCheck .none coins i tx) (scriptCheck flags coins i tx)
      rv x rc xc := by
  obtain ⟨run, rv, x, go⟩ :=
    agree_go_keyHash_of_weight weight member ordered selected spent seq pk size combo
  obtain ⟨rc, xc, core⟩ :=
    agree_core_keyHash_of_weight weight member ordered selected spent seq pk size combo rep w
  exact ⟨run, rv, x, rc, xc, go, core, core.abi ordered selected spent seq pk size⟩

/-- Two nonempty pushes in the represented P2PKH domain suffice to
obtain all four checked returns. The concrete service object layout
and scratch choices are independent of the verdict. -/
theorem agree_keyHash_four_of_weight
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (combo : flags.witness = true → flags.p2sh = true) :
    GoKeyHash flags coins i tx input coin hash signature key ∧
    ∃ rv x rc xc,
      FourKeyHashObserved Core.SecpParse.pointBytes Core.SecpParse.pairBytes
        (.uniform (fun _ => 0)) flags tx i input coin hash signature key size
        (scriptCheck .none coins i tx) (scriptCheck flags coins i tx) rv x rc xc :=
  agree_keyHash_four_with weight member ordered selected spent seq pk size combo
    Core.SecpParse.faithful_example (.uniform (fun _ => 0))

/-- All four caller PCs, both Go error interfaces, both Core return
registers and both Core status slots agree on this concrete run. -/
theorem FourKeyHashObserved.readbacks
    {w : LegacyScratch} {plain ok : Bool} {size : hash.length = 20}
    {rv rc : Btcd.RiscV.State} {x xc : X86.State}
    (run : FourKeyHashObserved encode compact w flags tx i input coin hash
      signature key size plain ok rv x rc xc) :
    (rv.pc = 0x5000 ∧ x.pc = 0x5000 ∧ rc.pc = 0x6200 ∧ xc.pc = 0x5000) ∧
    (if flags.witness = true ∧ tx.inputWitness i ≠ [] then
      (rv.regs 11 == 0) = ok ∧ (x.regs 3 == 0) = ok
    else (rv.regs 10 == 0) = ok ∧ (x.regs 0 == 0) = ok) ∧
    (rc.regs 10 == 1) = ok ∧ (xc.regs 0 == 1) = ok ∧
    ((readLE rc.mem 0x4000 4).truncate 32 == 0) = ok ∧
    ((readLE xc.mem (flagRegisters flags 9) 4).truncate 32 == 0) = ok :=
  ⟨⟨run.engines.pc.1, run.engines.pc.2, run.core.pc⟩, run.engines.abi, run.abi⟩

end BtcLean.Impl.ISA.Spend.FlaggedConstructors
