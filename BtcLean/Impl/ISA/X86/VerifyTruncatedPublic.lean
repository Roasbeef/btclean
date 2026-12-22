import BtcLean.Impl.ISA.X86.VerifyTruncated
import BtcLean.Impl.ISA.X86.VerifySavedPairWeight
import BtcLean.Impl.ISA.Spend.BadUnlock

/-!
  # The reached x86-64 caller on a truncated first push

  The caller installs the selected input, spent output and witness
  projection. Its scriptSig storage runs from 0x2100 to 0x3000.
  The generic verifier proof covers the full base script bound when
  the caller supplies the corresponding readable range.

  Checked claims:
  * Any first read failure within the 3,840-byte caller window returns false.
  * The selected P2PKH spend also fails the independent scriptCheck.
  * The actual RET restores the caller and leaves 15 in its status slot.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Memory readLE)
open BtcLean.Impl.ISA.SpendImages (coreAMD64VerifyScriptBase)
open VerifyWitness (sp)
open Core.SplitScript (src)
open Core.Legacy (image)

set_option maxRecDepth 65536

variable {tx : Tx} {block : BtcLean.Block} {coins : List Coin} {i : Nat}
  {input : TxIn} {coin : Coin} {sig pk hash tail : List UInt8} {op : UInt8}

/-- For every flag word and witness projection, the caller takes
the failed unlocking path when the very first token is truncated. -/
theorem flagMemory.truncated (m : Memory) (empty : Bool) (flags : Script.Flags)
    (initial : sig = op :: tail) (short : sig.length ≤ 3840)
    (bad : Script.Token.read op tail = none) (small : pk.length ≤ 10000) :
    ∃ out, Truncated.Path permissions 0 sp 0x6000 0xc0ffee 0x5000 src sig
      ⟨coreAMD64VerifyScriptBase, flagRegisters flags, .unknown,
        flagMemory m empty sig pk, 0x6000⟩ out := by
  subst sig
  let supplied : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install m empty⟩
  have srcAt : src.toNat = 0x2100 := rfl
  have ctx := Split.context (sig := op :: tail) small
  have incoming := Split.original (sig := op :: tail) small
  exact Truncated.returns_truncated (r := flagRegisters flags) (f := .unknown)
    ctx incoming.1 rfl incoming.2 (flagRegisters.push flags).1
    (Split.unlockingInPage small short) (readable (by omega)) (short.trans (by decide)) bad

namespace Backup

/-- A truncated first scriptSig token for the selected P2PKH input
makes scriptCheck false. VerifyScript returns zero through a checked
RET with its original registers and TLS base and reports error 15. -/
theorem truncatedReturn_of_weight (flags : Script.Flags)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = op :: tail)
    (short : input.scriptSig.code.val.length ≤ 3840) (bad : Script.Token.read op tail = none)
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    let raw := image tx.body i coin
    let empty := (tx.inputWitness i).isEmpty
    let unlock := input.scriptSig.code.val
    let lock := coin.output.scriptPubKey.code.val
    LoadedPair flags tx i input coin ∧ Script.scriptCheck flags coins i tx = false ∧
    ∃ out, Truncated.Path permissions 0 sp 0x6000 0xc0ffee 0x5000 src unlock
      ⟨coreAMD64VerifyScriptBase, flagRegisters flags, .unknown,
        flagMemory raw empty unlock lock, 0x6000⟩ out ∧
      out.pc = 0x5000 ∧ out.fsBase = 0x6000 ∧ GetOp.Restored (flagRegisters flags) out.regs ∧
      out.regs 0 = 0 ∧ (readLE out.mem (flagRegisters flags 9) 4).truncate 32 = 15 := by
  intro raw empty unlock lock
  have small : coin.output.scriptPubKey.code.val.length ≤ 10000 := by
    rw [pk, Spend.keyHashLength size]
    decide
  have entry := flagMemory.entry raw empty flags short small
  have loaded : LoadedPair flags tx i input coin :=
    ⟨entry, entry.reads (Spend.TxLimits.of_weight weight member) selected⟩
  have rejected := Spend.scriptCheck_badUnlock flags ordered selected spent sig
    (show Spend.FirstFailure op tail 15 from .inl ⟨bad, rfl⟩)
    (by rw [← sig]; exact short.trans (by decide))
  obtain ⟨out, path⟩ := flagMemory.truncated raw empty flags sig short bad small
  obtain ⟨pc, tls, saved, no, status, _⟩ := path.readback
  exact ⟨loaded, rejected, out, path, pc, tls, saved, no,
    status (by change (0x4000 : BitVec 64) ≠ 0; decide)⟩

end Backup

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
