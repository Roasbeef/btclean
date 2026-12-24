import BtcLean.Impl.ISA.RV64.VerifyZeroKeyTraceAll
import BtcLean.Impl.ISA.RV64.VerifyBothNullTrace
import BtcLean.Impl.ISA.RV64.VerifyZeroKeySignedTrace
import BtcLean.Impl.ISA.X86.VerifyZeroKeyPublic
import BtcLean.Impl.ISA.Spend.KeyHashZeroKey

/-!
  # Both Core verdicts for an empty public key

  The two Core binaries test the commitment first, then the signature
  encoding, and then refuse the empty key. We join their public returns
  for every bounded signature push, including an empty one.

  Checked claims:
  * Both Core callers return zero and Script rejects the same input.
  * Both status words equal the code of the first failed check.
  * Each state is reached from the loaded caller for the selected input.
-/

namespace BtcLean.Impl.ISA.Spend.FlaggedConstructors

open BtcLean.Script
open BtcLean.Impl.Btcd.RiscV (readLE)
open Core.Legacy (image)
open X86.Verify.SequencePool.KeyHash (flagRegisters flagMemory)
open X86.Verify.SequencePool.KeyHash.Backup (ReachedZeroKeyComparison ZeroKeyOutcome
  existsZeroKeyReturn_of_weight zeroKeyStatus)
open RV64.VerifySplitFixture.Flagged (ZeroKeyExecution emptyKeyStatus emptyKeyStatus_eq
  zeroKeyTrace_of_weight zeroKeyBothNullTrace_of_weight zeroKeySignedTrace_of_weight)

set_option autoImplicit false
set_option maxRecDepth 65536

variable {tx : Tx} {block : BtcLean.Block} {coins : List Coin} {i : Nat}
  {input : TxIn} {coin : Coin} {hash : List UInt8} {signature : Token} {op : UInt8}
  {flags : Flags}

/-- The first check that fails for an empty key: the commitment, the
signature encoding, or the key itself. -/
def zeroKeyCode (flags : Flags) (hash signature : List UInt8) : BitVec 32 :=
  if Hash160.hash160 [] = hash then
    if Interpreter.checkSignatureEncoding flags signature = .error .sigDer then 23 else 2
  else 11

/-- No code of an empty key is the success code. -/
theorem zeroKeyCode_ne (flags : Flags) (hash signature : List UInt8) :
    (zeroKeyCode flags hash signature == 0) = false := by
  unfold zeroKeyCode
  split_ifs <;> decide

/-- Both Core executions with their public observations. -/
structure CoreZeroKeyObserved (flags : Flags) (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin)
    (hash : List UInt8) (signature : Token) (ok : Bool)
    (rc : Btcd.RiscV.State) (xc : X86.State) : Prop where
  /-- The RV64 trace starts at the loaded VerifyScript caller. -/
  rv64 : ZeroKeyExecution flags tx i input coin rc
  /-- The x86-64 path reaches the comparison and then its public return. -/
  amd64 :
    let raw := image tx.body i coin
    let empty := (tx.inputWitness i).isEmpty
    let _caller : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install raw empty⟩
    ∃ origin target u,
      ReachedZeroKeyComparison flags (flagMemory raw empty input.scriptSig.code.val
        coin.output.scriptPubKey.code.val) input.scriptSig.code.val hash signature.data
        origin target u ∧
      ZeroKeyOutcome flags hash signature.data origin target u xc
  /-- Each return restores its caller's instruction address. -/
  pc : rc.pc = 0x6200 ∧ xc.pc = 0x5000
  /-- Both result registers hold zero. -/
  regs : rc.regs 10 = 0 ∧ xc.regs 0 = 0
  /-- Both status words name the first failed check. -/
  status : (readLE rc.mem 0x4000 4).truncate 32 = zeroKeyCode flags hash signature.data ∧
    (readLE xc.mem (flagRegisters flags 9) 4).truncate 32 = zeroKeyCode flags hash signature.data
  /-- Script rejects the input. -/
  verdict : ok = false

/-- For an empty key and any bounded signature push both Core callers
return the rejection of the independent interpreter. -/
theorem agree_core_zeroKey_of_weight
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (push : ZeroKeyPush input.scriptSig.code.val signature op)
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    ∃ rc xc, CoreZeroKeyObserved flags tx i input coin hash signature
      (scriptCheck flags coins i tx) rc xc := by
  have first : ∃ rc, ZeroKeyExecution flags tx i input coin rc ∧ rc.pc = 0x6200 ∧
      rc.regs 10 = 0 ∧
      (readLE rc.mem 0x4000 4).truncate 32 = zeroKeyCode flags hash signature.data := by
    by_cases same : Hash160.hash160 [] = hash
    · by_cases null : signature.data = []
      · obtain ⟨_, _, rc, path, pc, _, bit, code, _⟩ :=
          zeroKeyBothNullTrace_of_weight flags weight member ordered selected spent push null pk
            size same
        refine ⟨rc, path, pc, bit, code.trans ?_⟩
        rw [zeroKeyCode, ite_eq_left same, null]
        simp [Interpreter.checkSignatureEncoding]
      obtain ⟨_, _, rc, path, pc, _, bit, code, _⟩ :=
        zeroKeySignedTrace_of_weight flags weight member ordered selected spent push null pk
          size same
      refine ⟨rc, path, pc, bit, code.trans ?_⟩
      rw [zeroKeyCode, ite_eq_left same]
      by_cases bad : Interpreter.checkSignatureEncoding flags signature.data = .error .sigDer
      · rw [ite_eq_left bad]
        exact (emptyKeyStatus_eq flags signature.data).mpr bad
      rw [ite_eq_right bad]
      have other := mt (emptyKeyStatus_eq flags signature.data).mp bad
      unfold emptyKeyStatus at other ⊢
      split_ifs at other ⊢
      · rfl
      exact absurd rfl other
    obtain ⟨_, _, rc, _, path, pc, _, bit, code, _⟩ :=
      zeroKeyTrace_of_weight flags weight member ordered selected spent push pk size same
    exact ⟨rc, path, pc, bit, code.trans (ite_eq_right same).symm⟩
  obtain ⟨rc, path, pc, bit, code⟩ := first
  obtain ⟨_, no, origin, target, u, xc, reached, outcome, back, _, _, zero, word⟩ :=
    existsZeroKeyReturn_of_weight flags weight member ordered selected spent ⟨op, push⟩ pk size
  refine ⟨rc, xc, path, ⟨origin, target, u, reached, outcome⟩, ⟨pc, back⟩, ⟨bit, zero⟩,
    ⟨code, word.trans ?_⟩, no⟩
  unfold zeroKeyStatus zeroKeyCode
  split_ifs <;> rfl

/-- Both result registers and both status words give the Script verdict. -/
theorem CoreZeroKeyObserved.abi {ok : Bool} {rc : Btcd.RiscV.State} {xc : X86.State}
    (run : CoreZeroKeyObserved flags tx i input coin hash signature ok rc xc) :
    (rc.regs 10 == 1) = ok ∧ (xc.regs 0 == 1) = ok ∧
    ((readLE rc.mem 0x4000 4).truncate 32 == 0) = ok ∧
    ((readLE xc.mem (flagRegisters flags 9) 4).truncate 32 == 0) = ok := by
  obtain ⟨_, _, _, ⟨one, two⟩, ⟨three, four⟩, no⟩ := run
  rw [one, two, three, four, zeroKeyCode_ne, no]
  decide

end BtcLean.Impl.ISA.Spend.FlaggedConstructors
