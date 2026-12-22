import BtcLean.Impl.ISA.RV64.VerifyKeyHashCheckerTakeMode
import BtcLean.Impl.ISA.Core.CheckerFields

/-!
  # RV64 Core passes the signature hash arguments

  The checker reads the transaction, index and cache from its caller.
  The amount travels by address. The base signature version is zero and
  the mode comes from the byte just removed from the signature vector.

  Checked claims:
  * The linked call reaches SignatureHash and installs its real link.
  * Its four caller-dependent arguments are reads from the same checker.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {n width : Nat}
  {ptr address array : Word} {hash signature key : List UInt8}
  {s t u v w x y z b : State}

open VerifyWitness (sp)
open VerifySequenceFixture (kept live)
open Core.SequencePool (reader)
open Eval.Payload.Sequence (Store)
open BtcLean.Script (findAndDelete payToPubKeyHashScript pushEncoding)
open Verify (child)

open Core.SequencePool (headers)
open VerifySequenceFixture (readable regs releases)
open VerifySequencePool (respond)
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.SpendImages
open Tokenizer (Keeps)

variable {out : State}

open VerifyWitness (allocate)
open Core.SequencePool (signatureBuffer)

variable {method : UInt8} {tx amount : Word} {i : Nat}

/-- The signature hash receives the output area, script, transaction,
input, mode, amount address, version and cache in the ABI registers. -/
def HashArgs (method : UInt8) (m : Memory) (q : Nat → Word) : Prop :=
  q 1 = coreRV64CheckECDSASignatureBase + 316 ∧ q 2 = deleteFrame ∧
  q 10 = deleteFrame + 32 ∧ q 11 = checkFrame + 56 ∧
  q 12 = readLE m (0x4800 + 8) 8 ∧
  q 13 = ((readLE m (0x4800 + 20) 4).truncate 32).signExtend 64 ∧
  q 14 = word method.toNat ∧ q 15 = 0x4800 + 24 ∧ q 16 = 0 ∧
  q 17 = readLE m (0x4800 + 32) 8

/-- The checked argument setup and call leave memory unchanged,
retain the local key and signature pointers and set the actual link. -/
theorem checkerHashCallWith {bits : Word}
    (mapped : Text.Mapped coreRV64CheckECDSASignatureBase coreRV64CheckECDSASignature m)
    (ex : TextAccess permissions coreRV64CheckECDSASignatureBase
      coreRV64CheckECDSASignature.size)
    (args : CheckerArgsWith array r bits) (held : SignatureLive r q n)
    (mode : q 14 = word method.toNat) :
    CheckedArrives permissions ⟨coreRV64CheckECDSASignatureBase + 288, q, m⟩ (fun t =>
      t.pc = coreRV64SignatureHashBase ∧ HashArgs method m t.regs ∧
      CheckerLive r t.regs ∧ t.regs 8 = 0x4800 ∧ t.regs 9 = deleteFrame + 8 ∧
      t.regs 19 = checkFrame + 56 ∧ t.regs 21 = deleteFrame + 32 ∧ t.regs 22 = checkedKey ∧
      t.mem = m) := by
  obtain ⟨_, obj, _, _, script, ver, _⟩ := args
  obtain ⟨liveAt, checker, _, code, base, _, keyPtr, _⟩ := held
  rv_window mapped ex
  rw [checker, obj, liveAt.1, code, script, base, ver]
  refine ⟨access (by decide), access (by decide), access (by decide), ?_⟩
  exact ⟨_, .refl, rfl, ⟨rfl, liveAt.1, rfl, rfl, rfl, rfl, mode, rfl, rfl, rfl⟩,
    liveAt, checker.trans obj, rfl, code.trans script, rfl, keyPtr, rfl⟩

/-- The checked argument setup and call leave memory unchanged,
retain the local key and signature pointers and set the actual link. -/
theorem checkerHashCall
    (mapped : Text.Mapped coreRV64CheckECDSASignatureBase coreRV64CheckECDSASignature m)
    (ex : TextAccess permissions coreRV64CheckECDSASignatureBase
      coreRV64CheckECDSASignature.size)
    (args : CheckerArgs array r) (held : SignatureLive r q n) (mode : q 14 = word method.toNat) :
    CheckedArrives permissions ⟨coreRV64CheckECDSASignatureBase + 288, q, m⟩ (fun t =>
      t.pc = coreRV64SignatureHashBase ∧ HashArgs method m t.regs ∧
      CheckerLive r t.regs ∧ t.regs 8 = 0x4800 ∧ t.regs 9 = deleteFrame + 8 ∧
      t.regs 19 = checkFrame + 56 ∧ t.regs 21 = deleteFrame + 32 ∧ t.regs 22 = checkedKey ∧
      t.mem = m) := by
  exact checkerHashCallWith (bits := 0) mapped ex args held mode

/-- Once the caller has supplied the selected checker fields, the
callee sees the same transaction, index, amount and absent cache. -/
theorem HashArgs.selected (h : HashArgs method m q)
    (fields : Core.CheckerFields m 0x4800 tx i amount) (small : i < 2 ^ 31) :
    q 12 = tx ∧ q 13 = word i ∧ readLE m (q 15) 8 = amount ∧ q 17 = 0 := by
  obtain ⟨_, _, _, _, body, idx, _, amt, _, cache⟩ := h
  rw [body, idx, amt, cache, fields.txPtr, fields.index, fields.amountValue, fields.cache]
  exact ⟨rfl, Tokenizer.extend_small small, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
