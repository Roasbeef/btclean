import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerMemory

/-!
  # The matched public key reaches the ECDSA checker

  The encoding returns supply all five arguments. In particular, the
  fourth argument points to the script after deletion, including the
  case where the signature is the twenty-byte commitment itself.

  Checked claims:
  * The checked caller reaches the mapped first virtual method.
  * Each earlier admissible response chain has such an entry, and
    one chain exists without any signature verification hypothesis.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open Eval.Checker
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {m : Memory} {ptr address array : Word}
  {v u entry s t z stub back done out : State}

open Eval.InlineInsert

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
variable {y x : State} {n : Nat} {link slot src dst : Word}

open Core.SequencePool (signatureBuffer)
variable {buffer : Word} {last first middle : State}

variable {heap heap' : Memory} {r : Nat → Word} {cursor : Word} {bytes : List UInt8}

variable {frag : List UInt8} {h deleted : Nat}

variable {i : Nat}

variable {start signed sigEntry keyEntry result : State} {target : Word}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The real dispatch reaches the loaded ECDSA method, with the input
vectors, script code, saved registers and link in the same state. -/
structure AtChecker (hash signature key : List UInt8) (ptr address array : Word)
    (v u entry : State) : Prop where
  /-- The method follows the same pair of successful encoding checks. -/
  path : ∃ result, CheckedEncodings hash signature key array ptr address v u result ∧
    CheckerCall array result entry
  /-- The method and both table slots are present in the final memory. -/
  mapped : CheckerImage entry.mem
  /-- Both original vectors and the active script code remain readable. -/
  memory : CheckerData hash signature key array ptr address entry.mem
  /-- The mode, flags, vectors and status pointers survive in the saved set. -/
  kept : entry.regs 3 = 0 ∧ entry.regs 13 = 0 ∧ entry.regs 5 = array ∧
    entry.regs 12 = array + 24 ∧ entry.regs 14 = registers 9 ∧ entry.regs 15 = sp + 178

/-- The restored caller registers and memory supply all checker inputs
at the target reached by the first virtual slot. -/
theorem CheckedEncodings.enter
    (h : CheckedEncodings hash signature key array ptr address v u result)
    (size : hash.length = 20) (limit : signature.length ≤ 520) :
    ∃ entry, AtChecker hash signature key ptr address array v u entry := by
  obtain ⟨entry, call⟩ := h.call size
  have current := (h.data size).after call.reads size limit
  obtain ⟨_, last, _, _, checks⟩ := h.1
  obtain ⟨_, _, _, prior⟩ := checks.prior
  obtain ⟨_, _, _, built⟩ := prior.returned.scan.start.1
  have r := built.pushed.returned
  have kept : ∀ j, j ∈ [3, 5, 12, 13, 14, 15] → entry.regs j = last.regs j :=
    fun j hj => (call.saved j hj).trans (checks.state.2.2.2.2.2 j hj)
  exact ⟨entry, ⟨result, h, call⟩, current.source.checker size, current,
    (kept 3 (by decide)).trans r.mode.1, (kept 13 (by decide)).trans r.mode.2,
    (kept 5 (by decide)).trans r.vectors.1, (kept 12 (by decide)).trans r.vectors.2,
    (kept 14 (by decide)).trans r.outputs.1, (kept 15 (by decide)).trans r.outputs.2⟩

/-- Every admissible earlier service reply for the supplied input and
matching output reaches the checked transaction method. -/
theorem reachChecker {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash) :
    ComparedThrough input.scriptSig.code.val hash signature.data key.data
      (fun array ptr address _ target u => ∃ entry,
        AtChecker hash signature.data key.data ptr address array target u entry) := by
  apply (reachCheckedEncodings seq pk size same).extend
  intro array ptr address fresh call result target invoked before u site released
  rintro ⟨state, checks⟩
  exact checks.enter size (seq.bounds signature (by simp)).2

/-- A concrete service chain reaches the method with these two actual inputs. -/
theorem existsChecker {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash) :
    ∃ array ptr address target u entry,
      AtChecker hash signature.data key.data ptr address array target u entry := by
  obtain ⟨array, ptr, address, _, target, u, path⟩ := (reachChecker seq pk size same).witness
  exact ⟨array, ptr, address, target, u, path⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
