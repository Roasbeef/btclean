import BtcLean.Impl.ISA.X86.EngineWitnessFlagTag
import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireDriverReturn
import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireSecondCall
import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireSignerReturn
import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireSecondCode
import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireSignerHistory

/-!
  # The ordinary x86-64 digest at the verifier return

  Both hash services answer the operands produced at their measured
  call sites. The driver and signer each return to their own caller.

  Checked claims:
  * Every pair of replies yields the specified digest slice.
  * The verifier recovers its own protected caller state.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE)
open Spend SpendImages Tokenizer
open RV64.EngineWitness (Segment live old window separate outside interval)
open X86.NewEngine X86.Execute
open KeyHash
open BtcLean.Script

set_option maxRecDepth 65536

variable {i : Nat} {signature : Script.Token} {method : UInt8} {flags : Script.Flags}
  {m : Memory} {a b j s t u v : State} {sig hash : List UInt8} {input : TxIn} {tx : Tx}

variable {q x y : State} {result : Memory}

/-- The two checked digest calls restore the measured signer and the
original slice, including the memory identity across both returns. -/
def DigestThrough (tx : Tx) (i : Nat) (hash : List UInt8) (signature : Token)
    (method : UInt8) (u v : State) (next : State → Prop) : Prop :=
  let code := keyHashCode hash signature.data
  let prior := Sighash.legacyPreimage code tx.body i method.toUInt32
  ∃ space : TxCopy.Buffers permissions tx.body,
    let access := hashAccess space.outputs.grant
    ∃ s, X86.CheckedTrace access v s ∧ WireSumRequest access prior s ∧
      s.fsBase = v.fsBase ∧ Scan.Framed v.mem s.mem driverSP 8 ∧
      ∀ first, ∃ t k, WireSumGrant access first prior s t ∧
        X86.CheckedTrace access t k ∧ SecondCall access prior k ∧
        k.fsBase = t.fsBase ∧ Scan.Framed t.mem k.mem driverSP 8 ∧
        ∀ second, ∃ h d e l c, SecondGrant access second prior k h ∧ DriverHeld h.mem ∧
          PatternCode h.mem ∧ X86.CheckedTrace access h d ∧ X86.Returns access d (· = e) ∧
          DriverReturned h e ∧ PatternCode e.mem ∧ X86.CheckedTrace access e l ∧
          X86.Returns access l (· = c) ∧ SignerReturned u e c ∧
          ShaReply.argument c.mem (c.regs 0) (c.regs 3) =
            (Sighash.legacy code tx i method.toUInt32).bytes ∧ next c

/-- Every pair of hash replies restores the original signer and
returns the exact digest to the linked signature verifier. -/
theorem readDigest
    (ready : MessageReady q.mem (Sighash.legacyPreimage (keyHashCode hash signature.data)
      tx.body i method.toUInt32) v)
    (site : LegacyHashAt m tx.body i hash signature.data method j s u)
    (frame : SignerFrame u v) (allocation : SigningGrant result x y)
    (space : TxCopy.Buffers permissions tx.body) (valid : i < tx.body.inputs.val.length)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i))
    {next : State → Prop}
    (go : ∀ {e c}, SignerReturned u e c →
      ShaReply.argument c.mem (c.regs 0) (c.regs 3) =
        (Sighash.legacy (keyHashCode hash signature.data) tx i method.toUInt32).bytes → next c) :
    DigestThrough tx i hash signature method u v next := by
  have prev := wirePrior space
  obtain ⟨s, path, req, fs, push⟩ := ready.sum space
  refine ⟨space, s, path, req, fs, push, ?_⟩
  intro first
  obtain ⟨t, reply⟩ := req.grant prev first
  obtain ⟨k, call, arg, segment, link⟩ := reply.submit prev
  refine ⟨t, k, reply, call, arg, segment, link, ?_⟩
  intro second
  obtain ⟨h, grant⟩ := arg.grant second
  have code := (reply.retained ready push link).after grant.kept
  obtain ⟨d, e, trace, ret, state⟩ := grant.restore prev
  have pattern : PatternCode e.mem := by
    rw [state.mem]
    exact code.after (delivered_kept _)
  have now := state.signer grant ((reply.signer (frame.push push fs)).push link segment)
  obtain ⟨l, c, run, leave, returned⟩ := state.finish site now allocation prev
  have digest : ShaReply.argument c.mem (c.regs 0) (c.regs 3) =
      (Sighash.legacy (keyHashCode hash signature.data) tx i method.toUInt32).bytes := by
    rw [returned.bytes, state.digest, ← grant.caller.1]
    exact grant.digest valid regular
  exact ⟨h, d, e, l, c, grant, grant.held, code, trace, ret, state, pattern, run, leave,
    returned, digest, go returned digest⟩

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
