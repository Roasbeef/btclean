import BtcLean.Impl.ISA.X86.VerifyStackRequest

/-!
  # P2PK on x86-64 through EvalChecksig

  The interpreter's call meets the helper's conditions, and the helper's
  answer is what the rest of the verifier relies on. This module composes the
  two for every P2PK input.

  Checked claims:
  * The run from EvalChecksig's entry reaches its return with the answer of
    the reference rule.
  * That run needs only the storage functions, memcpy, memmove and the
    virtual call of the signature checker.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.StackBackup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged (backup)
open BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup (cell area place cell_toNat area_toNat)
open VerifyWitness (sp)

set_option maxRecDepth 65536

open Core.SequencePool (headers)
open Spend (checkSigAnswer)
open CheckSig (CheckerCall versionWord)

variable {flags : Script.Flags} {sig pk : List UInt8} {signature key : Script.Token} {p : Word}
  {m : Memory} {s t c z u : State} {empty : Bool} {next capacity k need : Nat}
  {H : Heap (Data permissions)} {lib : Library} {post : State → Prop}

/-- EvalChecksig answers the interpreter's call with the reference rule,
given the signature checker's answer to its one virtual call. -/
theorem KeyRun.helper {ctx : SpendContext} (cover : lib.Covers (heapLibrary H))
    (run : KeyRun flags m sig pk signature key empty p capacity next t s c z u)
    (small : pk.length ≤ 10000) (short : signature.data.length ≤ 520)
    (bound : key.data.length ≤ 520)
    (held : Reserved H u.mem) (room : H.room u.mem (k + need + 20))
    (check : CheckerCall permissions H lib post u.mem k need 0x6000 helperStack (headers next)
      (headers next + 24) (registers 8) CheckSig.checkRule .base
      (Script.ecdsaScriptCode .base pk signature.data)
      (ctx.checkEcdsa signature.data key.data (Script.ecdsaScriptCode .base pk signature.data)
        .base))
    (after : ∀ v, Replied (checkSigAnswer flags ctx .base pk signature.data key.data) c v →
      Served permissions lib post v) :
    Served permissions lib post u := by
  have early := run.pushed.earlier.append (bytes := key.data) (by simp) bound
  have request := run.call.request run.lock small run.handled.most early short held room
  refine CheckSig.evalChecksig cover request (by rw [run.call.tls]; exact check) fun v done =>
    after v (replied done held run.call run.handled.mem)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.StackBackup
