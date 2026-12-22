import BtcLean.Impl.ISA.X86.EvalInitialPushed
import BtcLean.Impl.ISA.X86.VerifyUnlockFlagUnlock

/-!
  # Returning a null signature and nonempty key to x86-64 VerifyScript

  The first interpreter takes the original arguments from the verifier.
  The P2SH decision is still pending at the reached caller instruction.

  Checked claims:
  * The original flag word and witness reach the linked interpreter.
  * The checked RET returns two physical headers at VerifyScript+324.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {s t u v w first entry middle signed result : State}
  {flags : Script.Flags} {signature key : List UInt8} {m : Memory}
  {array ptr address slot pc link : Word} {ok : Bool}

open VerifyWitness (low)
open Core.SplitScript (src)
open BtcLean.Impl.ISA.SpendImages
open Core.SequencePool (headers payload reader Earlier)
open Core.StackItems (Backed Contents withItems)
open Eval.Payload.Initial (KeyPath Published)
variable {sig pk hash : List UInt8} {left right token : Script.Token} {empty : Bool}


/-- A linked call from the original verifier, the two pushes and the actual
interpreter RET return the occupied null slot and the key to that caller. -/
structure NullUnlocked (m : Memory) (empty : Bool) (flags : Script.Flags)
    (sig pk : List UInt8) (token : Script.Token) (t : State) : Prop where
  /-- The caller's complete scriptSig consists of OP_0 and the key. -/
  seq : Spend.EmptySignaturePush sig token
  /-- The path uses one caller, one interpreter entry and one physical return. -/
  path : ∃ s back last,
    CheckedTrace permissions ⟨coreAMD64VerifyScriptBase, flagRegisters flags,
      .unknown, flagMemory m empty sig pk, 0x6000⟩ s ∧
    UnlockingCall coreAMD64VerifyScriptBase sp 0x6000 0xc0ffee
      (flagRegisters flags) (flagMemory m empty sig pk) s ∧
    KeyPath token.data s back ∧ CheckedTrace permissions back last ∧
    firstDecode (parcels last.mem last.pc) 15 = some (.ret, 1) ∧
    CheckedStep permissions last t ∧
    Published permissions live s.regs sp low 0x6000 (flagRegisters flags 9)
      (coreAMD64VerifyScriptBase + 324) (headers 2) 2 [(0, []), (payload 1, token.data)] s.mem t
  /-- The key consumed the second index. The copy import is still installed. -/
  supply : Supply t.mem 2

/-- With any consensus flags and witness projection, the original scriptSig
returns its empty signature below the complete nonempty key. -/
theorem flagMemory.unlockEmpty (m : Memory) (empty : Bool) (flags : Script.Flags)
    (seq : Spend.EmptySignaturePush sig token) (small : pk.length ≤ 10000) :
    ∃ t, NullUnlocked m empty flags sig pk token t := by
  let supplied : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install m empty⟩
  have short := seq.length.trans (by decide : 526 ≤ 3840)
  have srcAt : src.toNat = 0x2100 := rfl
  have allowed := flagRegisters.push flags
  have res := resources m empty flags sig small
  have ctx := Split.context (sig := sig) small
  have unlock := Split.unlockingInPage small short
  obtain ⟨_, s, path, start⟩ := reachUnlocking (r := flagRegisters flags) (f := .unknown)
    ctx (Split.original small).1 rfl allowed.1
  obtain ⟨prog, env, nulls, apart, policy, initial⟩ :=
    res.unlockAdmitted ctx allowed.2.1 unlock (held (by omega))
      (separate (by decide) (by omega)
        (.inr (le_trans (by omega : src.toNat + sig.length ≤ 0x3000) (by decide))))
      (readable (by omega)) (held (by decide +kernel)) path start
  have object : Eval.Numeric.Outside live low (s.regs 7) (s.regs 6) 32 := by
    rw [start.1.2.2.2.2.2.1, start.1.2.2.2.2.2.2.1]
    rw [show flagRegisters flags 7 = registers 7 by rfl]
    exact ⟨held (by decide), separate (by decide) (by decide) (by decide),
      unlock.object.1.storeField 1984 24 (by decide)⟩
  have supply : Supply s.mem 0 :=
    (Split.supply (sig := sig) small).frame (fun _ safe => path.frame safe)
  have result := Eval.Payload.Initial.returns_emptySignature (f := s.flags)
    prog env nulls apart object policy supply seq
  change (⟨coreAMD64EvalScriptBase, s.regs, s.flags, s.mem, 0x6000⟩ : State) = s at initial
  rw [initial] at result
  obtain ⟨back, run, ready, last, t, trace, retOp, step, done⟩ := result
  exact ⟨t, seq, ⟨s, back, last, path, start, run, trace, retOp, step, done⟩,
    ready.path (trace.tail step)⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
