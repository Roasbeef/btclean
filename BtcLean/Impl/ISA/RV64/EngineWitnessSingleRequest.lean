import BtcLean.Impl.ISA.RV64.EngineWitnessSigningCut
import BtcLean.Impl.ISA.RV64.ExecuteSigningSingle
import BtcLean.Impl.ISA.SingleInfo

/-!
  # The missing-output digest allocation request on RV64

  Checked claims:
  * The allocator receives the exact linked 32-byte array type.
  * The original verifier link and stack guard remain available.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Script

set_option maxRecDepth 32768

variable {i : Nat} {sig h bytes : List UInt8} {signature key : Script.Token}
  {body : TxBody} {input : TxIn} {method : UInt8} {m heap : Memory}
  {j s t u v : State} {offset : Word}

variable {a b : State}

/-- The reached allocator request, with the same saved return link
and two mapped descriptors specifying a 32-byte result. -/
structure SingleRequest (v a : State) : Prop where
  /-- The callee is reached through its trampoline. -/
  trace : CheckedTrace permissions v a
  /-- The argument, caller and executable are those of this call. -/
  call : ObjectCall permissions signingSP 0x6000 (btcdRV64CalcSignatureHashBase + 96)
    btcdRV64SingleTypeBase btcdRV64SingleType 32 a
  /-- The passed array refers to the mapped byte element type. -/
  typed : SingleInfo a.mem btcdRV64SingleTypeBase btcdRV64ByteTypeBase
  /-- This path does not write memory. -/
  mem : a.mem = v.mem
  /-- The goroutine bound is still the constructor's bound. -/
  guard : readLE a.mem (0x6000 + 16) 8 = 0x7000
  /-- The caller link stored at entry is still available. -/
  saved : readLE a.mem signingSP 8 = btcdRV64BaseSigVerifierVerifyBase + 76

/-- The missing-output branch passes the linked 32-byte array type
to newobject with the exact return site and original saved link. -/
theorem SigningCut.request (cut : SigningCut u v 84)
    (entry : LegacyHashAt m body i h bytes method j t u) :
    ∃ a, SingleRequest v a := by
  have code := entry.code.after cut.kept
  have run := entry.runtime.after cut.kept
  have array := entry.helpers.single.after cut.kept
  have info := SingleInfo.rv64 array.1 run.byte.1
  obtain ⟨a, path, pc, link, sp, g, arg, mem⟩ :=
    signingRequest (r := v.regs) code.1 code.2.1 run.allocateJump.1 run.allocateJump.2.1
  rw [← cut.pc] at path
  refine ⟨a, path, ?_, by rw [mem]; exact info, mem, ?_, ?_⟩
  · refine ⟨pc, link, sp.trans cut.caller.1, g.trans (cut.caller.2.trans entry.caller.2),
      arg, ?_⟩
    rw [arg, mem]
    exact ⟨run.allocate.1, run.allocate.2.1, array.1, array.2.1, info.size⟩
  · rw [mem, cut.mem, signingSaved_frame, entry.guard]
    exact separate (by decide) (by decide) (by decide)
  rw [mem, cut.mem, signingSaved, show signingSP + 0 = signingSP by decide]
  repeat' first
    | rw [Scan.read_eight]
    | rw [DisjointRead.read_store]
    | exact separate (by decide) (by decide) (by decide)
  exact entry.link

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
