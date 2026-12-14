import BtcLean.Impl.ISA.RV64.VerifySplitContext
import BtcLean.Impl.ISA.RV64.VerifyDupTable
import BtcLean.Impl.ISA.RV64.EvalDupReturn

/-!
  # RV64 locking OP_DUP above the unlocking item

  Checked claims:
  * The live dispatch table and the inherited one-slot stack lead
    to a checked return with two copies of the original bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.TokenizerImages

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {s t u : State}
  {bias base move sp low guard canary fn data stop fresh ptr buf array addr : Word}
  {live remaining : Word → Prop} {response : State → Option State} {n : Nat}
  {op : UInt8} {token : Script.Token} {tail bytes : List UInt8}

/-- The second evaluation grows one slot to two and returns through
the actual linked instruction after the checked allocation services. -/
def DupPushed (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (bias move sp fresh ptr array addr : Word) (bytes : List UInt8) (s t : State) : Prop :=
  (∃ back before, Eval.Dup.Run p live response
      (bias + coreRV64EvalScriptBase) move (child sp) fresh ptr array addr bytes s back ∧
    CheckedTrace p back before ∧ (∃ width, fetch before = some (.jalr 0 1 0, width)) ∧
    CheckedStep p before t) ∧
  Eval.Payload.Sequence.Success p live s.regs (child sp) array 2 [(ptr, bytes), (addr, bytes)]
    s.mem t

/-- The second interpreter returns the inherited item and a fresh copy. -/
theorem lockingDup
    (ctx : Eval.Payload.Sequence.Context p live s.mem s.regs bias move (child sp) guard canary
      data stop [0x76])
    (prior : Eval.Payload.Sequence.Inherited p live s.mem s.regs [(ptr, bytes)] fresh 1)
    (call : EvalCall (bias + coreRV64VerifyScriptBase) sp guard r 328 (r 11) 344 s)
    (pos : 0 < bytes.length) (bound : bytes.length ≤ 520)
    (dispatch : DupTable p live m bias sp low (r 15))
    (space : child sp = low + 144)
    (keep : ∀ x k, Protected live sp low (r 15) x k → readLE s.mem x k = readLE m x k)
    (lib : PairLibrary p live bias move sp (r 15) s.mem bytes.length)
    (runtime : Eval.Dup.Runtime p live response
      (bias + coreRV64EvalScriptBase) move (child sp) fresh ptr bytes s) :
    ∃ array addr t, DupPushed p live response bias move sp fresh ptr array addr bytes s t := by
  obtain ⟨table, apart, reader, read⟩ := dispatch.after space call keep
  have target := call.1
  rw [eval_location] at target
  have entry : (⟨bias + coreRV64EvalScriptBase, s.regs, s.mem⟩ : State) = s := by rw [← target]
  obtain ⟨array, addr, back, path, last, t, trace, ret, step, post⟩ :=
    Eval.Dup.returns_dup (response := response)
      ctx prior pos bound table apart reader read (lib.after call (fun _ _ _ => rfl))
      (by rw [entry]; exact runtime)
  rw [entry] at path
  exact ⟨array, addr, t, ⟨back, last, path, trace, ret, step⟩, post⟩

end BtcLean.Impl.ISA.RV64.Verify
