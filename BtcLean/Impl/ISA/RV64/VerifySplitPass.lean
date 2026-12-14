import BtcLean.Impl.ISA.RV64.VerifySplitUnlock
import BtcLean.Impl.ISA.RV64.VerifyPassNumber

/-!
  # The first stack item at the RV64 locking call

  With P2SH disabled there is no backup allocation. The verifier
  writes the flag bit and initializes the next execution record.
  Its two fills preserve both the active vector and the heap
  storage for the first stack item.

  Checked claims:
  * The second EvalScript sees the same one-slot array and payload.
  * Every previously protected range still reads as at entry.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word}
  {bias sp low guard canary fn move data stop : Word}
  {live remaining : Word → Prop} {response : State → Option State}
  {op : UInt8} {tail : List UInt8} {token : Script.Token}

/-- The verifier's writes to its own frame leave the owned payload
and header intact before the second interpreter call. -/
theorem passPayload {s t : State} {buf fresh ptr : Word} {bytes : List UInt8}
    (env : Zero p live remaining m bias sp guard canary r)
    (ctx : Context p m bias sp (r 15) fn)
    (body : Protected live sp low (r 15) (bias + coreRV64VerifyScriptBase) part.size)
    (stub : Protected live sp low (r 15) (bias + coreRV64MemsetPLTBase) coreRV64MemsetPLT.size)
    (slot : Protected live sp low (r 15) (bias + coreRV64MemsetSlot) 8)
    (runtime : Memset.Runtime p fn response) (off : r 13 &&& 1 = 0)
    (push : Pushed p live response (bias + coreRV64EvalScriptBase) move sp buf fresh ptr bytes s t)
    (start : UnlockPushed live bias sp low guard canary r m bytes fresh ptr t) :
    ∃ u, Memset.Via p fn response [sp + 345, sp + 386] t u ∧
      EvalCall (bias + coreRV64VerifyScriptBase) sp guard r 328 (r 11) 344 u ∧
      u.regs 18 = selectedWitness (bias + coreRV64VerifyScriptBase) (r 12) ∧
      readLE u.mem (sp + 8) 8 = 0 ∧
      EmptyCopy u.mem sp ∧ Saved u.mem sp canary r ∧
      Output.Header u.mem (sp + 56) fresh (fresh + 24) (fresh + 24) ∧
      Output.Holds u.mem fresh ptr (ptr + word bytes.length) bytes ∧
      ∀ a k, Protected live sp low (r 15) a k → readLE u.mem a k = readLE m a k := by
  obtain ⟨pc, yes, active, chosen, args, empty, saved, header, holds, keep⟩ := start
  obtain ⟨_, item, payload, _⟩ := push
  obtain ⟨u, path, next, witness, bit, effect, words, saves⟩ :=
    passStack (ctx.protectedReads body stub slot keep) runtime pc yes active args saved off
  have frame := env.frame.1.mono env.subset
  have status := fun nz => (env.reserved.status nz).1
  have vecSafe : Outside sp (r 15) fresh 24 :=
    ⟨(item.apart frame).flip, (item.apart env.reserved.frame).flip,
      fun nz => (item.apart (status nz)).flip⟩
  have bufSafe : Outside sp (r 15) ptr bytes.length :=
    ⟨(payload.apart (StackCopy.priorLive _ frame)).flip,
      (payload.apart (StackCopy.priorLive _ env.reserved.frame)).flip,
      fun nz => (payload.apart (StackCopy.priorLive _ (status nz))).flip⟩
  refine ⟨u, path, next, witness.trans chosen, bit.trans off, ?_, saves, ?_,
    ⟨holds.1.after fun i hi => effect _ _ (vecSafe.field i 8 hi),
      fun i hi => (effect.byte bufSafe hi).trans (holds.2 i hi)⟩,
    fun x k safe => (effect x k safe.2.2).trans (keep x k safe)⟩
  · unfold Keeps at words
    simpa (disch := decide) only [EmptyCopy, words] using empty
  · simp only [Output.Header, BitVec.add_assoc] at header ⊢
    unfold Keeps at words
    simpa (disch := decide) only [words] using header

end BtcLean.Impl.ISA.RV64.Verify
