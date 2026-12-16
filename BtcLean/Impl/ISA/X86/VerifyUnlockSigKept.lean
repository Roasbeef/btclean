import BtcLean.Impl.ISA.X86.VerifyUnlockSigResume

/-!
  # The insertion preserves the copied locking script and the input stack

  The insert helper is below the builder. Its only other writes are
  in the script immediately after the 32-byte scriptCode. The frame
  below excludes those two ranges, keeping every caller save live.

  Checked claims:
  * The original scriptCode and its complete 25 bytes survive.
  * The two original payloads, array, caller frames and images remain live.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open Eval.Signature
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {m : Memory} {ptr address array : Word}
  {v u entry s t z stub back done out : State}

open Eval.InlineInsert

/-- A read outside both the helper's spills and the output script
has its value from entry to the insertion. -/
theorem InsertReturn.frame {n : Nat} (h : InsertReturn n z out) (a : Word) (k : Nat)
    (stack : DisjointRead (insertSP - 8) 64 a k)
    (script : DisjointRead (helperSP + 80) 32 a k) :
    readLE out.mem a k = readLE z.mem a k := by
  obtain ⟨_, _, _, st, _⟩ := h.via
  rw [h.mem, inserted_kept st _ _ stack script]

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The 25-byte locking program is still stored in the preceding
inline object when the signature builder regains control. -/
theorem SignatureInsert.locking
    (h : SignatureInsert hash signature key array ptr address v u entry s t z)
    (ret : InsertReturn signature.length z out) (size : hash.length = 20) :
    Core.Storage out.mem (helperSP + 48) (helperSP + 48) 25 ∧
      Core.ScriptRange out.mem (helperSP + 48) (helperSP + 73)
        (Script.payToPubKeyHashScript hash) := by
  have start : Scan.Framed t.mem z.mem (builderSP - 8) 80 := by
    intro a n gap
    exact h.called.kept (gap.storeField 8 72 (by decide))
      (fun i hi => le_trans (by decide) (gap i hi))
  constructor
  · obtain ⟨stub, _, _, st, _⟩ := ret.via
    rw [ret.mem, inserted, ← st.mem]
    have first := h.start.code.after start (separate (by decide) (by decide) (by decide))
    have second := first.after (AtShift.frame st) (separate (by decide) (by decide) (by decide))
    exact second.after (placedFrame _ _) (separate (by decide) (by decide) (by decide))
  apply h.start.view.after
  intro i hi
  rw [Spend.keyHashLength size] at hi
  have gap {base : Word} {k : Nat} (apart : DisjointRead base k (helperSP + 48) 25) :=
    apart.field i 1 hi
  have agree := (ret.frame _ _ (gap (separate (by decide) (by decide) (by decide)))
    (gap (separate (by decide) (by decide) (by decide)))).trans
      (start _ _ (gap (separate (by decide) (by decide) (by decide))))
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at agree
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) agree

/-- Both original operands and both caller frames survive the checked
nested return, as do the source bytes and executable images. -/
theorem SignatureInsert.live
    (h : SignatureInsert hash signature key array ptr address v u entry s t z)
    (ret : InsertReturn signature.length z out) :
    Source hash out.mem ∧ Caller out.mem ∧
      MainStack permissions live out.mem sp array 4 [(ptr, signature), (address, key)] := by
  refine ⟨h.source.after fun a n external => ret.frame _ _
    (external.2.storeField 3728 64 (by decide)) (external.2.storeField 3960 32 (by decide)),
    h.caller.after fun a n _ gap _ _ _ => ret.frame _ _
      (gap.storeField 3728 64 (by decide)) (gap.storeField 3960 32 (by decide)), ?_⟩
  apply h.stack.after
  · apply h.stack.header.after
    intro i hi
    exact ret.frame _ _
      ((separate (by decide) (by decide) (by decide) :
        DisjointRead (insertSP - 8) 64 (sp + 1984#64) 24).field i _ hi)
      ((separate (by decide) (by decide) (by decide) :
        DisjointRead (helperSP + 80) 32 (sp + 1984#64) 24).field i _ hi)
  intro a n away
  exact ret.frame _ _ (away _ _ (held (by decide))) (away _ _ (held (by decide)))

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
