import BtcLean.Impl.ISA.X86.VerifyUnlockSigWide
import BtcLean.Impl.ISA.X86.VerifyUnlockSigMedium

/-!
  # Both input vectors survive the complete signature header

  The output object is adjacent to the inline locking program.
  Its changes and the calls below the builder canary are disjoint
  from the saved interpreter registers, active slots and payloads.

  Checked claims:
  * The locking script and the original signature and key remain live.
  * Every allowed signature length reaches the common payload site.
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

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
variable {y x : State} {n : Nat} {link slot src dst : Word}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The adjacent 25-byte program and its header are disjoint from
the new scratch and output writes. -/
theorem SignatureMarker.keepLocking
    (h : SignatureMarker hash signature key array ptr address v u entry s t z out)
    (size : hash.length = 20) (frame : HeaderReads out.mem y.mem) :
    Core.Storage y.mem (helperSP + 48) (helperSP + 48) 25 ∧
      Core.ScriptRange y.mem (helperSP + 48) (helperSP + 73)
        (Script.payToPubKeyHashScript hash) := by
  have below : DisjointRead (insertSP - 8) 80 (helperSP + 48) 32 :=
    separate (by decide) (by decide) (by decide)
  have above : DisjointRead pushObject 32 (helperSP + 48) 32 :=
    separate (by decide) (by decide) (by decide)
  have count : readLE y.mem (helperSP + 48 + 28) 4 =
      readLE out.mem (helperSP + 48 + 28) 4 :=
    frame _ _ (below.field 28 4 (by decide)) (above.field 28 4 (by decide))
  have addr : readLE y.mem (helperSP + 48) 8 = readLE out.mem (helperSP + 48) 8 := by
    simpa using frame _ _ (below.field 0 8 (by decide)) (above.field 0 8 (by decide))
  constructor
  · rw [Core.Storage, count, addr]
    exact h.locking.1
  apply h.locking.2.after
  intro i hi
  rw [Spend.keyHashLength size] at hi
  have fit : i + 1 ≤ 32 := by omega
  have agree := frame _ _ (below.field i 1 fit) (above.field i 1 fit)
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at agree
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) agree

/-- The caller and both live operands remain unchanged outside the
two precisely measured scratch ranges. -/
theorem SignatureMarker.keepInputs
    (h : SignatureMarker hash signature key array ptr address v u entry s t z out)
    (frame : HeaderReads out.mem y.mem) :
    Source hash y.mem ∧ Caller y.mem ∧
      MainStack permissions live y.mem sp array 4 [(ptr, signature), (address, key)] := by
  refine ⟨h.source.after fun a n external => frame _ _
    (external.2.storeField 3728 80 (by decide)) (external.2.storeField 3960 32 (by decide)),
    h.caller.after fun a n _ gap _ _ _ => frame _ _
      (gap.storeField 3728 80 (by decide)) (gap.storeField 3960 32 (by decide)), ?_⟩
  apply h.stack.after
  · apply h.stack.header.after
    intro i hi
    exact frame _ _
      ((separate (by decide) (by decide) (by decide) :
        DisjointRead (insertSP - 8) 80 (sp + 1984#64) 24).field i _ hi)
      ((separate (by decide) (by decide) (by decide) :
        DisjointRead pushObject 32 (sp + 1984#64) 24).field i _ hi)
  intro a n away
  exact frame _ _ (away _ _ (held (by decide))) (away _ _ (held (by decide)))

/-- The completed header is available at the payload setup with all
preceding steps, both original inputs and the locking bytes. -/
structure SignatureHeader (hash signature key : List UInt8) (array ptr address : Word)
    (v u entry s t z out y : State) : Prop where
  /-- The first marker belongs to this same signature. -/
  marker : SignatureMarker hash signature key array ptr address v u entry s t z out
  /-- The route and header are for its actual length. -/
  ready : BeforePayload signature array out y
  /-- The complete builder remains mapped at payload setup. -/
  image : Mapped coreAMD64BuildSignatureScriptBase coreAMD64BuildSignatureScript y.mem
  /-- The caller's full locking program is intact. -/
  locking : Core.Storage y.mem (helperSP + 48) (helperSP + 48) 25 ∧
    Core.ScriptRange y.mem (helperSP + 48) (helperSP + 73)
      (Script.payToPubKeyHashScript hash)
  /-- The protected source and the loaded text survive. -/
  source : Source hash y.mem
  /-- The verifier and interpreter frames survive. -/
  caller : Caller y.mem
  /-- The same two signature and public key vectors remain live. -/
  stack : MainStack permissions live y.mem sp array 4 [(ptr, signature), (address, key)]

/-- Direct pushes through 75 bytes and both prefixed cases through
520 bytes reach payload setup with exactly the independent header. -/
theorem SignatureMarker.complete
    (h : SignatureMarker hash signature key array ptr address v u entry s t z out)
    (size : hash.length = 20) (bound : signature.length ≤ 520) :
    ∃ y, SignatureHeader hash signature key array ptr address v u entry s t z out y := by
  have reached : ∃ y, BeforePayload signature array out y := by
    by_cases short : signature.length ≤ 75
    · exact ⟨out, h.short short⟩
    by_cases medium : signature.length ≤ 255
    · exact h.medium size (by omega) medium
    exact h.wide size (by omega) bound
  obtain ⟨y, ready⟩ := reached
  obtain ⟨src, frame, live⟩ := h.keepInputs ready.frame
  exact ⟨y, h, ready, src.builderCode size, h.keepLocking size ready.frame, src, frame, live⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
