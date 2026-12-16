import BtcLean.Impl.ISA.X86.VerifyUnlockSigFirst
import BtcLean.Impl.ISA.X86.EvalInsertRequest

/-!
  # The first inline insertion calls the linked memmove stub

  The signature builder already put a marker in its own frame.
  The insert helper saves its registers below that frame. Neither
  the script count nor the marker nor the resolved stub is a reply
  parameter.

  Checked claims:
  * The concrete frame provides the checked empty shift call.
  * The existing loader and the same protected import slot resolve
    that call to the concrete copy service.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open Eval.Signature
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {m : Memory} {ptr address array : Word}
  {v u entry s t z stub back done out : State}

open Eval.InlineInsert

/-- The five saved words and the reservation occupy the 56 bytes
immediately below the nested link from the signature builder. -/
def insertSP : Word := builderSP - 64

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The original loader still identifies the same concrete memmove
jump after the two script executions and the hash operations. -/
theorem Source.memmove (source : Source hash m) (size : hash.length = 20) :
    Memmove.Resolved permissions 0 move m := by
  obtain ⟨sig, _, _, _, _, _, _, lock, keep⟩ := source
  obtain ⟨_, image, ex, access, slot, low⟩ :=
    SequencePool.supply ((Spend.keyHashLength size).le.trans (by decide))
  have same := Core.SplitScript.frame (memory (Script.payToPubKeyHashScript hash)) sig
  have kept : ∀ a n, External a n →
      readLE m a n = readLE (Split.memory sig (Script.payToPubKeyHashScript hash)) a n :=
    fun a n safe => (keep a n safe).trans (lock.frame.1 a n safe.1)
  have gap : External (0 + coreAMD64MemmoveSlot) 8 :=
    ⟨⟨held (by decide), separate (by decide) (by decide) (by decide),
      separate (by decide) (by decide) (by decide),
      fun _ => separate (by decide) (by decide) (by decide)⟩,
      separate (by decide) (by decide) (by decide)⟩
  exact ⟨externalCode kept (same.mapped (Core.SplitScript.apart (by decide)) image)
      ex (held (by decide)), ex, access,
    (kept _ _ gap).trans ((same _ _ (Core.SplitScript.apart (by decide))).trans slot), low⟩

omit supplied in
/-- The reached prevector helper keeps its writes below the incoming
return link and the caller's marker. -/
theorem AtShift.frame {n : Nat} (h : AtShift insertSP n z stub) :
    Scan.Framed z.mem stub.mem (insertSP - 8) 64 := by
  rw [h.mem]
  intro a n gap
  have sub : DisjointRead insertSP 56 a n := gap.storeField 8 56 (by decide)
  rw [shifted, DisjointRead.read_store (show DisjointRead (insertSP - 8) 8 a n from
    fun i hi => le_trans (by decide) (gap i hi))]
  suffices frame : Scan.Framed z.mem
      (storeLE 8 (Eval.InlineInsert.prologue z.mem insertSP z.regs) (insertSP + 8)
        (readLE z.mem (z.fsBase + 40) 8)) insertSP 56 from frame _ _ sub
  unfold Eval.InlineInsert.prologue
  iterate 6 apply Scan.Framed.write (by decide)
  exact fun _ _ _ => rfl

/-- The initially empty script reaches the zero-count transfer with
the original signature marker and the concrete loader slot. -/
theorem SignatureInsert.shift
    (h : SignatureInsert hash signature key array ptr address v u entry s t z)
    (size : hash.length = 20) :
    ∃ stub, CheckedTrace permissions z stub ∧ AtShift insertSP 0 z stub ∧
      Memmove.Resolved permissions 0 move stub.mem := by
  have dst := h.called.args.1.trans h.start.path.args.1
  have fs := h.called.tls.trans h.start.path.tls
  obtain ⟨stub, path, st⟩ := request (sp := insertSP) (p := permissions) (n := 0) h.image
    (executable (by decide) (by decide +kernel)) h.called.pc h.called.top
    (writable (by decide) (by decide)) (writable (by decide) (by decide))
    (by rw [h.called.args.2.1, h.called.args.1, show word 0 = 0 from rfl, VectorFrame.addZero])
    (by decide) h.empty (by rw [dst]; exact readable (by decide))
    (by rw [fs]; exact readable (by decide))
    (by rw [dst]; exact separate (by decide) (by decide) (by decide))
    (by rw [fs]; exact separate (by decide) (by decide) (by decide))
  have src : Source hash stub.mem := h.source.after fun a n external =>
    AtShift.frame st _ _ (external.2.storeField 3728 64 (by decide))
  exact ⟨stub, path, st, src.memmove size⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
