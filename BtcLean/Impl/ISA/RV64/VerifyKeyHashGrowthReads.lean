import BtcLean.Impl.ISA.RV64.VerifyKeyHashGrowthMove
import BtcLean.Impl.ISA.RV64.VerifyKeyHashPayloadRange

/-!
  # The three regions written on growth

  The nested frame, prevector object and allocated bytes are distinct.
  Bounding the whole copy by the allocation avoids reasoning separately
  about each destination byte in the caller.

  Checked claims:
  * The growth call and the later payload copy preserve all other reads.
  * The entire canonical header survives the metadata stores.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {n width : Nat}
  {ptr address array : Word} {hash signature key : List UInt8}
  {s t u v w x y z b : State}

open Core.SequencePool (reader signatureBuffer)
open VerifySequenceFixture (live kept)
open VerifyWitness (sp)
open Eval.Payload.Sequence (Store)

variable {cap total : Nat} {keep : Word → Prop} {out : Memory}

/-- All reads outside the nested frame, the script object and the
allocated buffer agree with their values before growth. -/
def GrowthReads (cap : Nat) (m heap : Memory) : Prop :=
  ∀ a n, DisjointRead insertFrame 64 a n → DisjointRead pushObject 32 a n →
    DisjointRead signatureBuffer cap a n → readLE heap a n = readLE m a n

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Growth writes saved words, the copied header and the new fields
only inside their respective regions. -/
theorem Grew.reads (h : Grew keep width cap s w) (fit : width ≤ cap) :
    GrowthReads cap s.mem w.mem := by
  obtain ⟨a, b, alloc, copy, _, mem⟩ := h.path
  have saved : Framed s.mem a.mem insertFrame 64 := alloc.mem.symm ▸ growthSave_frame _ _
  have obj : Framed b.mem w.mem pushObject 32 := mem.symm ▸ growthObject_frame _ _ _
  intro p k lo hi buf
  have part : DisjointRead signatureBuffer width p k := by
    simpa using buf.storeField 0 width (by omega)
  rw [obj _ _ hi, copy.copied.1 _ _ part, saved _ _ lo]

/-- The published object leaves the copied header intact at the
beginning of the new allocation. -/
theorem Grew.header {bytes : List UInt8} (h : Grew keep bytes.length cap s w)
    (old : InlineHeader s.mem bytes) (few : bytes.length ≤ 3) :
    Core.ScriptRange w.mem signatureBuffer (signatureBuffer + word bytes.length) bytes := by
  obtain ⟨a, b, alloc, copy, _, mem⟩ := h.path
  have obj : Framed b.mem w.mem pushObject 32 := mem.symm ▸ growthObject_frame _ _ _
  have gap : DisjointRead pushObject 32 signatureBuffer bytes.length :=
    (bufferGap (by omega : bytes.length ≤ 784) (by decide)).flip
  exact (copy.header alloc.mem old few).after fun _ hi => obj.byte gap hi

omit supplied in
/-- The count write and payload copy stay within the same three regions. -/
theorem GrowthReads.written (h : GrowthReads cap m s.mem)
    (written : PayloadWritten r ptr (signatureBuffer + word width) (width + 29) n s t)
    (fit : width + n ≤ cap) : GrowthReads cap m t.mem := by
  intro p k lo hi buf
  exact (written.same (hi.storeField 28 4 (by decide)) (buf.storeField width n fit)).trans
    (h _ _ lo hi buf)

omit supplied in
/-- Neither the original builder frame nor the canary slot is in the
regions modified by the growth routine. -/
theorem GrowthReads.saved (h : GrowthReads cap m heap) (small : cap ≤ 784)
    (saved : BuilderSaved r m) (guard : readLE m 0x6028 8 = 0xc0ffee) :
    BuilderSaved r heap ∧ readLE heap 0x6028 8 = 0xc0ffee := by
  unfold GrowthReads at h
  simpa (disch := first | exact bufferGap small (by decide) | exact away (by decide))
    only [BuilderSaved, h] using And.intro saved guard

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
