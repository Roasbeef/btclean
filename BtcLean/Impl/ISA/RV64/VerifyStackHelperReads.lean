import BtcLean.Impl.ISA.RV64.VerifyScriptPrepared

/-!
  # What the signature helper leaves alone

  Before the encoding checks the helper copies the script code, builds the
  push of the signature and deletes it from the copy. All of its writes go
  to its own frames and to its three heap buffers.

  Checked claims:
  * Every read outside those regions gives the caller's value, up to the
    encoding checks.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.ScriptCheck

open BtcLean.Impl.Btcd.RiscV
open Core.SequencePool (signatureBuffer)
open BtcLean.Impl.ISA.Tokenizer (word)
open KeyHash (ScriptPush StackRoom LoopFrame insertFrame pushObject deleteScratch checkFrame
  codeObject BuilderReads)
open ScriptDelete (resultBuffer)

set_option maxRecDepth 65536

variable {m heap last : Memory} {script signature key : List UInt8}
  {ptr address array buffer data : Word} {t v b out : State} {ctx : LoopFrame}

/-- Memory outside the helper's frames and heap buffers is unchanged. -/
def HelperReads (m heap : Memory) : Prop :=
  ∀ a k, DisjointRead 0x7000 1632 a k → DisjointRead signatureBuffer 0x300000 a k →
    readLE heap a k = readLE m a k

/-- Successive steps of the helper compose. -/
theorem HelperReads.trans (one : HelperReads m heap) (two : HelperReads heap last) :
    HelperReads m last :=
  fun a k low high => (two a k low high).trans (one a k low high)

/-- The builder writes its own frame and the push object. -/
theorem HelperReads.builder (h : BuilderReads m heap) : HelperReads m heap :=
  fun a k low _ => h a k (low.storeField 0x4b0 192 (by decide))
    (low.storeField 0x5c8 32 (by decide))

variable [supplied : Core.CallerMemory (BitVec 64)]
variable [room : StackRoom (BitVec 64)]

/-- The copy of the script code goes to the helper's object or buffer. -/
theorem HelperReads.copied (h : KeyHash.AtBuilder script signature key ptr address array t b ctx)
    (size : script.length ≤ 10000) : HelperReads t.mem b.mem :=
  fun a k low high => h.frame a k (low.storeField 0x570 240 (by decide))
    fun _ => high.storeField 0x100000 script.length (by omega)

/-- Building the push of the signature respects the same bound. -/
theorem HelperReads.pushed (h : ScriptPush script signature key ptr address array data t b out ctx)
    (size : script.length ≤ 10000) (bound : signature.length ≤ 520) :
    HelperReads t.mem out.mem := by
  obtain ⟨z, y, u, v, _, _, head, branch, last⟩ := h.path
  refine (HelperReads.copied h.built size).trans ((HelperReads.builder head.reads).trans ?_)
  rw [← branch.mem]
  rcases last with ⟨short, _, back, ready, written⟩ | ⟨long, _, _, w, back, grown, ready, written⟩
  · intro a k low _
    have object := low.storeField 0x5c8 32 (by decide)
    rw [written.copied.1 a k ?_, KeyHash.countFrame _ _ a k object, ready.mem]
    exact object.storeField 1 signature.length (by omega)
  intro a k low high
  have object := low.storeField 0x5c8 32 (by decide)
  have total := Spend.signatureTotal bound
  obtain ⟨_, _, _, same, _, grew⟩ := grown
  have few := (KeyHash.headerWidth bound).2
  have cap := Spend.signatureCapacity_bounds ((Spend.signatureGrowth bound).mpr long) total
  rw [written.copied.1 a k ?_, KeyHash.countFrame _ _ a k object, ready.mem,
    grew.reads (by omega) a k (low.storeField 0x4b0 64 (by decide)) object
      (by simpa using high.storeField 0 _ (by omega)), same]
  exact high.storeField _ _ (by omega)

/-- The state before the encoding checks differs from the call only in the
helper's frames and buffers. -/
theorem Prepared.reads (h : Prepared script signature key ptr address array buffer t v ctx)
    (size : script.length ≤ 10000) (bound : signature.length ≤ 520) :
    HelperReads t.mem v.mem := by
  obtain ⟨_, _, _, z, _, push, invoke, removed, cleared⟩ := h.path
  refine (HelperReads.pushed push size bound).trans ?_
  rw [cleared.mem, ← invoke.mem]
  exact fun a k low high => removed.reads a k (low.storeField 0x420 336 (by decide))
    (high.storeField 0x200000 15000 (by decide)) (low.storeField 0x5a8 32 (by decide))

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.ScriptCheck
