import BtcLean.Impl.ISA.X86.VerifyUnlockHashScratch
import BtcLean.Impl.ISA.Core.ShaFinalize

/-!
  # x86-64 frames across SHA-256 calls

  The checked caller and its two modeled services have three writable
  regions. The 20-byte result vector lies outside all of them.

  Checked claims:
  * Store and scratch effects leave the stack and digest vector intact.
  * Code and other nonwritable bytes survive both calls.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SplitScript (src)
open Core.SequencePool (headers Earlier)
open Core.StackItems (withItems Items)
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature key : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
open Core.SequencePool (reader)
open Scan (Framed)

variable {array fresh : Word} {last ctor back call out done : State} {heap scratch : Memory}

/-- The writer and finalizer may modify their stack space and link,
the SHA receiver and the 32-byte intermediate digest. -/
def ShaEffects (m heap : Memory) : Prop :=
  ∀ a n, DisjointRead (scratchAt (sp - 8)) 4104 a n →
    DisjointRead (sp + 1488#64) 104 a n → DisjointRead (sp + 1712#64) 32 a n →
    readLE heap a n = readLE m a n

/-- A service's private scratch leaves every other byte intact. -/
theorem ShaEffects.withScratch {out : Memory} (effects : ShaEffects m heap)
    (frame : Framed heap out (scratchAt (sp - 8)) 4096) :
    ShaEffects m out := by
  intro a n low ctx dst
  have apart : DisjointRead (scratchAt (sp - 8)) 4096 a n := by
    simpa using low.storeField 0 4096 (by decide)
  exact (frame _ _ apart).trans (effects _ _ low ctx dst)

/-- Pushing another link does not enlarge the frame. -/
theorem ShaEffects.push (effects : ShaEffects m heap) (link : Word) :
    ShaEffects m (Btcd.RiscV.storeLE 8 heap (sp - 8) link) := by
  intro a n low ctx dst
  have gap : DisjointRead (sp - 8) 8 a n := low.storeField 4096 8 (by decide)
  exact (gap.read_store _ _).trans (effects _ _ low ctx dst)

/-- The services preserve every byte outside their three writable regions. -/
theorem ShaEffects.byte {a : Word} {n i : Nat} (effects : ShaEffects m heap)
    (low : DisjointRead (scratchAt (sp - 8)) 4104 a n)
    (ctx : DisjointRead (sp + 1488#64) 104 a n)
    (dst : DisjointRead (sp + 1712#64) 32 a n) (hi : i < n) :
    heap (a + word i) = m (a + word i) := by
  have eq := effects _ _ (low.field i 1 hi) (ctx.field i 1 hi) (dst.field i 1 hi)
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
  simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

/-- A writable range cannot contain a nonwritable byte. -/
theorem writableOutside {a p : Word} {n : Nat} (span : UserSpan permissions.writable p n)
    (out : ¬permissions.writable a) : DisjointRead p n a 1 := by
  intro i hi
  have : i = 0 := by omega
  subst i
  rw [BitVec.add_zero]
  by_contra! small
  have ok := (span.2 (a - p).toNat small).2
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm p, BitVec.sub_add_cancel]
    at ok
  exact out ok

/-- Nonwritable bytes include the code, loader data and allocator counter. -/
theorem ShaEffects.keeps (effects : ShaEffects m heap) :
    Tokenizer.Keeps (fun a => ¬permissions.writable a) m heap := by
  intro a out
  have eq := effects.byte (writableOutside (writable (by decide) (by decide)) out)
    (writableOutside (writable (by decide) (by decide)) out)
    (writableOutside (writable (by decide) (by decide)) out) (i := 0) (by decide)
  simpa [word] using eq

/-- The caller still holds both complete hash images. -/
theorem ShaEffects.images (effects : ShaEffects m heap) (text : HashText m) : HashText heap :=
  text.after fun image exec _ => effects.keeps.mapped
    (exec.mono fun _ h => permissions.protectedCode _ h.2) image

/-- The verifier owns every original payload after these operations. -/
theorem ShaEffects.stack (effects : ShaEffects m heap)
    (before : MainStack permissions live m sp array count items) :
    MainStack permissions live heap sp array count items := by
  apply before.after
  · apply before.header.after
    intro i hi
    apply effects
    all_goals
      refine DisjointRead.field (base := sp + 1984#64) (n := 24) ?_ i 8 hi
      exact separate (by decide) (by decide) (by decide)
  intro a n gap
  exact effects _ _ (gap _ _ (held (by decide))) (gap _ _ (held (by decide)))
    (gap _ _ (held (by decide)))

/-- The bounds of the separate 20-byte result vector remain available. -/
theorem ShaEffects.result (effects : ShaEffects m heap)
    (before : Core.Output.Header m (sp + 960#64) (reader 20) (reader 20 + 20)
      (reader 20 + 20)) :
    Core.Output.Header heap (sp + 960#64) (reader 20) (reader 20 + 20) (reader 20 + 20) := by
  apply before.after
  intro i hi
  apply effects
  all_goals
    refine DisjointRead.field (base := sp + 960#64) (n := 24) ?_ i 8 hi
    exact separate (by decide) (by decide) (by decide)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
