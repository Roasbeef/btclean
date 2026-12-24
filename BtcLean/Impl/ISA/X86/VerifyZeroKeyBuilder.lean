import BtcLean.Impl.ISA.X86.VerifySavedPairCopySaved
import BtcLean.Impl.ISA.X86.VerifySavedPairBuildInput
import BtcLean.Impl.ISA.X86.VerifyItemBuildInput
import BtcLean.Impl.ISA.X86.VerifyZeroKeyCopyPath
import BtcLean.Impl.ISA.X86.VerifyZeroKeyHashPop

/-!
  # Entering the signature builder with an empty key

  The builder receives the signature slot. An empty signature has a
  null pointer there and the program copy is unaffected.

  Checked claims:
  * The same call reaches the mapped builder.
  * Both items survive the 25-byte scriptCode copy.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low)
open Core.SequencePool (reader headers)
open Eval.CheckSig

set_option maxRecDepth 65536

variable {hash signature : List UInt8} {array : Word}
  {s t u v entry z out x y : State} {m heap : Memory}

variable [supplied : Core.CallerMemory (BitVec 64)]

omit supplied in
/-- The argument setup writes neither the stack header nor any item. -/
theorem CopyPath.items {items : Core.StackItems.Items} (path : CopyPath s t)
    (stack : ItemStack permissions live s.mem sp array 4 items) :
    ItemStack permissions live t.mem sp array 4 items := by
  apply stack.after
  · apply stack.header.after
    intro i hi
    exact path.frame _ _
      ((separate (by decide) (by decide) (by decide) :
        DisjointRead (helperSP - 8) 192 (sp + 1984#64) 24).field i _ hi)
  intro a n away
  exact path.frame _ _ (away _ _ (held (by decide)))

/-- The same call reaches the mapped builder with the whole script copy and
both original items. -/
theorem ZeroKeySigInvocation.builder {flags : Script.Flags}
    (h : ZeroKeySigInvocation flags hash signature v u entry s)
    (size : hash.length = 20) :
    ∃ t, ItemBuildInput hash signature [] (Core.SequencePool.headers 4) (signatureSlot signature) 0
        s t := by
  obtain ⟨t, path⟩ := h.copy
  obtain ⟨_, before, _, after, entered⟩ := path.via
  have src := path.source h.source
  have view := h.source.program size
  have link := h.link
  rw [h.top] at link
  exact ⟨t, h.vectors, path, entered.pc, src.builderCode size,
    executable (by decide) (by decide +kernel),
    entered.top, path.blank, path.args.2.trans h.vectors.1, path.inlineSize,
    path.inlineView view size, path.items h.stack, src, path.saved.1,
    path.saved.2, path.links link,
    path.mode, (path.frame _ _ (separate (by decide) (by decide) (by decide))).trans h.result.2,
    after.direction.trans (before.direction.trans h.direction)⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
