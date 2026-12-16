import BtcLean.Impl.ISA.X86.VerifySplitPoolMemory
import BtcLean.Impl.ISA.X86.VerifySplitEntry

/-!
  # Two separate linked script arguments on x86-64

  The scriptSig page lies below the retained scriptPubKey object.
  The reader's frame and output slots avoid both byte ranges, and
  the status write affects neither script.

  Checked claims:
  * The linked script arguments represent both selected byte lists.
  * The helper, verifier text, live slots and guarded constants
    survive across the two calls.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.Split

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.SplitScript (src install apart)
open BtcLean.Impl.ISA.Core.SequencePool (reader headers payload Earlier reader_fresh)
open VerifyWitness (sp low)
open Eval.Payload Eval.Payload.Sequence

set_option maxRecDepth 32768

variable [supplied : Core.CallerMemory (BitVec 64)]

variable {s t u : State} {m : Memory} {buf old ptr stop : Word} {n : Nat}
  {sig pk bytes : List UInt8} {token : Script.Token}

variable (small : pk.length ≤ 10000)

include small

/-- The external locking script is unchanged by installation of scriptSig. -/
theorem locking : Locking permissions (memory sig pk) coreAMD64EvalScriptBase sp
    (registers 9) 0x6000 (registers 6) data (data + word pk.length) pk := by
  have h := SequencePool.locking small
  have same := Core.SplitScript.frame (SequencePool.memory pk) sig
  have loc : data.toNat = 0x10000 := rfl
  exact { h with
    storage := h.storage.after same (apart (by decide))
    view := h.view.after fun _ hi => same.byte (apart (n := pk.length) (by omega)) hi
    reader := { h.reader with code := same.mapped (apart (by decide +kernel)) h.reader.code } }

private theorem unlockLayout (bound : sig.length ≤ 3840)
    (layout : Core.Storage (memory sig pk) 0x2000 src sig.length ∧
      Core.ScriptRange (memory sig pk) src (src + word sig.length) sig) :
    Locking permissions (memory sig pk) coreAMD64EvalScriptBase sp
      (registers 9) 0x6000 (registers 7) src (src + word sig.length) sig := by
  obtain ⟨storage, view⟩ := layout
  have h := (locking (sig := sig) small).reader
  have loc : src.toNat = 0x2100 := rfl
  have endAt : src.toNat + sig.length ≤ 0x3000 := by omega
  have clear : (Eval.slots sp).Clear 96 src sig.length := by
    refine ⟨?_, ?_, ?_⟩ <;>
      exact separate (by decide) (by omega) (.inr (endAt.trans (by decide)))
  refine ⟨storage, view, readable (by decide), readable (by decide),
    ⟨separate (by decide) (by decide) (by decide),
      fun _ => separate (by decide) (by decide) (by decide)⟩,
    ⟨?_, fun _ => ?_⟩, { h with script := clear, byte := readable (by decide) }⟩
  all_goals exact separate (by decide) (by omega) (.inr (endAt.trans (by decide)))

/-- The first argument represents the complete scriptSig. The same
reader and frame are available with this separate input. -/
theorem unlocking (bound : sig.length ≤ 525) :
    Locking permissions (memory sig pk) coreAMD64EvalScriptBase sp
      (registers 9) 0x6000 (registers 7) src (src + word sig.length) sig :=
  unlockLayout small (bound.trans (by decide))
    (Core.SplitScript.scripts (SequencePool.memory pk) bound)

/-- The whole scriptSig page is usable for a longer sequence,
including two maximal pushes with four-byte length fields. -/
theorem unlockingInPage (bound : sig.length ≤ 3840) :
    Locking permissions (memory sig pk) coreAMD64EvalScriptBase sp
      (registers 9) 0x6000 (registers 7) src (src + word sig.length) sig :=
  unlockLayout small bound (Core.SplitScript.scriptsInPage (SequencePool.memory pk) bound)

/-- The allocation helper, verifier prefix and live return frame
meet both interpreters' requirements. -/
theorem caller :
    Zero permissions live live (memory sig pk) 0 sp low 0x6000 0xc0ffee registers ∧
    TemplateText permissions (memory sig pk) sp (0 + coreAMD64VerifyScriptBase) verdictCode ∧
    Span live (0 + coreAMD64VerifyScriptBase) verdictCode.size := by
  have h := SequencePool.suffix small []
  have same := Core.SplitScript.frame (SequencePool.memory pk) sig
  have text : TemplateText permissions (memory sig pk) sp
      (0 + coreAMD64VerifyScriptBase) verdictCode :=
    ⟨same.mapped (apart (by decide +kernel)) h.text.1, h.text.2⟩
  exact ⟨⟨resources small, held (by decide +kernel), truthPrefix text h.image,
    h.subset, ⟨same.mapped (apart (by decide +kernel)) h.release.1, h.release.2⟩,
    h.frame, h.active, h.key.1, h.status⟩, text, h.image⟩

omit small supplied in
/-- All four guard bytes are live and outside the helper scratch space. -/
theorem guards : SavedGuards live 0 low := by
  rintro a (rfl | rfl | rfl | rfl)
  all_goals exact ⟨held (by decide), separate (by decide) (by decide) (by decide)⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.Split
