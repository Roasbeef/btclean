import BtcLean.Impl.ISA.X86.VerifyItemFindScan
import BtcLean.Impl.ISA.X86.VerifyUnlockFindPublished
import BtcLean.Impl.ISA.X86.VerifySavedPairFindReturn

/-!
  # The independent deletion result at the linked return with optional payloads

  Either operand may be empty. An empty operand occupies its slot with
  a null pointer and owns no allocation.

  Checked claims:
  * The published count and shortened script agree with Script.
  * The RET preserves the helper's exterior and the saved flag word.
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
open Eval.Deletion

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {array ptr address : Word}
  {s t u v entry z out x y : State} {m heap : Memory}

open Core.SequencePool (signatureBuffer)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Script (payToPubKeyHashScript findAndDelete pushEncoding)

variable {buffer : Word} {last first middle after done : State}
  {flags : Script.Flags}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The scan, publication and RET are consecutive phases of the
same original two-push caller. -/
structure ItemFindReturn (hash signature key : List UInt8) (ptr address array buffer : Word)
    (last s t done out : State) : Prop where
  /-- The checked caller has reached the exhausted count test. -/
  scan : ItemFindScan hash signature key ptr address array buffer last s t
  /-- Only a hit performs the last empty shift. -/
  publication : FindPublication (Spend.keyHashMatches hash signature).length t done
  /-- The complete helper preserves every other read. -/
  writes : FindWrites last.mem out.mem
  /-- The saved size word is the direct length of the surviving program. -/
  count : readLE out.mem (scriptCode + 28) 4 =
    word (findAndDelete (payToPubKeyHashScript hash) (pushEncoding signature)).length
  /-- The checked return reports the independent result and deletion count. -/
  result : FindReturned last.regs (findAndDelete (payToPubKeyHashScript hash)
    (pushEncoding signature)) (Spend.keyHashMatches hash signature).length done out

/-- The same input count examined by the machine determines whether
the original object stays unchanged or receives the four live bytes. -/
theorem ItemFindScan.prepare
    (scan : ItemFindScan hash signature key ptr address array buffer last s t)
    (size : hash.length = 20) (bound : signature.length ≤ 520) :
    ∃ done, FindPublication (Spend.keyHashMatches hash signature).length t done ∧
      FindWrites t.mem done.mem ∧ FindPrepared last.regs
        (findAndDelete (payToPubKeyHashScript hash) (pushEncoding signature))
        (Spend.keyHashMatches hash signature).length done := by
  have read := scan.result
  have count := (Spend.keyHashDeletion_count size bound).1
  rw [count, Spend.findAndDelete_keyHashCode size, Spend.keyHashCode] at read ⊢
  by_cases hit : signature = hash
  · rw [ite_eq_left hit, ite_eq_left hit] at read ⊢
    exact read.changed size rfl
  rw [ite_eq_right hit, ite_eq_right hit] at read ⊢
  obtain ⟨done, path, mem, prepared⟩ := read.noChange size
  exact ⟨done, by simpa [FindPublication] using path, by rw [mem]; exact fun _ _ _ _ => rfl,
    prepared⟩

/-- The complete FindAndDelete path protects all other caller reads
from its entry through both publications and the checked return. -/
theorem ItemFindScan.finish
    (scan : ItemFindScan hash signature key ptr address array buffer last s t)
    (size : hash.length = 20) (bound : signature.length ≤ 520) :
    ∃ done out, ItemFindReturn hash signature key ptr address array buffer last s t done out := by
  obtain ⟨done, pub, writes, prepared⟩ := scan.prepare size bound
  obtain ⟨out, returned⟩ := prepared.finish
    (by rw [Spend.keyHashDeletion_length size bound]; omega)
    (Spend.keyHashDeletion_count size bound).2
  refine ⟨done, out, scan, pub, ?_, by rw [returned.mem]; exact prepared.length, returned⟩
  intro a n low dest
  rw [returned.mem, writes a n low dest, scan.reads a n (low.storeField 0 112 (by decide))
    (low.storeField 120 96 (by decide)), scan.frame a n low]

/-- Only the nested scratch and the helper's copy of scriptCode
can change in this call. All protected interpreter reads survive. -/
theorem ItemFindReturn.keeps
    (h : ItemFindReturn hash signature key ptr address array buffer last s t done out) :
    CheckKeeps last.mem out.mem :=
  fun a n _ gap => h.writes a n (gap.storeField 3592 288 (by decide))
    (gap.storeField 3928 32 (by decide))

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
