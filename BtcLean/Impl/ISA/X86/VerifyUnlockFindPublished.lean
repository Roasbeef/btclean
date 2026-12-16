import BtcLean.Impl.ISA.X86.VerifyUnlockFindReturn

/-!
  # Connecting both publication paths to the real RET

  The independent comparison count determines which of the two
  checked continuations is required. For either case the epilogue
  returns the already measured count and the published script bytes.

  Checked claims:
  * The live count selects a skip or one final zero-count response.
  * The complete path has a single caller, destination and result.
  * Only the destination and complete helper frame may change.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open Eval.Deletion
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {m : Memory} {ptr address array : Word}
  {v u entry s t z stub back done out : State}

open Eval.InlineInsert

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
variable {y x : State} {n : Nat} {link slot src dst : Word}

open Core.SequencePool (signatureBuffer)
variable {buffer : Word} {last first middle after : State}

variable {heap heap' : Memory} {r : Nat → Word} {cursor : Word} {bytes : List UInt8}

variable {frag : List UInt8} {h deleted : Nat} {data : Word}

variable {i : Nat}

open BtcLean.Script (payToPubKeyHashScript findAndDelete pushEncoding)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The scan, publication and RET are consecutive phases of the
same original two-push caller. -/
structure AtFindReturn (hash signature key : List UInt8) (ptr address array buffer : Word)
    (v u last s t done out : State) : Prop where
  /-- The checked caller has reached the exhausted count test. -/
  scan : AtFindScan hash signature key ptr address array buffer v u last s t
  /-- Only a hit performs the last empty shift. -/
  publication : FindPublication (Spend.keyHashMatches hash signature).length t done
  /-- The complete helper preserves every other read. -/
  writes : FindWrites last.mem out.mem
  /-- The checked return reports the independent result and deletion count. -/
  result : FindReturned last.regs (findAndDelete (payToPubKeyHashScript hash)
    (pushEncoding signature)) (Spend.keyHashMatches hash signature).length done out

/-- The same input count examined by the machine determines whether
the original object stays unchanged or receives the four live bytes. -/
theorem AtFindScan.prepare
    (scan : AtFindScan hash signature key ptr address array buffer v u last s t)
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
theorem AtFindScan.finish
    (scan : AtFindScan hash signature key ptr address array buffer v u last s t)
    (size : hash.length = 20) (bound : signature.length ≤ 520) :
    ∃ done out, AtFindReturn hash signature key ptr address array buffer v u last s t done out := by
  obtain ⟨done, pub, writes, prepared⟩ := scan.prepare size bound
  obtain ⟨out, returned⟩ := prepared.finish
    (by rw [Spend.keyHashDeletion_length size bound]; omega)
    (Spend.keyHashDeletion_count size bound).2
  refine ⟨done, out, scan, pub, ?_, returned⟩
  intro a n low dest
  rw [returned.mem, writes a n low dest, scan.reads a n (low.storeField 0 112 (by decide))
    (low.storeField 120 96 (by decide)), scan.start.2.2.1 a n low]

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
