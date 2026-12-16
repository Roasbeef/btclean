import BtcLean.Impl.ISA.X86.VerifyUnlockFindSeal

/-!
  # The live published bytes after a match

  The 32-byte script object belongs to the parent. The writes must
  be tracked independently of the child frame to recover the
  original guard, link and register values at the epilogue.

  Checked claims:
  * The final object contains the four retained bytes.
  * Both vector stores preserve the caller saves and the linked code.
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

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The actual vector stores publish the retained four-byte script
without altering the helper frame, return link or deletion count. -/
theorem FindSealed.publish (active : FindSealed hash signature buffer r bytes s)
    (size : hash.length = 20) (len : bytes.length = 4) :
    ∃ t, CheckedTrace permissions s t ∧ Scan.Framed s.mem t.mem scriptCode 32 ∧
      FindPrepared r bytes 1 t := by
  have ex : UserSpan permissions.executable coreAMD64FindAndDeleteBase
      coreAMD64FindAndDelete.size := executable (by decide) (by decide +kernel)
  have code := active.inputs.source.findCode size
  obtain ⟨_, t, path, site, tls, mem, top, count⟩ :=
    Eval.Deletion.publish (fs := s.fsBase) (f := s.flags) code ex
      active.frame.1 active.counts.1 active.saved.1 (by decide) (readable (by decide))
      (writable (by decide) (by decide))
  rw [← active.pc] at path
  change CheckedTrace permissions s t at path
  have frame : Scan.Framed s.mem t.mem scriptCode 32 := by
    rw [mem]
    exact publishedFrame _ _ _
  refine ⟨t, path, frame, site, frame.mapped ?_ code, ?_,
    ⟨top, tls.trans active.frame.2.1, path.direction.trans active.frame.2.2⟩,
    count.trans active.counts.2, ?_, ?_⟩
  · exact separate (by decide) (by decide +kernel) (by decide +kernel)
  · have saved := active.saved
    unfold FindSaved at *
    unfold Scan.Framed at frame
    simpa (disch := apply separate <;> decide) only [frame] using saved
  · rw [mem, len]
    exact (publishedFields _ _ _).1
  rw [mem]
  refine ⟨?_, active.source.bound, ?_⟩
  · rw [len]
    decide
  intro j hj
  exact (publishedBytes _ _ _ j (by omega)).trans (active.source.contents j hj)

/-- A hit includes the extra empty shift on the restored path
before publication. The miss path executes no further call. -/
def FindPublication (n : Nat) (s t : State) : Prop :=
  if n = 0 then CheckedTrace permissions s t else
    ∃ stub back, FindLastMove s stub back ∧ CheckedTrace permissions back t

/-- The hit path writes only the scanned frame and the published
script. It arrives at the epilogue with a single deletion. -/
theorem FindRead.changed (read : FindRead hash signature buffer r 25 0 bytes 1 false s)
    (size : hash.length = 20) (len : bytes.length = 4) :
    ∃ t, FindPublication 1 s t ∧ FindWrites s.mem t.mem ∧
      FindPrepared r bytes 1 t := by
  obtain ⟨stub, back, shift⟩ := read.lastMove size len
  obtain ⟨a, path, reads, active⟩ := shift.sealed read size len
  obtain ⟨t, step, frame, result⟩ := active.publish size len
  refine ⟨t, ?_, ?_, result⟩
  · rw [FindPublication, ite_eq_right (by decide)]
    exact ⟨stub, back, shift, path.trans step⟩
  intro a k low hi
  exact (frame a k hi).trans (reads a k (low.storeField 0 112 (by decide))
    (low.storeField 120 96 (by decide)))

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
