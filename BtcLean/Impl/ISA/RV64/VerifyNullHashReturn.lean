import BtcLean.Impl.ISA.RV64.VerifyBackupHashReturn
import BtcLean.Impl.ISA.RV64.VerifyNullHashWrite
import BtcLean.Impl.ISA.RV64.VerifyVectorControl

/-!
  # The fourth hash method returns on the same path

  Checked claims:
  * The linked return supplies HASH160 of the selected key, the loop state and saved regions.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)

set_option maxRecDepth 65536

open BtcLean.Impl.ISA.TokenizerImages
open Verify
variable {s t : State} {a : Word} {n : Nat}
open VerifyWitness (low away)
open BtcLean.Script (Flags)
variable {sig : List UInt8} {flags : Flags} {array ptr address : Word}
  {signature key : Script.Token}
open SequencePool (reader payload)
variable [supplied : Core.CallerMemory (BitVec 64)]
  {rest hash : List UInt8} {op : UInt8}
variable {u v w : State} {fresh : Word}
variable {x z y out : State} {one two three four : Memory}
open KeyHash (VectorRipemdFinalizing ripemdFinalized LoopData HashFrame VectorHashed)

/-- The return to the measured interpreter with the digest of the
selected public key and the precise frame of its incoming call. -/
structure NullDigestReturn (flags : Flags) (signature key : List UInt8)
    (ptr address array fresh : Word) (t out : State) : Prop where
  /-- The local vector holds HASH160 of the selected public key. -/
  result : VectorHashed signature key ptr address array fresh out
  /-- All loop registers still have their values at entry. -/
  loop : Eval.Dup.LoopRegs t.regs out.regs
  /-- The two receiver regions and scratch are separate from the caller. -/
  frame : HashFrame t.mem out.mem
  /-- The consensus word, cursor and charge survive all four service calls. -/
  control : LoopData out.mem (registers flags 13)

/-- The base-version interpreter slots hold the measured script,
actual consensus word, caller's execution record and checker pointer. -/
theorem NullHashEntry.control (h : NullHashEntry flags sig hash key array fresh s t) :
    LoopData t.mem (registers flags 13) := by
  obtain ⟨_, frame⟩ := h.exit
  obtain ⟨_, _, _, _, arg, checker, _, record, _⟩ := h.lock.call
  obtain ⟨_, script, word, data, object⟩ := h.args
  exact ⟨h.reader.2.1, h.reader.1, h.fields, frame.alt, frame.last,
    script, word.trans arg, data.trans record, object.trans checker⟩

/-- At the fourth return the digest, control words and frame all
come from the particular checked entry that began this computation. -/
theorem NullHashEntry.returned (h : NullHashEntry flags sig hash key array fresh s t)
    (run : VectorRipemdFinalizing sig hash [] key.data 0 (payload 1) array fresh
      one two three x z v w u y (Eq t)) (four : Memory) :
    NullDigestReturn flags [] key.data 0 (payload 1) array fresh t
      (ripemdFinalized four y) := by
  have first := run.1.1.1.writing
  obtain ⟨_, rfl, loop, frame⟩ := first.origin
  exact ⟨run.hashed four, fun j hj => (run.loop four j hj).trans (loop j hj),
    fun a n gap dst => (run.outside four gap dst).trans (frame a n gap dst),
    run.keepControl four (first.controlFrom (by rintro _ rfl; exact h.control))⟩

omit supplied in
/-- Neither constructor nor any method response may overwrite a
saved word or payload, including the live P2SH branch selector. -/
theorem NullDigestReturn.preserves {left right : List UInt8}
    (h : NullDigestReturn flags left right ptr address array fresh t out) :
    readLE out.mem (sp + 8) 8 = readLE t.mem (sp + 8) 8 ∧
      KeepsRegion t.mem out.mem (sp + 80) 24 ∧ KeepsRegion t.mem out.mem backup 3072 := by
  refine ⟨h.frame _ _ (away (by decide)) (away (by decide)), ?_, ?_⟩
  · intro i k fit
    have low : DisjointRead 0x7000 3224 (sp + 80) 24 := away (by decide)
    have dst : DisjointRead (reader 20) 20 (sp + 80) 24 := away (by decide)
    exact h.frame _ _ (low.field i k fit) (dst.field i k fit)
  intro i k fit
  have low : DisjointRead 0x7000 3224 backup 3072 := away (by decide)
  have dst : DisjointRead (reader 20) 20 backup 3072 := away (by decide)
  exact h.frame _ _ (low.field i k fit) (dst.field i k fit)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
