import BtcLean.Impl.ISA.X86.VerifyDupPool

/-!
  # The x86-64 hash methods in the verifier image

  The complete SHA-256 and RIPEMD-160 symbols occupy the gap
  after the script predicates and before sized delete. Both
  script objects use disjoint pages.

  Checked claims:
  * The initial two-script memory includes all six hash methods.
  * Preserving the live executable bytes retains all six images.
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
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)

/-- Each method of the two hash objects has its linked bytes. -/
structure HashText (m : Memory) : Prop where
  /-- The SHA constructor is present. -/
  shaCtor : Mapped coreAMD64Sha256CtorBase coreAMD64Sha256Ctor m
  /-- The SHA writer is present. -/
  shaWrite : Mapped coreAMD64Sha256WriteBase coreAMD64Sha256Write m
  /-- The SHA finalizer is present. -/
  shaFinish : Mapped coreAMD64Sha256FinalizeBase coreAMD64Sha256Finalize m
  /-- The RIPEMD constructor is present. -/
  ripemdCtor : Mapped coreAMD64Ripemd160CtorBase coreAMD64Ripemd160Ctor m
  /-- The RIPEMD writer is present. -/
  ripemdWrite : Mapped coreAMD64Ripemd160WriteBase coreAMD64Ripemd160Write m
  /-- The RIPEMD finalizer is present. -/
  ripemdFinish : Mapped coreAMD64Ripemd160FinalizeBase coreAMD64Ripemd160Finalize m

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The loader installs all six hash methods before either
interpreter invocation. -/
theorem HashText.initial (sig : List UInt8) (small : pk.length ≤ 10000) :
    HashText (Split.memory sig pk) := by
  have ok := ordered small
  have same := Core.SplitScript.frame (memory pk) sig
  refine ⟨same.mapped ?_ (Segment.mappedWith (i := imageIndex coreAMD64Sha256CtorBase) ok rfl),
    same.mapped ?_ (Segment.mappedWith (i := imageIndex coreAMD64Sha256WriteBase) ok rfl),
    same.mapped ?_ (Segment.mappedWith (i := imageIndex coreAMD64Sha256FinalizeBase) ok rfl),
    same.mapped ?_ (Segment.mappedWith (i := imageIndex coreAMD64Ripemd160CtorBase) ok rfl),
    same.mapped ?_ (Segment.mappedWith (i := imageIndex coreAMD64Ripemd160WriteBase) ok rfl),
    same.mapped ?_ (Segment.mappedWith (i := imageIndex coreAMD64Ripemd160FinalizeBase) ok rfl)⟩
  all_goals exact Core.SplitScript.apart (by decide +kernel)

omit supplied in
/-- A path protecting live executable ranges preserves the methods. -/
theorem HashText.after {out : Memory} (h : HashText m)
    (keep : ∀ {a : Word} {code : Array (BitVec 8)}, Mapped a code m →
      UserSpan permissions.executable a code.size → Span live a code.size → Mapped a code out) :
    HashText out := by
  refine ⟨keep h.shaCtor ?_ ?_, keep h.shaWrite ?_ ?_, keep h.shaFinish ?_ ?_,
    keep h.ripemdCtor ?_ ?_, keep h.ripemdWrite ?_ ?_, keep h.ripemdFinish ?_ ?_⟩
  all_goals
    first | exact held (by decide +kernel) | exact executable (by decide) (by decide +kernel)

omit supplied in
/-- A checked execution step cannot overwrite the linked hash routines. -/
theorem HashText.path {s t : State} (h : HashText s.mem) (run : CheckedTrace permissions s t) :
    HashText t.mem :=
  h.after fun code ex _ => Eval.preserve run code ex

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
