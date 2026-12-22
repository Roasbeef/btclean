import BtcLean.Impl.ISA.X86.EngineWitnessFlagShaReply

/-!
  # The x86-64 hash return links with consensus flags

  The handler's runtime call spills the dispatcher frame pointer
  and receiver. The caller frames retain their original links
  through the pop and checked calls.

  Checked claims:
  * The real dispatch supplies every saved word at the allocation.
  * Each saved word survives until the SHA-256 entry.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE DisjointRead)
open Spend SpendImages Tokenizer
open RV64.EngineWitness (Segment old live window separate)
open X86.NewEngine X86.Execute
open KeyHash

set_option maxRecDepth 65536

variable {sig hash : List UInt8} {signature key : Script.Token} {m : Memory}
  {s t v w y u : State}

/-- The newobject entry retains every saved handler, dispatcher
and Step link and the original engine pointer. -/
theorem EnteredHash.links (run : EnteredHash m sig hash signature key s t v w y) :
    HashLinks w.mem := by
  obtain ⟨_, dest, _, _, check, _, call⟩ := run.dispatch.call
  have req := run.request
  obtain ⟨_, _, _, _, prior, caller, vm⟩ := req.saved frameApart
  have link := call.link
  rw [call.top] at link
  have gap : DisjointRead (child old) 440 (window 0) 440 :=
    separate (by decide) (by decide) (by decide)
  have stack : DisjointRead hashFrame 448 (child old) 440 :=
    separate (by decide) (by decide) (by decide)
  have same {a : Word} {n : Nat} (lo : DisjointRead hashFrame 448 a n)
      (hi : DisjointRead (window 0) 440 a n) : readLE w.mem a n = readLE dest.mem a n := by
    rw [req.keep lo (hi.storeField 296 8 (by decide)), call.memory]
    exact (lo.storeField 400 8 (by decide)).read_store _ _
  obtain ⟨fp, point, bp, endAt⟩ := check.links gap
  have slot (off : Nat) (fits : off + 8 ≤ 440) :=
    same (stack.field off 8 fits) (gap.flip.field off 8 fits)
  refine ⟨prior.trans call.bp, caller.trans link, vm, (slot 32 (by decide)).trans fp,
    (slot 40 (by decide)).trans point, (slot 112 (by decide)).trans bp,
    (slot 120 (by decide)).trans endAt, ?_⟩
  apply check.saved.keep
  intro off fit
  exact same ((stack.field 368 72 (by decide)).field off 8 fit)
    ((gap.flip.field 368 72 (by decide)).field off 8 fit)

/-- The handler links at SHA-256 entry still describe the original
checked dispatch and Step frames. -/
theorem ReachedSha.links (run : ReachedSha m sig hash signature key s u) :
    HashLinks u.mem := by
  obtain ⟨_, _, _, _, entered, call⟩ := run.path
  exact entered.links.afterHash (entered.call.upper.trans call.upper)

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
