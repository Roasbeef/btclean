import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerNull

/-!
  # The malformed key produces a false VerifyScript RET

  Routing through the empty-item test sets the status word
  to SCRIPT_ERR_EVAL_FALSE. The null slot and the capacity
  survive that write and the verifier spills.

  Checked claims:
  * `FalseEval.finish` checks the item, the release of the
    original four-slot allocation and the final public RET.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp low)
open Eval.Checker
open BtcLean.Impl.ISA.TokenizerImages
open Core.SequencePool (reader)
open Core.StackItems (withRegion withItems Items)
open StackCopy (DataAllocation)
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {m : Memory} {ptr address array : Word}
  {v u entry s t z stub back done out : State}

open Eval.InlineInsert

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
variable {y x : State} {n : Nat} {link slot src dst : Word}

open Core.SequencePool (signatureBuffer)
variable {buffer : Word} {last first middle : State}

variable {heap heap' : Memory} {r : Nat → Word} {cursor : Word} {bytes : List UInt8}

variable {frag : List UInt8} {h deleted : Nat}

variable {i : Nat}

variable {ret : Word} {saved : Nat} {items : Items} {pop : State}
variable {next : State} {a : Word}
variable {start signed sigEntry keyEntry result : State} {target : Word}

variable [supplied : Core.CallerMemory (BitVec 64)] {copy : CheckerCopy} {deep : Bool}

/-- The status at the false branch survives the one array release
and the checked caller return with RAX equal to zero. -/
theorem FalseEval.finish (h : FalseEval hash signature key ptr address array v u t copy deep)
    (size : hash.length = 20) :
    ThroughStack permissions live respond coreAMD64VerifyScriptBase sp array 4 [] t
      (Decided registers live t.mem sp 0x6000 0x5000 2 false) := by
  obtain ⟨env, _⟩ := h.source.cleanup h.caller size
  obtain ⟨_, s, path, entry, thread, leave, route⟩ := h.route size
  have status : Status permissions sp (registers 9) :=
    fun _ => ⟨writable (by decide) (by decide), separate (by decide) (by decide) (by decide)⟩
  have cap : readLE s.mem (sp + 2000#64) 8 = array + 96#64 := by
    have limit := h.head.2.2
    rw [BitVec.add_assoc] at limit
    obtain ⟨_, _, unchanged, spill⟩ := route
    have gap : DisjointRead sp 1968 (sp + 2000#64) 8 := separate (by decide) (by decide) (by decide)
    rw [spill _ _ gap, report_read status _ _ _ _ (by decide), unchanged]
    exact limit
  have empty : readLE s.mem array 8 = 0 := by
    have kept (a : Word) (k : Nat) (span : Span live a k) : DisjointRead a k array 8 := by
      simpa using (h.slots.apart span).flip.field 0 8 (by decide)
    have gap : Outside sp (registers 9) array 8 :=
      ⟨kept _ _ (held (by decide)), fun _ => kept _ _ (held (by decide))⟩
    exact (route.preserved _ _ gap).trans h.item.1
  obtain ⟨back, deleted, before, out, trace, stop, step, link, tls, restored, result, same⟩ :=
    finishOnlyNull (s := s) (by rw [thread]; exact env.routed path route status)
      entry leave empty cap h.slots
  refine ⟨s, back, path, entry, deleted, before, out, trace, stop, step, link, tls.trans thread,
    restored, result, ?_, ?_⟩
  · intro nz
    rw [same _ _ (held (by decide)) ((status nz).2.flip.storeField 1864 104 (by decide))]
    exact route.status status nz
  intro a k span outside
  exact (same a k span (outside.1.storeField 1864 104 (by decide))).trans
    (route.preserved a k outside)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
