import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerCaller
import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerBoolean
import BtcLean.Impl.ISA.X86.VerifyItemCheckerSpills

/-!
  # Write a negative signature result through the reached pointer with optional payloads

  Either operand may be empty. An empty operand occupies its slot with
  a null pointer and owns no allocation.

  Checked claims:
  * Both direct sizes bypass free at the caller's count test.
  * Writing the false result preserves the caller and both payloads.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open Eval.Checker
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

variable {start signed sigEntry keyEntry result : State} {target : Word}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The original script or its four-byte deletion result has a
direct count at +76, so neither needs a release. -/
theorem ItemCheckerData.direct {deep : Bool}
    (h : ItemCheckerData hash signature key array ptr address m deep)
    (size : hash.length = 20) :
    ∃ n, readLE m (helperSP + 76) 4 = word n ∧ n ≤ 28 := by
  rcases h.storage with ⟨count, short, _⟩ | ⟨_, bad⟩
  · exact ⟨_, count, short⟩
  have first : m scriptCode = 118 := by
    have script := h.script
    rw [Spend.findAndDelete_keyHashCode size, Spend.keyHashCode] at script
    split at script
    · exact script.contents 0 (by decide)
    exact script.contents 0 (by simp [Script.payToPubKeyHashScript])
  have low : (readLE m scriptCode 8).truncate 8 = m scriptCode := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp (disch := omega) [readLE]
  rw [first, bad] at low
  exact absurd low (by decide)

/-- The outgoing Boolean write changes no text and leaves the two
original stack items and both saved outer frames intact. -/
theorem ItemCheckerData.output {deep : Bool}
    (h : ItemCheckerData hash signature key array ptr address m deep)
    (caller : Caller m) (ok : Bool := false) :
    let heap := storeLE 1 m (sp + 178) (if ok then 1 else 0)
    Source hash heap deep ∧ Caller heap ∧
    ItemStack permissions live heap sp array 4 [(ptr, signature), (address, key)] ∧
    readLE heap (sp + 178) 1 = (if ok then 1 else 0) := by
  refine ⟨h.source.after ?_, caller.after ?_, h.stack.after ?_ ?_, ?_⟩
  · intro a n safe
    exact (safe.1.2.2.1.storeField 178 1 (by decide)).read_store ..
  · intro a n _ _ frame _ _
    exact (frame.storeField 178 1 (by decide)).read_store ..
  · apply h.stack.header.after
    intro i hi
    exact ((separate (by decide) (by decide) (by decide) :
      DisjointRead (sp + 178) 1 (sp + 1984#64) 24).field i _ hi).read_store ..
  · intro a n away
    exact (away _ _ (held (by decide))).read_store ..
  rw [Btcd.RiscV.readByte]
  cases ok <;> simp [storeLE]

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
