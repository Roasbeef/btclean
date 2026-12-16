import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerCall

/-!
  # The two live input vectors and the post-deletion script

  Both encoding calls and the virtual call reuse memory below the
  script. The local byte at +8 is separate from the receiver and
  the script code, and the actual signature and public key remain
  owned by the caller.

  Checked claims:
  * The last encoding state provides the full data predicate.
  * Writes in the retired scan and spill area preserve the inputs.
  * The indirect call pushes the +716 link and keeps the one byte.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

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

variable {frag : List UInt8} {h deleted : Nat} {ch : Word}

variable {i : Nat}

variable {start signed sigEntry keyEntry result : State} {target : Word}

open BtcLean.Script (findAndDelete payToPubKeyHashScript pushEncoding)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The checker can still read the two original vectors, the active
script, the checker pointer, version and initialized caller output. -/
structure CheckerData (hash signature key : List UInt8) (array ptr address : Word)
    (m : Memory) (deep : Bool := false) : Prop where
  /-- The original loaded text, TLS and table remain available. -/
  source : Source hash m deep
  /-- Both original vectors retain their separate owned buffers. -/
  stack : MainStack permissions live m sp array 4 [(ptr, signature), (address, key)]
  /-- The active script is stored inline in the original object. -/
  storage : Core.Storage m scriptCode scriptCode
    (findAndDelete (payToPubKeyHashScript hash) (pushEncoding signature)).length
  /-- Its bytes equal the result of the independent deletion rule. -/
  script : let code := findAndDelete (payToPubKeyHashScript hash) (pushEncoding signature)
           Core.ScriptRange m scriptCode (scriptCode + word code.length) code
  /-- The saved checker and base version have their original values. -/
  mode : readLE m helperSP 8 = 0x4800 ∧ readLE m (helperSP + 44) 4 = 0
  /-- The checker result has yet to replace the initial byte. -/
  initial : readLE m (sp + 178) 1 = 1

/-- The two encoding RETs supply the checker inputs from the original path. -/
theorem CheckedEncodings.data
    (h : CheckedEncodings hash signature key array ptr address v u result)
    (size : hash.length = 20) : CheckerData hash signature key array ptr address result.mem := by
  obtain ⟨src, _⟩ := h.checker size
  obtain ⟨_, _, _, stack, storage, script, checker, version, val⟩ := h
  exact ⟨src, stack, storage, script, ⟨checker, version⟩, val⟩

/-- Nested writes below the helper and in its four-byte local spill
preserve the complete checker inputs. -/
theorem CheckerData.after (h : CheckerData hash signature key array ptr address m)
    (changes : EncodingReads m heap) (size : hash.length = 20) (limit : signature.length ≤ 520) :
    CheckerData hash signature key array ptr address heap := by
  have low : DisjointRead findScratch 288 scriptCode 32 :=
    separate (by decide) (by decide) (by decide)
  have spill : DisjointRead (helperSP + 8) 4 scriptCode 32 :=
    separate (by decide) (by decide) (by decide)
  have bounded : Scan.Framed m heap findScratch 300 := fun _ _ gap =>
    changes _ _ (gap.storeField 0 288 (by decide)) (gap.storeField 296 4 (by decide))
  refine ⟨changes.source h.source, ?_, ?_, ?_, ?_, ?_⟩
  · apply h.stack.after
    · apply h.stack.header.after
      intro i hi
      exact bounded _ _
        ((separate (by decide) (by decide) (by decide) :
          DisjointRead findScratch 300 (sp + 1984#64) 24).field i _ hi)
    intro a n away
    exact bounded _ _ (away _ _ (held (by decide)))
  · unfold Core.Storage
    rw [changes (scriptCode + 28) 4 (low.field 28 4 (by decide))
        (spill.field 28 4 (by decide)),
      changes scriptCode 8 (separate (by decide) (by decide) (by decide))
        (separate (by decide) (by decide) (by decide))]
    exact h.storage
  · apply h.script.after
    intro i hi
    rw [Spend.keyHashDeletion_length size limit] at hi
    have byte := changes _ _ (low.field i 1 (by omega)) (spill.field i 1 (by omega))
    rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at byte
    simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) byte
  · rw [changes helperSP 8 (separate (by decide) (by decide) (by decide))
        (separate (by decide) (by decide) (by decide)),
      bounded _ _ (separate (by decide) (by decide) (by decide))]
    exact h.mode
  · rw [bounded _ _ (separate (by decide) (by decide) (by decide))]
    exact h.initial

omit supplied in
/-- The new link and the caller's local success byte are both readable. -/
theorem CheckerCall.words (h : CheckerCall array result entry) :
    readLE entry.mem (helperSP - 8) 8 = coreAMD64EvalCheckSigBase + 716 ∧
    readLE entry.mem (helperSP + 8) 1 = 1 := by
  rw [h.mem, Btcd.RiscV.readLE_store64]
  have apart : DisjointRead (helperSP - 8) 8 (helperSP + 8) 1 :=
    separate (by decide) (by decide) (by decide)
  rw [apart.read_store, Btcd.RiscV.readByte]
  simp [storeLE]

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
