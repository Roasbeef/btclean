import BtcLean.Impl.ISA.X86.VerifyUnlockEncoding
import BtcLean.Impl.ISA.X86.EvalEncodingReturn
import BtcLean.Impl.ISA.X86.EvalEncodingCall
import BtcLean.Impl.ISA.X86.EvalEncodingKey

/-!
  # Input slots after signature deletion and release

  Reading the signature length at the encoding check requires
  the same live pointer pair. The underlying vector records and
  payloads are outside the deletion and temporary spill regions.

  Checked claims:
  * The original stack survives both deletion paths and optional free.
  * The two encoding helper images come from the original fixture.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open Eval.Encoding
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

variable {start signed sigEntry keyEntry result : State} {target : Word}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The caller still owns the two original vectors in order and their
four-slot allocation after the temporary release. -/
theorem AtEncoding.stack
    (h : AtEncoding hash signature key ptr address array buffer v u last s t done out first) :
    MainStack permissions live first.mem sp array 4 [(ptr, signature), (address, key)] := by
  obtain ⟨_, _, _, built⟩ := h.returned.scan.start.1
  have stack := built.pushed.stack
  have changes : Scan.Framed last.mem first.mem findScratch 368 := by
    intro a n gap
    have child : DisjointRead findScratch 288 a n := gap.storeField 0 288 (by decide)
    exact (h.reads _ _ child (gap.storeField 296 4 (by decide))).trans
      (h.returned.writes _ _ child (gap.storeField 336 32 (by decide)))
  apply stack.after
  · apply stack.header.after
    intro i hi
    exact changes _ _
      ((separate (by decide) (by decide) (by decide) :
        DisjointRead findScratch 368 (sp + 1984#64) 24).field i _ hi)
  intro a n away
  exact changes _ _ (away _ _ (held (by decide)))

/-- Both checked helper images remain loaded at the original linked addresses. -/
theorem Source.encoding (src : Source hash m) (size : hash.length = 20) :
    Mapped coreAMD64CheckSignatureEncodingBase coreAMD64CheckSignatureEncoding m ∧
    Mapped coreAMD64CheckPubKeyEncodingBase coreAMD64CheckPubKeyEncoding m := by
  have small := (Spend.keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  have ok := ordered small
  exact ⟨src.loaded (RV64.EngineWitness.Segment.mappedWith
      (i := imageIndex coreAMD64CheckSignatureEncodingBase) ok rfl)
    (executable (by decide) (by decide +kernel)) (held (by decide +kernel)) (by decide),
    src.loaded (RV64.EngineWitness.Segment.mappedWith
      (i := imageIndex coreAMD64CheckPubKeyEncodingBase) ok rfl)
    (executable (by decide) (by decide +kernel)) (held (by decide +kernel)) (by decide)⟩

/-- The signature's measured end differs from its start for every
nonempty signature through the push limit. -/
theorem AtEncoding.nonempty
    (h : AtEncoding hash signature key ptr address array buffer v u last s t done out first)
    (pos : 0 < signature.length) (limit : signature.length ≤ 520) :
    readLE first.mem array 8 ≠ readLE first.mem (array + 8) 8 := by
  have sig : Core.Output.Holds first.mem array ptr (ptr + word signature.length) signature := by
    simpa [word] using h.stack.storage.1 0 (by simp)
  rw [sig.1.1, sig.1.2.1]
  have ne : word signature.length ≠ 0 := by
    intro he
    have eq := congrArg BitVec.toNat he
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at eq
    exact (Nat.ne_of_gt pos) eq
  intro eq
  apply ne
  have eq' := congrArg (fun x => x - ptr) eq
  simpa [BitVec.add_comm] using eq'.symm

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
