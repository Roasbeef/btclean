import BtcLean.Impl.ISA.RV64.VerifyScriptCodeStart
import BtcLean.Impl.ISA.RV64.VerifyScriptImage
import BtcLean.Impl.ISA.Core.Storage

/-!
  # The RV64 Core script-code object

  EvalChecksig keeps its script code in a private CScript. Up to 28 bytes
  stay inside the object. The bytes of a longer script are in a separate
  buffer that the helper allocates for its own use.

  Checked claims:
  * StoredCode names the version, the tagged size and all script bytes.
  * StoredCode.after preserves it across writes that miss these ranges.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

variable {script : List UInt8} {m heap : Memory} {a : Word} {n : Nat}

/-- The helper's own allocation has a region apart from the signature buffer. -/
def codeBuffer : Word := 0x4700000

/-- The bytes of the script code start inside the object or in the buffer. -/
def codeData (n : Nat) : Word := if n ≤ 28 then codeObject else codeBuffer

/-- The size field carries a bias of 29 when the bytes are external. -/
def codeCount (n : Nat) : Nat := if n ≤ 28 then n else n + 29

/-- The private CScript has version zero and stores exactly these bytes. -/
structure StoredCode (script : List UInt8) (m : Memory) : Prop where
  /-- The interpreter's length limit applies to the script code. -/
  bound : script.length ≤ 10000
  /-- The helper runs with the base signature version. -/
  version : readLE m (checkFrame + 20) 4 = 0
  /-- The tagged size selects inline or external storage. -/
  count : readLE m (codeObject + 28) 4 = word (codeCount script.length)
  /-- A long script code is reached through the object's pointer. -/
  pointer : 28 < script.length → readLE m codeObject 8 = codeBuffer
  /-- The selected storage contains the complete script code. -/
  bytes : Core.ScriptRange m (codeData script.length)
    (codeData script.length + word script.length) script

/-- A changed memory agrees on the helper fields and any external bytes. -/
def CodeReads (n : Nat) (m heap : Memory) : Prop :=
  readLE heap (checkFrame + 20) 4 = readLE m (checkFrame + 20) 4 ∧
  (∀ i k, i + k ≤ 32 → readLE heap (codeObject + word i) k = readLE m (codeObject + word i) k) ∧
  (28 < n → ∀ i, i < n → readLE heap (codeBuffer + word i) 1 = readLE m (codeBuffer + word i) 1)

/-- Equal one-byte reads give equal bytes. -/
theorem byte_of_read (same : readLE heap a 1 = readLE m a 1) : heap a = m a := by
  rw [readByte, readByte] at same
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) same

/-- The object survives every write outside its two storage ranges. -/
theorem StoredCode.after (h : StoredCode script m) (same : CodeReads script.length m heap) :
    StoredCode script heap := by
  obtain ⟨version, object, buffer⟩ := same
  have tag := object 28 4 (by decide)
  have ptr := object 0 8 (by decide)
  change readLE heap (codeObject + 28) 4 = readLE m (codeObject + 28) 4 at tag
  rw [show codeObject + word 0 = codeObject from by decide] at ptr
  refine ⟨h.bound, version.trans h.version, tag.trans h.count,
    fun large => ptr.trans (h.pointer large), ?_⟩
  apply h.bytes.after
  intro i hi
  apply byte_of_read
  unfold codeData
  split
  · exact object i 1 (by omega)
  exact buffer (by omega) i hi

/-- At 25 bytes the P2PKH script code is stored inline with its plain length. -/
theorem StoredCode.keyHash {hash : List UInt8} (h : StoredCode (keyHashScript hash) m)
    (size : hash.length = 20) :
    readLE m (checkFrame + 84) 4 = 25 ∧
      Core.ScriptRange m (checkFrame + 56) (checkFrame + 81) (keyHashScript hash) := by
  have width : (keyHashScript hash).length = 25 := by simp [keyHashScript, size]
  have bytes := h.bytes
  have count := h.count
  rw [width] at bytes count
  exact ⟨count, bytes⟩

/-- Both forms agree with the prevector representation used by Core. -/
theorem StoredCode.storage (h : StoredCode script m) :
    Core.Storage m codeObject (codeData script.length) script.length := by
  have count := h.count
  unfold codeCount at count
  unfold codeData
  by_cases small : script.length ≤ 28
  · rw [ite_eq_left small] at count ⊢
    exact .inl ⟨count, small, rfl⟩
  rw [ite_eq_right small] at count ⊢
  exact .inr ⟨count, h.pointer (by omega)⟩

/-- One disjoint interval of writes preserves the object. -/
theorem codeReads_of_frame {base : Word} {size : Nat} (bound : n ≤ 10000)
    (frame : Framed m heap base size)
    (version : DisjointRead base size (checkFrame + 20) 4)
    (object : DisjointRead base size codeObject 32)
    (buffer : 28 < n → DisjointRead base size codeBuffer 10000) : CodeReads n m heap :=
  ⟨frame _ _ version, fun i k fit => frame _ _ (object.field i k fit),
    fun large i hi => frame _ _ ((buffer large).field i 1 (by omega))⟩

/-- Agreement composes across consecutive intervals. -/
theorem CodeReads.trans {mid : Memory} (first : CodeReads n m mid) (last : CodeReads n mid heap) :
    CodeReads n m heap :=
  ⟨last.1.trans first.1, fun i k fit => (last.2.1 i k fit).trans (first.2.1 i k fit),
    fun large i hi => (last.2.2 large i hi).trans (first.2.2 large i hi)⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
