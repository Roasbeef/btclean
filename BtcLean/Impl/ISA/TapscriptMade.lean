import BtcLean.Impl.ISA.TapscriptGiven

/-!
  # The record of btcd's tapscript verifier

  newBaseTapscriptSigVerifier fills a record of 36 words. It holds the kind of
  the verifier, a copy of the Taproot verifier and a pointer to the engine. The
  signature opcode copies this record before it calls the verify method, and the
  copy points to the same objects.

  Checked claims:
  * The words that the constructor writes describe the verifier.
  * A copy of all words is a valid receiver of the verify method, even if the
    first record is lost.
-/

namespace BtcLean.Impl.ISA.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash (ScriptPathExtension)

/-- The words at `b` describe a tapscript verifier for the engine at `vm`. The
Taproot verifier in it is a copy of the object at `o`. The addresses `P` contain
all inputs of the verifier, but not the words at `b`. The signature cache is
`sc`, and the default is no cache. -/
structure TapscriptAt (P : Word → Prop) (m : Memory) (b vm o : Word) (v : Args)
    (key sig : List UInt8) (annex : Option (List UInt8)) (ext : ScriptPathExtension)
    (sc : Word := 0) : Prop where
  /-- The kind of the verifier. -/
  type : readLE m b 1 = 3
  /-- The pointer to the engine. -/
  link : readLE m (b + 280) 8 = vm
  /-- The engine. -/
  engine : EngineLeaf P m vm annex ext
  /-- The Taproot verifier. -/
  record : VerifierWith P m o v key sig annex sc
  /-- The copy of the Taproot verifier. -/
  words : ∀ i < 20, readLE m (b + 120 + word (8 * i)) 8 = readLE m (o + word (8 * i)) 8

variable {P Q : Word → Prop} {m heap : Memory} {b c vm o sc : Word} {v : Args}
  {key sig : List UInt8} {annex : Option (List UInt8)} {ext : ScriptPathExtension}

/-- Two equal words have equal low bytes. -/
theorem same_byte {a a' : Word} (h : readLE heap a' 8 = readLE m a 8) :
    readLE heap a' 1 = readLE m a 1 := by
  have low (m : Memory) (a : Word) : readLE m a 1 = readLE m a 8 &&& 255 := by
    simp only [readLE]
    bv_decide
  rw [low, low, h]

/-- A copy of the words is a receiver of the verify method. -/
theorem TapscriptAt.copy (h : TapscriptAt P m c vm o v key sig annex ext sc)
    (same : ∀ y, P y → heap y = m y) (sub : ∀ y, P y → Q y) (span : Span Q b 288)
    (aligned : b.toNat % 8 = 0)
    (words : ∀ i < 36, readLE heap (b + word (8 * i)) 8 = readLE m (c + word (8 * i)) 8) :
    readLE heap b 1 = 3 ∧ RecordLeaf Q heap b annex ext ∧
      VerifierWith Q heap (b + 120) v key sig annex sc := by
  have first : readLE heap b 8 = readLE m c 8 := by
    have := words 0 (by decide)
    rwa [show b + word (8 * 0) = b from BitVec.add_zero _,
      show c + word (8 * 0) = c from BitVec.add_zero _] at this
  refine ⟨(same_byte first).trans h.type, ⟨span, aligned, ?_⟩,
    h.record.copy same sub (span.field 120 160 (by decide)) ?_ fun i small => ?_⟩
  · rw [show readLE heap (b + 280) 8 = vm from (words 35 (by decide)).trans h.link]
    exact (h.engine.kept same).wider sub
  · rw [BitVec.toNat_add]
    change (b.toNat + 120) % 2 ^ 64 % 8 = 0
    omega
  have shift (a : Word) : a + word (8 * (15 + i)) = a + 120 + word (8 * i) := by
    rw [BitVec.add_assoc, show (120 : Word) + word (8 * i) = word (120 + 8 * i) from
      (BitVec.ofNat_add 120 _).symm, show 120 + 8 * i = 8 * (15 + i) by omega]
  have both := words (15 + i) (by omega)
  rw [shift, shift] at both
  exact both.trans (h.words i small)

/-- The result of newBaseTapscriptSigVerifier at `b`. The word `err` is the type
of the error. A key of 32 bytes needs a valid signature encoding. Every other
key has an unknown type. The signature cache is `sc`, and the default is no
cache. -/
def Made (p : Permissions) (H : GoHeap) (a : StackArea) (I : Word → Prop) (start : Memory)
    (b vm : Word) (key sig : List UInt8) (annex : Option (List UInt8)) (ext : ScriptPathExtension)
    (err : Word) (m : Memory) (sc : Word := 0) : Prop :=
  if key.length = 32 then
    match parsed key sig with
    | some (kind, body) => err = 0 ∧ ∃ o, GoOwned p H a I o 160 m ∧
        (∀ j, j < 160 → ¬H.live start (o + word j)) ∧
        TapscriptAt (fun x => p.readable x ∧ Among I [(o, 160)] x) m b vm o
          (engineArgs start vm kind) key body annex ext sc
    | none => err ≠ 0
  else err = 0 ∧ readLE m b 1 = 4

end BtcLean.Impl.ISA.Taproot
