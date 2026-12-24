import BtcLean.Impl.ISA.TapscriptRecord
import BtcLean.Impl.ISA.TaprootParsed
import BtcLean.Impl.ISA.TaprootWitness

/-!
  # The inputs of the tapscript signature verifier in btcd

  newBaseTapscriptSigVerifier takes the public key, the signature and the script
  engine. It reads the transaction, the index, the spent outputs, the caches and
  the annex from the engine. It copies the record of a Taproot verifier, which
  has 160 bytes, to the result area of its caller.

  Checked claims:
  * A copy of all words of a verifier record describes the same verifier.
  * The slice of the annex in the context is a slice in registers.
  * A copied record with a pointer to the engine describes a tapscript verifier.
-/

namespace BtcLean.Impl.ISA.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash (ScriptPathExtension)

/-- The arguments of the signature hash in the engine at `vm`. -/
def engineArgs (m : Memory) (vm : Word) (kind : UInt8) : Args :=
  ⟨readLE m (vm + 96) 8, kind.toUInt32, vm + 8, readLE m (vm + 72) 8, readLE m (vm + 104) 8,
    readLE m (vm + 112) 8⟩

/-- The engine at `vm` runs a script path and has no signature cache. -/
def EngineAt (P : Word → Prop) (m : Memory) (vm : Word) (annex : Option (List UInt8))
    (ext : ScriptPathExtension) : Prop :=
  Span P (vm + 72) 56 ∧ readLE m (vm + 88) 8 = 0 ∧ EngineLeaf P m vm annex ext

variable {P Q : Word → Prop} {m heap : Memory} {x a b c : Word} {v : Args} {key sig : List UInt8}
  {annex : Option (List UInt8)} {ext : ScriptPathExtension}

/-- The annex of the context in three registers. -/
theorem LeafContext.reg (h : LeafContext P m x annex ext) :
    AnnexReg P m (readLE m x 8) (readLE m (x + 8) 8) (readLE m (x + 16) 8) annex := by
  cases annex with
  | none => exact h.plain rfl
  | some a =>
    obtain ⟨full, slice⟩ := h.annex a rfl
    exact ⟨full, slice.size, slice.room, slice.span, slice.bytes⟩

/-- The annex in registers stays valid if its bytes do. -/
theorem AnnexReg.kept (h : AnnexReg P m a b c annex) (same : ∀ y, P y → heap y = m y) :
    AnnexReg P heap a b c annex := by
  cases annex with
  | none => exact h
  | some bytes => exact ⟨h.1, h.2.kept same fun _ => id⟩

/-- The low half of a word. -/
private theorem half {a : Word} : readLE m a 4 = readLE m a 8 &&& 0xffffffff := by
  simp only [readLE]
  bv_decide

/-- Two equal words have equal low halves. -/
private theorem same_half {a a' : Word} (h : readLE heap a' 8 = readLE m a 8) :
    readLE heap a' 4 = readLE m a 4 := by
  rw [half, half, h]

/-- A copy of the record describes the same verifier. -/
theorem VerifierAt.copy (h : VerifierAt P m c v key sig annex) (same : ∀ y, P y → heap y = m y)
    (sub : ∀ y, P y → Q y) (span : Span Q b 160) (aligned : b.toNat % 8 = 0)
    (words : ∀ i < 20, readLE heap (b + word (8 * i)) 8 = readLE m (c + word (8 * i)) 8) :
    VerifierAt Q heap b v key sig annex := by
  have first : readLE heap b 8 = readLE m c 8 := by
    have := words 0 (by decide)
    rwa [show b + word (8 * 0) = b from BitVec.add_zero _,
      show c + word (8 * 0) = c from BitVec.add_zero _] at this
  have part {bytes : List UInt8} (i : Nat) (hi : i + 2 < 20)
      (slice : SliceAt P m (c + word (8 * i)) bytes) :
      SliceAt Q heap (b + word (8 * i)) bytes := by
    have shift (a : Word) (j : Nat) : a + word (8 * i) + word (8 * j) = a + word (8 * (i + j)) := by
      rw [BitVec.add_assoc, word, word, ← BitVec.ofNat_add, Nat.mul_add]
    refine slice.copy same sub (words i (by omega)) ?_ ?_
    · exact (congrArg (readLE heap · 8) (shift b 1)).trans ((words (i + 1) (by omega)).trans
        (congrArg (readLE m · 8) (shift c 1)).symm)
    exact (congrArg (readLE heap · 8) (shift b 2)).trans ((words (i + 2) (by omega)).trans
      (congrArg (readLE m · 8) (shift c 2)).symm)
  have head : SliceAt Q heap b key := by
    have := part 0 (by decide) (by
      rw [show c + word (8 * 0) = c from BitVec.add_zero _]
      exact h.key)
    rwa [show b + word (8 * 0) = b from BitVec.add_zero _] at this
  exact {
    aligned := aligned
    span := span
    full := fun size => first.trans_ne (h.full size)
    key := head
    sig := part 6 (by decide) h.sig
    type := (same_half (words 9 (by decide))).trans h.type
    cache := (words 10 (by decide)).trans h.cache
    hashes := (words 11 (by decide)).trans h.hashes
    tx := (words 12 (by decide)).trans h.tx
    index := (words 13 (by decide)).trans h.index
    plain := fun none => (words 14 (by decide)).trans (h.plain none)
    annex := fun a some => ⟨(words 14 (by decide)).trans_ne (h.annex a some).1,
      part 14 (by decide) (h.annex a some).2⟩
    prevs := (words 17 (by decide)).trans h.prevs
    count := (words 18 (by decide)).trans h.count }

/-- More addresses may be permitted. -/
theorem EngineLeaf.wider (h : EngineLeaf P m vm annex ext) (sub : ∀ y, P y → Q y) :
    EngineLeaf Q m vm annex ext :=
  ⟨h.1.mono sub, h.2.1, {
    h.2.2 with
    span := h.2.2.span.mono sub
    annex := fun a some =>
      have ⟨full, slice⟩ := h.2.2.annex a some
      ⟨full, { slice with span := slice.span.mono sub }⟩ }⟩

/-- The record at `b` holds a Taproot verifier for the engine at `vm`. -/
def TapscriptAt (P : Word → Prop) (m : Memory) (b : Word) (v : Args) (key sig : List UInt8)
    (annex : Option (List UInt8)) (ext : ScriptPathExtension) : Prop :=
  readLE m b 1 = 3 ∧ RecordLeaf P m b annex ext ∧ VerifierAt P m (b + 120) v key sig annex

/-- The parts of the record that the constructor writes. -/
theorem TapscriptAt.of_words (h : VerifierAt P m c v key sig annex)
    (engine : EngineLeaf P heap vm annex ext) (same : ∀ y, P y → heap y = m y)
    (sub : ∀ y, P y → Q y) (span : Span Q b 288) (aligned : b.toNat % 8 = 0)
    (type : readLE heap b 1 = 3) (link : readLE heap (b + 280) 8 = vm)
    (words : ∀ i < 20, readLE heap (b + 120 + word (8 * i)) 8 = readLE m (c + word (8 * i)) 8) :
    TapscriptAt Q heap b v key sig annex ext := by
  refine ⟨type, ⟨span, aligned, by rw [link]; exact engine.wider sub⟩,
    h.copy same sub (span.field 120 160 (by decide)) ?_ words⟩
  rw [BitVec.toNat_add]
  change (b.toNat + 120) % 2 ^ 64 % 8 = 0
  omega

/-- The result of newBaseTapscriptSigVerifier at `b`. The word `err` is the type
of the error. A key of 32 bytes needs a valid signature encoding. Every other
key has an unknown type. -/
def Made (p : Permissions) (H : GoHeap) (a : StackArea) (I : Word → Prop) (start : Memory)
    (b vm : Word) (key sig : List UInt8) (annex : Option (List UInt8)) (ext : ScriptPathExtension)
    (err : Word) (m : Memory) : Prop :=
  if key.length = 32 then
    match parsed key sig with
    | some (kind, body) => err = 0 ∧ ∃ o, GoOwned p H a I o 160 m ∧
        (∀ j, j < 160 → ¬H.live start (o + word j)) ∧
        TapscriptAt (fun x => p.readable x ∧ Among I [(b, 288), (o, 160)] x) m b
          (engineArgs start vm kind) key body annex ext
    | none => err ≠ 0
  else err = 0 ∧ readLE m b 1 = 4

end BtcLean.Impl.ISA.Taproot
