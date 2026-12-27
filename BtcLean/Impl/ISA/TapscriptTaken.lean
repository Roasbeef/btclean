import BtcLean.Impl.ISA.TapscriptCheck
import BtcLean.Impl.ISA.TapscriptMade

/-!
  # The result of the tapscript constructor in a frame of btcd

  newBaseTapscriptSigVerifier returns its record in the frame of the opcode. The
  opcode copies the record inside its frame and lends the copy to the verify
  method. This module follows the record through these steps on both
  architectures.

  Checked claims:
  * The record stays valid in the larger frame of the opcode.
  * The verify method may read the copy, which describes the same verifier.
-/

namespace BtcLean.Impl.ISA.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash (ScriptPathExtension)

/-- The opcode has the result of the constructor at `b`. The word `err` is the
type of the error. The arguments of the signature hash come from the memory
`start`. The signature cache is `sc`, and the default is no cache. -/
def Taken (p : Permissions) (H : GoHeap) (a : StackArea) (I : Word → Prop) (start : Memory)
    (b vm : Word) (key sig : List UInt8) (annex : Option (List UInt8)) (ext : ScriptPathExtension)
    (err : Word) (m : Memory) (sc : Word := 0) : Prop :=
  if key.length = 32 then
    match parsed key sig with
    | some (kind, body) => err = 0 ∧ ∃ o, GoOwned p H a I o 160 m ∧
        TapscriptAt (fun x => p.readable x ∧ Among I [(o, 160)] x) m b vm o
          (engineArgs start vm kind) key body annex ext sc
    | none => err ≠ 0
  else err = 0 ∧ readLE m b 1 = 4

variable {p : Permissions} {H : GoHeap} {a : StackArea} {I : Word → Prop} {start heap m m0 : Memory}
  {b vm err sp g sc : Word} {key sig body : List UInt8} {annex : Option (List UInt8)} {kind : UInt8}
  {ext : ScriptPathExtension} {depth top low src c : Nat} {copies : List (Nat × Nat)}
  {writerAssert : GoAssert}

/-- The result in the frame of the opcode. -/
theorem Made.taken
    (made : Made p H ⟨a.sp, a.depth, low⟩ I heap b vm key sig annex ext err m sc)
    (f : GoFrame p H a g I start heap)
    (args : ∀ kind, engineArgs heap vm kind = engineArgs start vm kind) :
    Taken p H a I start b vm key sig annex ext err m sc := by
  unfold Made at made
  unfold Taken
  by_cases size : key.length = 32
  · rw [ite_eq_left size] at made ⊢
    cases result : parsed key sig with
    | none =>
      rw [result] at made
      exact made
    | some found =>
      rw [result] at made
      obtain ⟨fine, o, own, free, record⟩ := made
      exact ⟨fine, o, own.taller f free fun _ => id, args _ ▸ record⟩
  rwa [ite_eq_right size] at made ⊢

/-- The constructor fails exactly for a key of 32 bytes and a signature with a
wrong encoding. -/
theorem Taken.fine (h : Taken p H a I start b vm key sig annex ext err m sc) :
    err = 0 ↔ ¬(key.length = 32 ∧ parsed key sig = none) := by
  unfold Taken at h
  by_cases size : key.length = 32
  · rw [ite_eq_left size] at h
    cases result : parsed key sig with
    | none =>
      rw [result] at h
      exact ⟨fun zero => absurd zero h, fun no => absurd ⟨size, rfl⟩ no⟩
    | some found =>
      rw [result] at h
      exact ⟨fun _ no => absurd no.2 nofun, fun _ => h.1⟩
  rw [ite_eq_right size] at h
  exact ⟨fun _ no => size no.1, fun _ => h.1⟩

/-- A part of the frame of the opcode, which its callee may read. -/
theorem lentSpan (f : GoFrame p H ⟨sp, depth, top⟩ g I start m) (inside : c + 288 ≤ top)
    {os : List (Word × Nat)} (mem : (sp + word c, 288) ∈ os) :
    Span (fun x => p.readable x ∧ Among I os x) (sp + word c) 288 :=
  Among.span (r := (sp + word c, 288)) (f.held.high f.held.read inside) mem

/-- The verify method gets a copy of the record of a tapscript verifier. -/
theorem Taken.lend (h : Taken p H ⟨sp, depth, top⟩ I start (sp + word src) vm key sig annex ext
      err m0 sc)
    (size : key.length = 32) (result : parsed key sig = some (kind, body))
    (before : GoFrame p H ⟨sp, depth, top⟩ g I start m0)
    (f : GoFrame p H ⟨sp, depth, top⟩ g I start m)
    (moves : GoEffect p writerAssert H sp (GoLocals.parts ⟨sp, depth, top⟩ copies) 0 m0 m)
    (inner : ∀ r ∈ copies, r.1 + r.2 ≤ top) (fits : low ≤ c ∧ c + 288 ≤ top) (line : c % 8 = 0)
    (words : ∀ i < 36, readLE m (sp + word (c + 8 * i)) 8 = readLE m0 (sp + word (src + 8 * i)) 8) :
    ∃ o, GoFrame p H ⟨sp, depth, low⟩ g (Among I [(sp + word c, 288), (o, 160)]) m m ∧
      readLE m (sp + word c) 1 = 3 ∧
      RecordLeaf (fun x => p.readable x ∧ Among I [(sp + word c, 288), (o, 160)] x) m
        (sp + word c) annex ext ∧
      VerifierWith (fun x => p.readable x ∧ Among I [(sp + word c, 288), (o, 160)] x) m
        (sp + word c + 120) (engineArgs start vm kind) key body annex sc := by
  unfold Taken at h
  rw [ite_eq_left size, result] at h
  obtain ⟨-, o, own, record⟩ := h
  have base : GoFrame p H ⟨sp, depth, top⟩ g (Among I [(o, 160)]) m0 m0 :=
    before.sources fun r mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact .owned own
  have still : ∀ a, (p.readable a ∧ Among I [(o, 160)] a) → m a = m0 a := by
    refine fun a h => (base.after moves fun a mem r one => ?_).same a h.2
    obtain ⟨c, part, rfl⟩ := List.mem_map.mp one
    exact base.spare (inner c part) a mem
  have shift (c i : Nat) : sp + word (c + 8 * i) = sp + word c + word (8 * i) := by
    rw [word, BitVec.ofNat_add, ← BitVec.add_assoc]
  refine ⟨o, (f.enter (d := depth) (top := low) (Nat.le_refl _)
      (by change low ≤ top; omega)).sources fun r mem => ?_,
    record.copy (b := sp + word c) still
      (fun a h => ⟨h.1, h.2.imp_right fun ⟨r, mem, near⟩ => ⟨r, .tail _ mem, near⟩⟩)
      (lentSpan f fits.2 (.head _)) ?_ fun i small => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact .slot f (Nat.le_refl _) fits.1 fits.2
    exact (Source.owned (own.after moves.grown)).enter f (Nat.le_refl _)
      (by change low ≤ top; omega)
  · have := f.aligned
    dsimp only at this
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
    omega
  rw [← shift, ← shift]
  exact words i small

/-- The verify method gets a copy of the record for a key of an unknown type. -/
theorem Taken.lendUnknown (h : Taken p H ⟨sp, depth, top⟩ I start (sp + word src) vm key sig annex
      ext err m0 sc) (size : key.length ≠ 32)
    (f : GoFrame p H ⟨sp, depth, top⟩ g I start m) (fits : low ≤ c ∧ c + 288 ≤ top)
    (words : ∀ i < 36, readLE m (sp + word (c + 8 * i)) 8 = readLE m0 (sp + word (src + 8 * i)) 8) :
    GoFrame p H ⟨sp, depth, low⟩ g (Among I [(sp + word c, 288)]) m m ∧
      readLE m (sp + word c) 1 = 4 := by
  unfold Taken at h
  rw [ite_eq_right size] at h
  refine ⟨(f.enter (d := depth) (top := low) (Nat.le_refl _)
    (by change low ≤ top; omega)).sources fun r mem => ?_,
    (same_byte (words 0 (by decide))).trans h.2⟩
  obtain rfl := List.mem_singleton.mp mem
  exact .slot f (Nat.le_refl _) fits.1 fits.2

end BtcLean.Impl.ISA.Taproot
