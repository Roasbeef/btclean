import BtcLean.Impl.ISA.HeapPrivate
import BtcLean.Impl.ISA.Spend.CheckEcdsa
import BtcLean.Impl.ISA.X86.CheckSigCheckerVerdict
import BtcLean.Impl.ISA.X86.CheckSigVerify
import BtcLean.Impl.ISA.X86.CheckSigVerifyBytes

/-!
  # The operands of the x86-64 ECDSA checker

  Behind the digest call the checker holds the key and the digest in its frame
  and a copy of the signature in a storage block. It passes them to the
  function that verifies the signature.

  Checked claims:
  * The operands survive changes of the stack below the frame.
  * They meet the conditions of CPubKey::Verify.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Secp256k1
open Core.SecpParse (Faithful)

set_option maxRecDepth 65536

/-- The stack below the frame of the checker. -/
abbrev belowCheck (sp : Word) : Word × Nat := (sp - 61440#64, 61440)

/-- The operands of the verification. The frame of the checker is at `sp`. -/
structure VerifierOperands (p : Permissions) (H : Heap (Data p)) (S : Word × Nat) (base : Memory)
    (sp a : Word) (mine : List (Word × Nat)) (k : Nat) (key digest body : List UInt8)
    (m : Memory) : Prop where
  /-- The frame of the checker. -/
  frame : StackFrame S 61440 224 sp
  /-- The first byte of the key fits its length. -/
  shape : Spend.HasKeyShape key
  /-- The storage in use. -/
  work : HeapWork H S base m mine k
  /-- The operands. -/
  bytes : VerifyBytes sp a key digest body m
  /-- The copy of the signature can be read. -/
  read : UserSpan p.readable a body.length
  /-- It is a block in use. -/
  own : ∃ r ∈ mine, Part (a, body.length) r
  /-- The signature is short. -/
  short : body.length < 520

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base m heap : Memory} {fs sp a : Word} {mine : List (Word × Nat)} {k : Nat}
  {key digest body : List UInt8} {encode : Point → Vector UInt8 64}
  {sig : Nat → Nat → Vector UInt8 64}

/-- The stack below the frame belongs to the shared stack. -/
theorem belowCheck_inside (frame : StackFrame S 61440 224 sp) : Part (belowCheck sp) S :=
  .trans (.head (by decide)) frame.inside

/-- An offset below the frame. -/
theorem below_part (o : Word) (n : Nat) (fit : (o + 61440#64).toNat + n ≤ 61440) :
    Part (sp + o, n) (belowCheck sp) := by
  have := Part.at_ (s := belowCheck sp) (o + 61440#64) n fit
  rwa [show sp - 61440#64 + (o + 61440#64) = sp + o by
    rw [BitVec.add_comm o, ← BitVec.add_assoc, BitVec.sub_add_cancel]] at this

/-- The frame lies above it. -/
theorem below_apart (o : Word) (n : Nat) (one : 61440 ≤ (o + 61440#64).toNat)
    (two : (o + 61440#64).toNat + n ≤ 2 ^ 64) : Apart (belowCheck sp) (sp + o, n) := by
  have := Apart.behind (a := sp - 61440#64) (n := n) (k := 61440) (o + 61440#64) one two
  rw [show sp - 61440#64 + (o + 61440#64) = sp + o by
    rw [BitVec.add_comm o, ← BitVec.add_assoc, BitVec.sub_add_cancel]] at this
  exact this.symm

/-- The copy of the signature is not on the stack. -/
theorem VerifierOperands.away
    (d : VerifierOperands p H S base sp a mine k key digest body m) :
    Apart S (a, body.length) := by
  obtain ⟨r, mem, part⟩ := d.own
  exact ((d.work.away r mem).mono_right .refl).symm.mono_right part

/-- The operands survive a call. -/
theorem VerifierOperands.keeps
    (d : VerifierOperands p H S base sp a mine k key digest body m)
    (keep : H.Quiet [belowCheck sp] m heap) :
    VerifierOperands p H S base sp a mine k key digest body heap := by
  have small := keyShort d.shape
  have own (o : Word) (n : Nat) (fit : (o + 61440#64).toNat + n ≤ 61440 + 224) :
      H.Owned m (sp + o) n := d.work.owned (r := (sp + o, n)) ⟨S, by simp, d.frame.slot o n fit⟩
  have gap (o : Word) (n : Nat) (one : 61440 ≤ (o + 61440#64).toNat)
      (two : (o + 61440#64).toNat + n ≤ 2 ^ 64) : Clear [belowCheck sp] (sp + o) n :=
    .single (below_apart o n one two).reads
  have field (o : Word) (n : Nat) (one : 61440 ≤ (o + 61440#64).toNat)
      (fit : (o + 61440#64).toNat + n ≤ 61440 + 224) :
      readLE heap (sp + o) n = readLE m (sp + o) n :=
    keep.keeps.read (own o n fit) (gap o n one (by omega))
  have value : (word body.length).toNat = body.length :=
    Counts.value (by have := d.short; omega)
  have keyValue : (word key.length).toNat = key.length := Counts.value (by omega)
  refine { d with
    work := d.work.quiet keep fun r mem => List.mem_singleton.mp mem ▸ belowCheck_inside d.frame
    bytes := ⟨(keep.keeps.argument ?_ ?_).trans d.bytes.key,
      (keep.keeps.argument (own _ _ (by decide)) (gap _ _ (by decide) (by decide))).trans
        d.bytes.digest,
      d.bytes.vec.some, (field _ _ (by decide) (by decide)).trans d.bytes.vec.first,
      (field _ _ (by decide) (by decide)).trans d.bytes.vec.last,
      (field _ _ (by decide) (by decide)).trans d.bytes.vec.stop,
      (keep.keeps.argument ?_ ?_).trans d.bytes.vec.body⟩ }
  · rw [keyValue]
    exact fun i lt => own 80#64 65 (by decide) i (by omega)
  · rw [keyValue]
    exact fun r mem i lt => gap 80#64 65 (by decide) (by decide) r mem i (by omega)
  · rw [value]
    obtain ⟨r, mem, part⟩ := d.own
    exact d.work.owned (r := (a, body.length)) ⟨r, List.mem_cons_of_mem _ mem, part⟩
  · rw [value]
    exact .single (d.away.mono (belowCheck_inside d.frame)).reads

/-- One call of CPubKey::Verify with its frame at the offset `e`. -/
theorem VerifierOperands.job {back e : Word}
    (d : VerifierOperands p H S base sp a mine k key digest body m)
    (ses : Session p H lib S base fs) (held : SecpHeld p H S base)
    (cover : lib.Covers (secpLibrary p encode sig)) (faithful : Faithful encode sig)
    (inner : StackFrame S 57344 176 (sp + e))
    (part : Part (verifyRange (sp + e)) (belowCheck sp)) (user : back.toNat < 2 ^ 47)
    (link : readLE m (sp + e + 168#64) 8 = back) :
    VerifyJob p H lib S base m fs (sp + e) back (sp + 80#64) (sp + 48#64) (sp + 16#64) a encode
      sig key digest body := by
  have small := keyShort d.shape
  exact {
    ses
    held
    cover
    faithful
    shape := d.shape
    frame := inner
    user
    link
    keyStack := (Part.head small).trans (d.frame.slot 80#64 65 (by decide))
    keyAway := ((below_apart 80#64 65 (by decide) (by decide)).mono part).mono_right (.head small)
    keyBytes := d.bytes.key
    digStack := d.frame.slot _ _ (by decide)
    digAway := (below_apart _ _ (by decide) (by decide)).mono part
    dig := d.bytes.digest
    vecStack := d.frame.slot _ _ (by decide)
    vecAway := (below_apart _ _ (by decide) (by decide)).mono part
    first := d.bytes.vec.first
    last := by rw [BitVec.add_assoc]; exact d.bytes.vec.last
    bound := by have := d.short; omega
    read := d.read
    away := d.away
    bytes := d.bytes.vec.body }

end BtcLean.Impl.ISA.X86.CheckSig
