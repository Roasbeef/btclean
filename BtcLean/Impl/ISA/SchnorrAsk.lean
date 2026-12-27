import BtcLean.Impl.ISA.SchnorrRecord
import BtcLean.Impl.ISA.ObjectFields
import BtcLean.Impl.ISA.TaprootVerifier

/-!
  # How the Taproot verifiers of btcd fill the record of a Schnorr check

  The key path and the script path copy the slices of the key and of the
  signature from the record of the verifier to a record in their frame. The
  third slice is the new signature hash. The frames differ, but the words of
  the record do not.

  Checked claims:
  * The filled record describes the check of the signature over the hash.
  * It also holds the signature with its hash type, which only a cache reads.
-/

namespace BtcLean.Impl.ISA.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The words of the record at offset `b` of a frame. The verifier is at `c`,
and the signature hash at `d`. -/
abbrev checkFields (b : Nat) (start : Memory) (c d : Word) : Fields :=
  [(b, 1, 1), (b + 8, 8, readLE start c 8), (b + 16, 8, readLE start (c + 8) 8),
    (b + 24, 8, readLE start (c + 16) 8), (b + 32, 8, readLE start (c + 48) 8),
    (b + 40, 8, readLE start (c + 56) 8), (b + 48, 8, readLE start (c + 64) 8),
    (b + 80, 8, d), (b + 88, 8, 32), (b + 96, 8, 32)]

/-- The record in the frame describes the Schnorr check. -/
theorem checkFields_record {p : Permissions} {H : GoHeap} {sp g c d : Word} {depth top b : Nat}
    {I : Word → Prop} {start m : Memory} {v : Args} {key sig hash : List UInt8}
    {annex : Option (List UInt8)} {sc : Word} (frame : GoFrame p H ⟨sp, depth, top⟩ g I start m)
    (holds : ∀ f ∈ checkFields b start c d, readLE m (sp + word f.1) f.2.1 = f.2.2)
    (record : VerifierWith (fun x => p.readable x ∧ I x) start c v key sig annex sc)
    (own : Span p.readable d 32) (bytes : ShaReply.argument m d 32 = hash)
    (size : hash.length = 32) (line : b % 8 = 0) (fits : b + 104 ≤ top) :
    SchnorrRecord (fun x => p.readable x ∧ Among I [(sp + word b, 104), (d, 32)] x) m
      (sp + word b) key sig hash := by
  have same : ∀ x, (p.readable x ∧ I x) → m x = start x := fun x h => frame.same x h.2
  have sub : ∀ x, (p.readable x ∧ I x) →
      p.readable x ∧ Among I [(sp + word b, 104), (d, 32)] x := fun x h => ⟨h.1, .inl h.2⟩
  have shift (i j : Nat) : sp + word i + word j = sp + word (i + j) := by
    rw [BitVec.add_assoc, word, word, ← BitVec.ofNat_add]
  have at_ (i j : Nat) (x : Word) (mem : (b + (i + j), 8, x) ∈ checkFields b start c d) :
      readLE m (sp + word b + word i + word j) 8 = x := by
    rw [shift, shift, Nat.add_assoc]
    exact holds _ mem
  have head (i : Nat) (x : Word) (mem : (b + i, 8, x) ∈ checkFields b start c d) :
      readLE m (sp + word b + word i) 8 = x := by
    rw [shift]
    exact holds _ mem
  have align := frame.aligned
  have ptr : readLE m (sp + word b + 80) 8 = d := head 80 _ (by simp)
  have len : readLE m (sp + word b + 80 + 8) 8 = 32 := at_ 80 8 _ (by simp)
  have cap : readLE m (sp + word b + 80 + 16) 8 = 32 := at_ 80 16 _ (by simp)
  refine {
    aligned := ?_
    span := Among.span (r := (sp + word b, 104)) (frame.held.high frame.held.read fits) (.head _)
    kind := byte_of_read (b := 1) (holds (b, 1, 1) (.head _))
    key := record.key.copy same sub (head 8 _ (by simp)) (at_ 8 8 _ (by simp))
      (at_ 8 16 _ (by simp))
    sig := record.sig.copy same sub (head 32 _ (by simp))
      ((at_ 32 8 (readLE start (c + 56) 8) (by simp)).trans ?_)
      ((at_ 32 16 (readLE start (c + 64) 8) (by simp)).trans ?_)
    hash := ⟨by rw [len, size]; rfl, by rw [cap, size]; decide, ?_, ?_⟩ }
  · dsimp only at align
    rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · rw [BitVec.add_assoc]
    rfl
  · rw [BitVec.add_assoc]
    rfl
  · rw [ptr, size]
    exact Among.span (r := (d, 32)) own (.tail _ (.head _))
  rw [ptr, size]
  exact bytes

/-- The words of the record for the signature that a cache compares. The record
is at offset `b` of a frame, and the verifier at `c`. -/
abbrev wholeFields (b : Nat) (start : Memory) (c : Word) : Fields :=
  [(b + 56, 8, readLE start (c + 24) 8), (b + 64, 8, readLE start (c + 32) 8),
    (b + 72, 8, readLE start (c + 40) 8)]

/-- The record in the frame holds the signature with its hash type. -/
theorem wholeFields_slice {p : Permissions} {H : GoHeap} {sp g c : Word} {depth top b : Nat}
    {I : Word → Prop} {start m : Memory} {os : List (Word × Nat)} {whole : List UInt8}
    (frame : GoFrame p H ⟨sp, depth, top⟩ g I start m)
    (holds : ∀ f ∈ wholeFields b start c, readLE m (sp + word f.1) f.2.1 = f.2.2)
    (slice : SliceAt (fun x => p.readable x ∧ I x) start (c + 24) whole) :
    SliceAt (fun x => p.readable x ∧ Among I os x) m (sp + word b + 56) whole := by
  have shift (i j : Nat) : sp + word i + word j = sp + word (i + j) := by
    rw [BitVec.add_assoc, word, word, ← BitVec.ofNat_add]
  have at_ (i j : Nat) (x : Word) (mem : (b + (i + j), 8, x) ∈ wholeFields b start c) :
      readLE m (sp + word b + word i + word j) 8 = x := by
    rw [shift, shift, Nat.add_assoc]
    exact holds _ mem
  refine slice.copy (fun x h => frame.same x h.2) (fun x h => ⟨h.1, .inl h.2⟩) ?_
    ((at_ 56 8 (readLE start (c + 32) 8) (by simp)).trans ?_)
    ((at_ 56 16 (readLE start (c + 40) 8) (by simp)).trans ?_)
  · rw [show (56 : Word) = word 56 from rfl, shift]
    exact holds _ (.head _)
  · rw [BitVec.add_assoc]
    rfl
  rw [BitVec.add_assoc]
  rfl

end BtcLean.Impl.ISA.Taproot
