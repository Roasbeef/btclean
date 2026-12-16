import BtcLean.Impl.ISA.X86.EvalPubKeyLaxSequenceLong

/-!
  # The outer sequence tag and length

  The initial comparison uses the measured signature length.
  The signed test on its second byte selects the extended case.

  Checked claims:
  * The first INTEGER sees the exact suffix after the ignored
    sequence field, or the checked parser reports zero.
-/

namespace BtcLean.Impl.ISA.X86.Eval.PubKey

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.SecpParse
open BtcLean.Secp256k1 (natOfBytes)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base fs data : Word} {first : Bool} {a b body : List UInt8}
  {off total z : Nat}

open BtcLean.Secp256k1

/-- The ignored length follows a mandatory sequence tag. -/
def sequenceBytes : List UInt8 → Option (List UInt8)
  | [] => none
  | tag :: rest => if tag = 0x30 then Der.skipSequenceLength rest else none

/-- Missing or mismatched initial bytes return failure. A correct
sequence tag and length leave the parser at the first INTEGER. -/
theorem laxSequence (code : Mapped base coreAMD64ParseDerLax m)
    (ex : UserSpan p.executable base coreAMD64ParseDerLax.size)
    (src : r 5 = data) (len : r 3 = word total) (read : UserSpan p.readable data total)
    (h : LaxSuffix m data total 0 a) :
    CheckedArrives p ⟨base + 83, r, f, m, fs⟩ (fun t =>
      t.mem = m ∧ t.fsBase = fs ∧ SequenceAt base data r m total (sequenceBytes a) t) := by
  have fetch : Need (some p)
      (fun p => UserSpan p.executable base coreAMD64ParseDerLax.size) := Need.some.mpr ex
  x86_block code
  rw [len]
  cases a with
  | nil =>
    have z : total = 0 := h.size.symm
    rw [z, ite_eq_left (by decide)]
    exact ⟨(ex.2 416 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl⟩
  | cons byte xs =>
    have diff : ¬(word total == 0) = true := by rw [BEq.comm]; exact h.more
    rw [ite_eq_right diff]
    x86_block code
    simp only [src, zeroAdd, addZero]
    have first := h.field.initialByte
    rw [show word 0 = 0#64 from rfl, BitVec.add_zero] at first
    refine ⟨by simpa [word] using h.access read, ?_⟩
    rw [first]
    by_cases correct : byte = 0x30
    case neg =>
      erw [ite_eq_left (tagDiff correct)]
      x86_block code
      simp only [sequenceBytes, ite_eq_right correct]
      exact ⟨(ex.2 416 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl⟩
    subst byte
    rw [ite_eq_right (by decide)]
    x86_block code
    rw [len]
    cases xs with
    | nil =>
      have one : total = 1 := h.size.symm
      rw [one, ite_eq_left (by decide)]
      x86_block code
      exact ⟨(ex.2 416 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl⟩
    | cons tag a =>
      have ne : ¬(word total == 1) = true := by rw [BEq.comm]; exact h.next.more
      rw [ite_eq_right ne]
      x86_block code
      simp only [src, zeroAdd, BitVec.reduceAdd]
      refine ⟨h.next.access read, ?_⟩
      erw [h.next.field.initialByte]
      by_cases small : tag.toNat < 128
      · rw [ite_eq_right (shortSigned small)]
        simp only [sequenceBytes, ↓reduceIte, Der.skipSequenceLength, ite_eq_left small]
        exact ⟨(ex.2 131 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl,
          ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, len, 2, rfl, h.next.next⟩
      rw [ite_eq_left (longSigned (tag := tag) (by omega))]
      let q := put (put (put r 0 0) 1 (word tag.toNat)) 2 2
      have saved : LaxSaved r q := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      have path (flags : Flags) : CheckedArrives p ⟨base + 456, q, flags, m, fs⟩ (fun t =>
          t.mem = m ∧ t.fsBase = fs ∧
            SequenceAt base data r m total (Der.skipSequenceLength (tag :: a)) t) := by
        obtain ⟨ok, t, run, mem, thread, result⟩ :=
          sequenceLong (r := q) (f := flags) (fs := fs) (tag := tag) code ex len rfl rfl
            (by omega) h.next.next
        exact ⟨ok, t, run, mem, thread, result.before saved⟩
      exact path _

end BtcLean.Impl.ISA.X86.Eval.PubKey
