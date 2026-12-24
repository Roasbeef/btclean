import BtcLean.Impl.ISA.RV64.EcdsaSlice
import BtcLean.Impl.ISA.X86.GoNested

/-!
  # The signature check that btcd passes on x86-64

  The base verifier puts the public key, the signature and the digest into one
  record. CheckSignature passes a pointer to it on to VerifySigCheck.

  Checked claims:
  * The record and its slices are inputs of a callee too.
-/

namespace BtcLean.Impl.ISA.X86.Ecdsa

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Ecdsa (Slice)
open BtcLean.Impl.ISA.Segwit (Fields Holds)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The tag of an ECDSA check and the three slices. -/
abbrev fields (key keyLen keyCap der derLen derCap msg msgLen msgCap : Word) : Fields :=
  [(0, 1, 0), (8, 8, key), (16, 8, keyLen), (24, 8, keyCap), (32, 8, der), (40, 8, derLen),
    (48, 8, derCap), (80, 8, msg), (88, 8, msgLen), (96, 8, msgCap)]

/-- The record at `a` holds this check. -/
structure Record (p : Permissions) (H : GoHeap) (area : StackArea) (m : Memory) (a : Word)
    (key der msg : List UInt8) : Prop where
  /-- The routine can read the record. -/
  source : Source p H area m a 104
  /-- The fields and the bytes of the three slices. -/
  slices : ∃ k kn kc d dn dc h hn hc, Holds m a (fields k kn kc d dn dc h hn hc) ∧
    Slice (Reads p H area m) m k kn kc key ∧ Slice (Reads p H area m) m d dn dc der ∧
    Slice (Reads p H area m) m h hn hc msg

variable {p : Permissions} {H : GoHeap} {L : Layout} {sp g ret base a ptr len cap : Word}
  {depth d slots cost : Nat} {I : Word → Prop} {start first m : Memory} {l : Fields} {u : State}
  {bytes key der msg : List UInt8}

/-- A slice of the routine is a slice of its callee. -/
theorem _root_.BtcLean.Impl.ISA.X86.Kept.slice_in
    (h : Kept p H L sp g depth I start first l cost u.mem)
    (at_ : Enters base ret sp g m u) (deep : 8 + d ≤ depth) (fits : slots ≤ 8 + L.top)
    (s : Slice (Reads p H ⟨sp, depth, L.top⟩ first) first ptr len cap bytes) :
    Slice (Reads p H ⟨u.regs 4, d, slots⟩ u.mem) u.mem ptr len cap bytes where
  size := s.size
  room := s.room
  span := (h.source (Reads.source s.span)).reads.mono fun _ => h.lends at_ deep fits
  bytes i hi := (h.same (Reads.source s.span) i hi).trans (s.bytes i hi)

/-- The record of the routine is one of its callee. -/
theorem Record.callee (r : Record p H ⟨sp, depth, L.top⟩ first a key der msg)
    (h : Kept p H L sp g depth I start first l cost u.mem) (at_ : Enters base ret sp g m u)
    (deep : 8 + d ≤ depth) (fits : slots ≤ 8 + L.top) :
    Record p H ⟨u.regs 4, d, slots⟩ u.mem a key der msg where
  source := Reads.source ((h.source r.source).reads.mono fun _ => h.lends at_ deep fits)
  slices := by
    obtain ⟨k, kn, kc, d, dn, dc, q, qn, qc, holds, ks, ds, qs⟩ := r.slices
    refine ⟨k, kn, kc, d, dn, dc, q, qn, qc, fun f mem => (h.load r.source f.1 f.2.1 ?_).trans
      (holds f mem), h.slice_in at_ deep fits ks, h.slice_in at_ deep fits ds,
      h.slice_in at_ deep fits qs⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact of_decide_eq_true rfl

/-- The record is one below the frame of the routine. -/
theorem Record.within {k top : Nat} {area : StackArea} (r : Record p H area first a key der msg)
    (f : GoFrame p H area g I start m) (deep : k + d ≤ area.depth) (fits : top ≤ k + area.top) :
    Record p H (area.callee k d top) first a key der msg where
  source := r.source.callee f.held deep fits
  slices := by
    have inner {ptr len cap : Word} {bytes : List UInt8}
        (s : Slice (Reads p H area first) first ptr len cap bytes) :
        Slice (Reads p H (area.callee k d top) first) first ptr len cap bytes :=
      { s with span := s.span.mono fun _ h => h.callee f.held deep fits }
    obtain ⟨k, kn, kc, d, dn, dc, q, qn, qc, holds, ks, ds, qs⟩ := r.slices
    exact ⟨k, kn, kc, d, dn, dc, q, qn, qc, holds, inner ks, inner ds, inner qs⟩

end BtcLean.Impl.ISA.X86.Ecdsa
