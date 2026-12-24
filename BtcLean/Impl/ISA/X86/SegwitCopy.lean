import BtcLean.Impl.ISA.X86.GoMove
import BtcLean.Impl.ISA.X86.SegwitCalls
import BtcLean.Impl.ISA.X86.SegwitPrologue

/-!
  # The copy of a single output hash in the btcd serializer on x86-64

  For a hash type SINGLE the serializer calls DoubleHashRaw a second time.
  Two vector moves copy the result from the frame to a new object.

  Checked claims:
  * The moves copy all 32 bytes and write only the object.
-/

namespace BtcLean.Impl.ISA.X86.Segwit

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Segwit
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {sp g tab d o : Word} {depth : Nat} {I : Word → Prop}
  {start first : Memory} {l : Fields} {cost : Nat} {msg : List UInt8} {s : State}

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

private theorem addZero (x : Word) : x + 0 = x := BitVec.add_zero x

/-- The serializer copies the result of DoubleHashRaw to its new object. -/
theorem copySingle (h : Seat p H sp g tab d depth I start first l cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64WitnessSignatureHashFunc)) (user : Canonical p)
    (at_ : Runs (here + 1243) sp g s) (cellAt : readLE s.mem (sp + 168) 8 = o)
    (own : GoOwned p H ⟨sp, depth, 208⟩ I o 32 s.mem) :
    CheckedArrives p s (fun u => Runs (here + 1272) sp g u ∧ u.regs 3 = o ∧
      Changes [(o, 32)] s.mem u.mem ∧
      ShaReply.argument u.mem o 32 = ShaReply.argument s.mem sp 32) := by
  refine block h code at_ fun f fs text ex => ?_
  x86_block text
  simp only [zeroAdd, addZero, at_.stack, cellAt]
  have fits : 32 ≤ 208 := by decide
  have access := move_access user h.frame own fits
  have next := halfMoved_read h.frame own fits
  have text := halfMoved_code (sp := sp) user own text ex
  have bytes := moved_bytes s.mem sp o
  refine ⟨h.get user (by decide), access.1, access.2.1, ?_⟩
  change CheckedArrives p ⟨_, _, _, halfMoved s.mem sp o, _⟩ _
  unfold moved at bytes
  generalize halfMoved s.mem sp o = m1 at next text bytes ⊢
  x86_block text 1272
  simp only [zeroAdd, next]
  exact ⟨access.2.2.1, access.2.2.2, by dsimp only; decide, _, .refl,
    at_.next (by dsimp only; decide) ⟨rfl, rfl, rfl, rfl⟩, rfl, bytes⟩

end BtcLean.Impl.ISA.X86.Segwit
