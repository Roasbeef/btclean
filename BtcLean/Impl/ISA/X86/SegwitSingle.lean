import BtcLean.Impl.ISA.X86.SegwitCalls
import BtcLean.Impl.ISA.X86.SegwitPrologue

/-!
  # The closure for a single output in the btcd serializer on x86-64

  For a hash type SINGLE the serializer builds a closure with the
  transaction and the index in its frame, and it passes the closure to
  DoubleHashRaw.

  Checked claims:
  * The closure holds the code address, the transaction and the index.
-/

namespace BtcLean.Impl.ISA.X86.Segwit

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Segwit
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {sp g tab d : Word} {depth : Nat} {I : Word → Prop}
  {start first : Memory} {l : Fields} {cost : Nat} {msg : List UInt8} {s : State} {tx x : Word}

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

/-- The frame with the new object and the closure. -/
def closed (m : Memory) (sp o tx x : Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 m (sp + 168) o)
    (sp + 128) btcdAMD64WitnessSingleOutputFuncBase) (sp + 136) tx) (sp + 144) x

/-- The serializer builds the closure and enters DoubleHashRaw. -/
theorem sendClosure (h : Seat p H sp g tab d depth I start first l cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64WitnessSignatureHashFunc)) (user : Canonical p)
    (deep : 8 ≤ depth) (at_ : Runs (here + 1181) sp g s)
    (txAt : readLE s.mem (sp + 104) 8 = tx) (indexAt : readLE s.mem (sp + 80) 8 = x) :
    CheckedArrives p s (fun u =>
      Enters btcdAMD64DoubleHashRawBase (here + 1243) sp g (closed s.mem sp (s.regs 0) tx x) u ∧
        u.regs 0 = sp + 128) := by
  have away (a b : Nat) (gap : a + 8 ≤ b ∨ b + 8 ≤ a) (fits : a + 8 ≤ 208) (fits' : b + 8 ≤ 208)
      (q : Memory) (w : Word) :
      readLE (storeLE 8 q (sp + word a) w) (sp + word b) 8 = readLE q (sp + word b) 8 :=
    (h.frame.clear (l := a) (n := 8) (off := b) (k := 8) gap fits' fits).read_store q w
  refine block h code at_ fun f fs text ex => ?_
  x86_block text
  simp only [zeroAdd, at_.stack]
  refine putCode text ex (h.grant user (by decide)) fun text => ?_
  x86_block text
  simp only [zeroAdd, at_.stack]
  refine putCode text ex (h.grant user (by decide)) fun text => ?_
  have txAt' (w1 w2 : Word) : readLE (storeLE 8 (storeLE 8 s.mem (sp + 168) w1) (sp + 128) w2)
      (sp + 104) 8 = tx :=
    (away 128 104 (by decide) (by decide) (by decide) _ _).trans
      ((away 168 104 (by decide) (by decide) (by decide) _ _).trans txAt)
  have indexAt' (w1 w2 w3 : Word) : readLE (storeLE 8 (storeLE 8 (storeLE 8 s.mem (sp + 168) w1)
      (sp + 128) w2) (sp + 136) w3) (sp + 80) 8 = x :=
    (away 136 80 (by decide) (by decide) (by decide) _ _).trans
      ((away 128 80 (by decide) (by decide) (by decide) _ _).trans
        ((away 168 80 (by decide) (by decide) (by decide) _ _).trans indexAt))
  x86_block text
  simp only [zeroAdd, at_.stack, txAt']
  refine ⟨h.get user (by decide), putCode text ex (h.grant user (by decide)) fun text => ?_⟩
  x86_block text
  simp only [zeroAdd, at_.stack, indexAt']
  refine ⟨h.get user (by decide), putCode text ex (h.grant user (by decide)) fun text => ?_⟩
  x86_block text
  simp only [zeroAdd, at_.stack]
  have entry : here + (1189#64 + (7#64 + 372)) = btcdAMD64WitnessSingleOutputFuncBase := by decide
  rw [entry]
  exact ⟨below user h.frame deep, by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, rfl, at_.thread, at_.low, at_.high⟩,
      congrArg (storeLE _ _ _) (by decide)⟩, rfl⟩

end BtcLean.Impl.ISA.X86.Segwit
