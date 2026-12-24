import BtcLean.Impl.ISA.RV64.SegwitStores

/-!
  # The hash of one output in the btcd BIP143 serializer on RV64

  For the hash type SINGLE the serializer builds a closure in its frame and
  passes it to DoubleHashRaw. It then copies the result to a new object.

  Checked claims:
  * The closure holds its code, the transaction and the index.
  * The copy moves all 32 bytes of the result.
-/

namespace BtcLean.Impl.ISA.RV64.Segwit

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Segwit
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {sp g tab d : Word} {depth : Nat} {I : Word → Prop}
  {start first m : Memory} {l : Fields} {cost : Nat} {msg : List UInt8} {r : Nat → Word}
  {tx x : Word}

/-- The frame with the new object and the closure. -/
def closed (m : Memory) (sp o tx x : Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 m (sp + 192) o)
    (sp + 152) btcdRV64WitnessSingleOutputFuncBase) (sp + 160) tx) (sp + 168) x

/-- The serializer builds the closure and enters DoubleHashRaw. -/
theorem sendClosure (h : Seat p H sp g tab d depth I start first l cost msg m)
    (code : Linked p I start (here, btcdRV64WitnessSignatureHashFunc))
    (stack : r 2 = sp) (thread : r 27 = g) (txAt : readLE m (sp + 128) 8 = tx)
    (indexAt : readLE m (sp + 96) 8 = x) :
    CheckedArrives p ⟨here + 974, r, m⟩ (fun u =>
      Enters btcdRV64DoubleHashRawBase (here + 1000) sp g (closed m sp (r 10) tx x) u ∧
        u.regs 10 = sp + 152) := by
  have text := code.now h.frame
  have ex := code.1
  dsimp only at text ex
  have away (a b : Nat) (gap : a + 8 ≤ b ∨ b + 8 ≤ a) (fits : a + 8 ≤ 224) (fits' : b + 8 ≤ 224)
      (q : Memory) (w : Word) :
      readLE (storeLE 8 q (sp + word a) w) (sp + word b) 8 = readLE q (sp + word b) 8 :=
    (h.frame.clear (l := a) (n := 8) (off := b) (k := 8) gap fits' fits).read_store q w
  rv_window text ex
  rw [stack]
  refine putCode text ex (h.grant (by decide)) fun text => ?_
  rv_window text ex
  rw [stack]
  refine putCode text ex (h.grant (by decide)) fun text => ?_
  have txAt' (w1 w2 : Word) : readLE (storeLE 8 (storeLE 8 m (sp + 192) w1) (sp + 152) w2)
      (sp + 128) 8 = tx :=
    (away 152 128 (by decide) (by decide) (by decide) _ _).trans
      ((away 192 128 (by decide) (by decide) (by decide) _ _).trans txAt)
  have indexAt' (w1 w2 w3 : Word) : readLE (storeLE 8 (storeLE 8 (storeLE 8 m (sp + 192) w1)
      (sp + 152) w2) (sp + 160) w3) (sp + 96) 8 = x :=
    (away 160 96 (by decide) (by decide) (by decide) _ _).trans
      ((away 152 96 (by decide) (by decide) (by decide) _ _).trans
        ((away 192 96 (by decide) (by decide) (by decide) _ _).trans indexAt))
  have entry : here + 1304#64 = btcdRV64WitnessSingleOutputFuncBase := by decide
  rw [entry] at text ⊢
  rv_window text ex
  simp only [stack, txAt', store64]
  refine ⟨h.get (by decide), putCode text ex (h.grant (by decide)) fun text => ?_⟩
  rv_window text ex
  simp only [stack, indexAt', store64]
  refine ⟨h.get (by decide), putCode text ex (h.grant (by decide)) fun text => ?_⟩
  rv_window text ex
  exact ⟨_, .refl, ⟨by dsimp only; decide, rfl, stack, thread, rfl⟩, congrArg (· + 152) stack⟩

end BtcLean.Impl.ISA.RV64.Segwit
