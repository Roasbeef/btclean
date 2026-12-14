import BtcLean.Impl.ISA.RV64.ExecuteParserEnter
import BtcLean.Impl.ISA.RV64.ExecuteRipemdClear

/-!
  # From the RV64 parser to parseBaseSigAndPubkey

  Checked claims:
  * The real fourteen stores initialize the words at offsets 64 to
    168, retaining all spills, the original link and the enclosing link.
  * The JAL at +130 sets the +134 parser continuation.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r q : Nat → Word}
  {sp vm ra g : Word} {s t u v : State}

/-- The generic offset-64 zero stores fit the parser's local range. -/
theorem parserClear_framed (m : Memory) (sp : Word) (n : Nat) (fit : n ≤ 14) :
    Framed m (clearReceiver m sp n) (sp + 64) 112 := by
  induction n with
  | zero => exact fun _ _ _ => rfl
  | succ n ih =>
    rw [clearReceiver, show sp + word (64 + 8 * n) = sp + 64 + word (8 * n) by
      rw [BitVec.add_assoc, word, BitVec.ofNat_add]
      rfl]
    apply Framed.write _ (ih (by omega))
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega

/-- The linked stores initialize the parser's fourteen words. The
actual JAL then forwards both slices and the engine unmodified. -/
theorem parserInvoke (mapped :
    Mapped btcdRV64ParseBaseSigVerifierBase btcdRV64ParseBaseSigVerifier m)
    (ex : TextAccess p btcdRV64ParseBaseSigVerifierBase btcdRV64ParseBaseSigVerifier.size)
    (safe : DisjointRead sp 240 btcdRV64ParseBaseSigVerifierBase btcdRV64ParseBaseSigVerifier.size)
    (write : Span p.writable sp 240) (aligned : sp.toNat % 8 = 0)
    (dst : r 5 = sp + 64) :
    CheckedArrives p ⟨btcdRV64ParseBaseSigVerifierBase + 74, r, m⟩ (fun t =>
      t.pc = btcdRV64ParseBaseSigAndPubkeyBase ∧
      t.regs 1 = btcdRV64ParseBaseSigVerifierBase + 134 ∧
      t.regs 2 = r 2 ∧ VerifierArgs r t.regs ∧ t.mem = clearReceiver m sp 14) := by
  iterate 14
    rv_block mapped
    simp only [dst, BitVec.add_assoc, BitVec.reduceAdd, store64]
    apply frameStore mapped safe write aligned (by decide) (by decide)
    intro mapped
  rv_block mapped
  exact ⟨_, .refl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
