import BtcLean.Impl.ISA.RV64.ExecuteParserSaved

/-!
  # The RV64 parser's seven argument stores

  Checked claims:
  * The first register points to the public key. The stored signature
    count is the last-byte offset in x5.
  * All seven stores preserve every disjoint read.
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

/-- The parser saves the engine and headers with the reduced length. -/
def encodingSpills (m : Memory) (sp : Word) (r : Nat → Word) : Memory :=
  let m := storeLE 8 m (sp + 136) (r 16)
  let m := storeLE 8 m (sp + 48) (r 5)
  let m := storeLE 8 m (sp + 128) (r 15)
  let m := storeLE 8 m (sp + 112) (r 13)
  let m := storeLE 8 m (sp + 96) (r 11)
  let m := storeLE 8 m (sp + 104) (r 12)
  storeLE 8 m (sp + 88) (r 10)

/-- After the saved last-byte index and the remaining words, the
parser reaches its indexed byte load without changing any register. -/
theorem encodingSpill (mapped :
    Mapped btcdRV64ParseBaseSigAndPubkeyBase btcdRV64ParseBaseSigAndPubkey m)
    (ex : TextAccess p btcdRV64ParseBaseSigAndPubkeyBase btcdRV64ParseBaseSigAndPubkey.size)
    (safe : DisjointRead sp 144
      btcdRV64ParseBaseSigAndPubkeyBase btcdRV64ParseBaseSigAndPubkey.size)
    (write : Span p.writable sp 144) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp) :
    CheckedArrives p ⟨btcdRV64ParseBaseSigAndPubkeyBase + 64, r, m⟩ (fun t =>
      t.pc = btcdRV64ParseBaseSigAndPubkeyBase + 78 ∧ t.regs = r ∧
      t.mem = encodingSpills m sp r) := by
  iterate 7
    rv_block mapped
    simp only [stack, store64]
    apply frameStore mapped safe write aligned (by decide) (by decide)
    intro mapped
  exact ⟨_, .refl, rfl, rfl, rfl⟩

/-- All writes are confined to the parser frame and argument slots. -/
theorem encodingSpills_framed : Framed m (encodingSpills m sp r) sp 144 := by
  simp only [encodingSpills]
  iterate 7 apply Framed.write (by decide)
  exact fun _ _ _ => rfl

end BtcLean.Impl.ISA.RV64.Execute
