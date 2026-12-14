import BtcLean.Impl.ISA.RV64.ExecuteVerifierCall

/-!
  # The RV64 base parser's spill frame

  Checked claims:
  * The parser saves its return link and all seven argument words.
  * The frame remains bounded through the first output-clear instruction.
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

/-- The parser saves the engine, signature and key above the incoming
link, and its own return link at the base of the new frame. -/
def parserSpills (m : Memory) (sp : Word) (r : Nat → Word) : Memory :=
  let m := storeLE 8 m (sp + 0) (r 1)
  let m := storeLE 8 m (sp + 232) (r 16)
  let m := storeLE 8 m (sp + 224) (r 15)
  let m := storeLE 8 m (sp + 216) (r 14)
  let m := storeLE 8 m (sp + 208) (r 13)
  let m := storeLE 8 m (sp + 200) (r 12)
  let m := storeLE 8 m (sp + 192) (r 11)
  storeLE 8 m (sp + 184) (r 10)

/-- The parser reserves 176 bytes, saves the link and all seven live
argument registers, and addresses its 112-byte initialization. -/
theorem parserEnter (mapped :
    Mapped btcdRV64ParseBaseSigVerifierBase btcdRV64ParseBaseSigVerifier m)
    (ex : TextAccess p btcdRV64ParseBaseSigVerifierBase btcdRV64ParseBaseSigVerifier.size)
    (safe : DisjointRead sp 240 btcdRV64ParseBaseSigVerifierBase btcdRV64ParseBaseSigVerifier.size)
    (write : Span p.writable sp 240) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp + 176) (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (sp + 128).toNat) :
    CheckedArrives p ⟨btcdRV64ParseBaseSigVerifierBase, r, m⟩ (fun t =>
      t.pc = btcdRV64ParseBaseSigVerifierBase + 74 ∧ t.regs 2 = sp ∧
      t.regs 5 = sp + 64 ∧ VerifierArgs r t.regs ∧ t.mem = parserSpills m sp r) := by
  rv_block mapped
  simp only [stack, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨guard, ?_⟩
  rw [ite_eq_left (by exact decide_eq_true room)]
  rv_block mapped
  simp only [stack, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have saved := mapped.afterStore 8 (r 1) (safe.storeField 0 8 (by decide))
  rv_block saved
  simp only [stack, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  rw [store64_twice]
  iterate 7
    rv_block saved
    simp only [BitVec.reduceAdd, store64]
    apply frameStore saved safe write aligned (by decide) (by decide)
    intro saved
  rv_block saved 74
  simp only [BitVec.reduceAdd]
  exact ⟨_, .refl, rfl, BitVec.add_zero _, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

/-- The spills occupy words within the 240-byte writable area. -/
theorem parserSpills_framed : Framed m (parserSpills m sp r) sp 240 := by
  simp only [parserSpills]
  iterate 8 apply Framed.write (by decide)
  exact fun _ _ _ => rfl

end BtcLean.Impl.ISA.RV64.Execute
