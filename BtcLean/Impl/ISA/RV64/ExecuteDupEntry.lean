import BtcLean.Impl.ISA.StackImages
import BtcLean.Impl.ISA.RV64.ExecuteNipSlot

/-!
  # The RV64 DupN frame for OP_DUP

  The callee saves the stack receiver and the signed repeat count
  in the caller's argument area. The loop has a separate counter.

  Checked claims:
  * The guard admits the checked frame and the first iteration for one copy.
  * The writes leave the enclosing dispatcher link and every external read intact.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word}
  {old sp vm pair script cap main alt ra g data : Word} {s t : State}
  {live protect : Word → Prop} {respond : State → Option State}
  {bytes rest : List UInt8} {i n d pos ordinal count : Nat} {token next : Script.Token}
  {capacity len sigCap index value : Word} {step u w : State}

/-- The callee link, two arguments and first loop counter are saved
at their linked widths. The caller's link is at offset 136. -/
def dupSpills (m : Memory) (sp ra receiver : Word) : Memory :=
  storeLE 4 (storeLE 4 (storeLE 8 (storeLE 8 m (sp + 0) ra)
    (sp + 144) receiver) (sp + 152) 1) (sp + 84) 1

/-- The DupN prologue and counter spill stay within 156 bytes. -/
theorem dupSpills_framed (m : Memory) (sp ra receiver : Word) :
    Framed m (dupSpills m sp ra receiver) sp 156 := by
  unfold dupSpills
  iterate 4 apply Framed.write (by decide)
  exact fun _ _ _ => rfl

/-- Only the callee's own link changes at the two frame bases. -/
theorem dupSpills_links (m : Memory) (sp ra receiver : Word) :
    readLE (dupSpills m sp ra receiver) sp 8 = ra ∧
    readLE (dupSpills m sp ra receiver) (sp + 136) 8 = readLE m (sp + 136) 8 := by
  suffices readLE (dupSpills m sp ra receiver) (sp + 0) 8 = ra ∧
      readLE (dupSpills m sp ra receiver) (sp + 136) 8 = readLE m (sp + 136) 8 by
    simpa using this
  simp (disch := decide) only [dupSpills, DisjointRead.read_field, Scan.read_eight]
  trivial

/-- DupN with one requested item takes the non-growing stack guard,
saves its link and spills the receiver and both counters. -/
theorem dupEntry (mapped : Mapped btcdRV64DupNBase btcdRV64DupN m)
    (ex : TextAccess p btcdRV64DupNBase btcdRV64DupN.size)
    (safe : DisjointRead sp 156 btcdRV64DupNBase btcdRV64DupN.size)
    (write : Span p.writable sp 156) (align : sp.toNat % 8 = 0)
    (stack : r 2 = sp + 136) (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (sp + 128).toNat) (one : r 11 = 1) :
    CheckedArrives p ⟨btcdRV64DupNBase, r, m⟩ (fun t =>
      t.pc = btcdRV64DupNBase + 126 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.regs 10 = r 10 ∧ t.regs 11 = 1 ∧ t.regs 5 = 1 ∧
      t.mem = dupSpills m sp (r 1) (r 10)) := by
  rv_block mapped
  refine ⟨guard, ?_⟩
  simp only [stack, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  rw [ite_eq_left (by exact decide_eq_true room)]
  rv_block mapped
  simp only [stack, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd, store64]
  refine ⟨Spend.rvSlot write align (by decide) (by decide) (by decide), ?_⟩
  have image := mapped.afterStore 8 (r 1) (safe.storeField 0 8 (by decide))
  rv_block image
  simp only [stack, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.rvSlot write align (by decide) (by decide) (by decide), ?_⟩
  rw [store64_twice]
  rv_block image
  rw [one, ite_eq_right (by decide)]
  rv_block image
  simp only [BitVec.reduceAdd, store64]
  refine ⟨Spend.rvSlot write align (by decide) (by decide) (by decide), ?_⟩
  have saved := image.afterStore 8 (r 10) (safe.storeField 144 8 (by decide))
  rv_block saved
  simp only [one, BitVec.reduceAdd]
  refine ⟨Spend.rvSlot write align (by decide) (by decide) (by decide), ?_⟩
  have args := saved.afterStore 4 1 (safe.storeField 152 4 (by decide))
  rv_block args
  rv_block args
  rw [one, ite_eq_right (by decide)]
  rv_block args
  simp only [one, BitVec.reduceAdd]
  refine ⟨Spend.rvSlot write align (by decide) (by decide) (by decide), ?_⟩
  exact ⟨_, .refl, rfl, BitVec.add_zero _, rfl, rfl, one, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
