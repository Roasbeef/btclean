import BtcLean.Impl.ISA.X86.EvalPayloadReady

/-!
  # The x86-64 reader buffer delete call

  The alternate stack is null. The destructor reads the initial
  pointer and the capacity pointer of the reader's nonempty vector.
  Its call pushes the address of the canary comparison.

  Checked claims:
  * The checked call passes the original pointer and exact size.
  * The callee receives the saved frame pointer and success bit.
  * The relative call reaches the reader's linked sized delete.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Scan (Framed)
open GetOp (newPC deletePC UserPermit)
open Numeric (LiveExit)

set_option maxRecDepth 65536

variable {live : Word → Prop} {p : Permissions} {m heap out : Memory} {f : Flags}
  {r regs : Nat → Word} {base sp low fs err ret data stop canary buf a : Word}
  {op : UInt8} {tail rest : List UInt8} {token : Script.Token} {n k : Nat}
  {s t u : State} {response : State → Option State}

/-- GetScriptOp and the interpreter target the same sized delete. -/
theorem deleteAddress (base : Word) :
    base + 0x2d4540 = deletePC (base + 0xd3b0) := by
  simp only [deletePC, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

/-- The original reader allocation supplies both sized delete arguments. -/
theorem callDelete (mapped : Mapped base body m) (access : UserSpan p.readable sp 1848)
    (write : UserSpan p.writable (sp - 8) 8)
    (top : r 4 = sp) (bp : r 5 = sp + 1840) (cur : r 13 = 0) (last : r 15 = 0)
    (yes : r 14 = 1) (vec : readLE m (sp + 288#64) 8 = buf)
    (limit : readLE m (sp + 304#64) 8 = buf + word n) (nonnull : buf ≠ 0)
    (target : (base + 0x2d4540).toNat < 2 ^ 47) (ex : UserSpan p.executable base body.size) :
    CheckedArrives p ⟨base + 1344, r, f, m, fs⟩ (fun t =>
      t.pc = deletePC (base + 0xd3b0) ∧ t.fsBase = fs ∧ t.regs 4 = sp - 8 ∧
      t.regs 5 = sp + 1840 ∧ t.regs 14 = 1 ∧ t.regs 7 = buf ∧ t.regs 6 = word n ∧
      t.mem = storeLE 8 m (sp - 8) (base + 1438)) := by
  x86_block mapped
  rw [cur, last, ite_eq_left (by decide)]
  x86_block mapped
  rw [last, ite_eq_left (by decide)]
  x86_block mapped
  simp only [bp, VectorFrame.zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot access (by decide), ?_⟩
  rw [vec, ite_eq_right (by simpa using nonnull)]
  x86_block mapped
  simp only [top, bp, VectorFrame.zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot access (by decide), write, target, _, .refl, deleteAddress base, rfl,
    rfl, bp, yes, rfl, ?_, rfl⟩
  dsimp only
  rw [limit, BitVec.add_comm buf, BitVec.add_sub_cancel]
  rfl

end BtcLean.Impl.ISA.X86.Eval.Payload
