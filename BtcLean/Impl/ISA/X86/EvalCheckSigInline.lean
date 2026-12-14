import BtcLean.Impl.ISA.X86.EvalCheckSigLoad

/-!
  # Core's inline x86-64 scriptCode buffer

  The 25 bytes fit the 28-byte CScript inline storage. The checked
  constructor therefore takes the short branch without malloc. The
  unaligned second store overlaps the first by four bytes.

  Checked claims:
  * The measured script length selects the inline path at +784.
  * The local vector begins at frame offset 48 and has length 25.
-/

namespace BtcLean.Impl.ISA.X86.Eval.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs data array checker err slot guard : Word} {s t : State}

/-- The direct-mode byte storage and its size after the short branch. -/
def inlineMemory (m : Memory) (sp : Word) : Memory :=
  let a := storeLE 4 m (sp + 44) 0
  let b := storeLE 8 (storeLE 8 a (sp + 48) 0) (sp + 56) 0
  let c := storeLE 4 b (sp + 76) 0
  let d := storeLE 8 (storeLE 8 c (sp + 60) 0) (sp + 68) 0
  storeLE 4 d (sp + 76) 25

private theorem length_eq (a : Word) : a + 25 - a = 25 :=
  by rw [BitVec.add_comm, BitVec.add_sub_cancel]

/-- Measuring the two actual script pointers produces a 25-byte
inline object. The next block sets up the copy loop. -/
theorem inlineCode (code : Mapped base coreAMD64EvalCheckSig m)
    (ex : UserSpan p.executable base coreAMD64EvalCheckSig.size)
    (rsp : r 4 = sp) (write : UserSpan p.writable sp 184)
    (aligned : (sp + 48).toNat % 16 = 0) (legacy : r 3 = 0)
    (first : r 2 = data) (last : r 1 = data + 25) :
    CheckedArrives p ⟨base + 352, r, f, m, fs⟩ (fun t =>
      t.pc = base + 469 ∧ t.fsBase = fs ∧ t.mem = inlineMemory m sp ∧
      t.regs 4 = sp ∧ t.regs 5 = r 5 ∧ t.regs 12 = r 12 ∧ t.regs 13 = r 13 ∧
      t.regs 14 = r 14 ∧ t.regs 15 = r 15 ∧ t.regs 3 = 0 ∧
      t.regs 6 = data ∧ t.regs 1 = data + 25 ∧ t.regs 0 = sp + 48) := by
  have safe := Payload.textAway write ex
  x86_block code
  simp only [zeroAdd, rsp, legacy, first, last]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have a := code.afterStore 4 0 (safe.storeField 44 4 (by decide))
  x86_block a
  simp only [zeroAdd, rsp, aligned, length_eq, true_and]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have b := (a.afterStore 8 0 (safe.storeField 48 8 (by decide))).afterStore 8 0
    (safe.storeField 56 8 (by decide))
  x86_block b
  simp only [zeroAdd, rsp]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have c := b.afterStore 4 0 (safe.storeField 76 4 (by decide))
  x86_block c
  simp only [zeroAdd, rsp, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have d := (c.afterStore 8 0 (safe.storeField 60 8 (by decide))).afterStore 8 0
    (safe.storeField 68 8 (by decide))
  x86_block d
  x86_block d
  simp only [zeroAdd, rsp]
  x86_block d
  simp only [zeroAdd, rsp]
  exact ⟨Spend.xSlot write (by decide), (ex.2 469 (by decide +kernel)).1, _, .refl,
    rfl, rfl, rfl, rsp, rfl, rfl, rfl, rfl, rfl, legacy, rfl, last, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.CheckSig
