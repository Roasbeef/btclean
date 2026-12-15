import BtcLean.Impl.ISA.X86.EvalSignatureResize
import BtcLean.Impl.ISA.X86.EvalInsertRoom

/-!
  # The first signature allocation request

  A request above 28 bytes and an old direct size below four select
  malloc. The helper preserves the original header length in R12D
  and the new capacity in EBP while it calls the allocator.

  Checked claims:
  * The direct path saves the TLS guard and calls the linked malloc
    stub with the measured capacity and the return link at +128.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Signature

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs data array atByte script guard : Word} {s t : State} {n h : Nat}

/-- A large requested capacity on a direct vector calls malloc
with that exact capacity after saving the old count and the guard. -/
theorem resizeCall
    (code : Mapped coreAMD64PrevectorChangeBase coreAMD64PrevectorChange m)
    (ex : UserSpan p.executable coreAMD64PrevectorChangeBase coreAMD64PrevectorChange.size)
    (top : r 4 = sp) (write : UserSpan p.writable sp 40)
    (link : UserSpan p.writable (sp - 8) 8)
    (dst : r 7 = script) (cap : r 6 = word n)
    (large : 28 < n) (limit : n ≤ 784) (small : h ≤ 3)
    (size : readLE m (script + 28) 4 = word h)
    (access : UserSpan p.readable (script + 28) 4)
    (tls : UserSpan p.readable (fs + 40) 8) :
    CheckedArrives p ⟨coreAMD64PrevectorChangeBase + 15, r, f, m, fs⟩ (fun t =>
      t.pc = coreAMD64MallocPLTBase ∧ t.fsBase = fs ∧
      t.mem = storeLE 8 (storeLE 8 m (sp + 8) (readLE m (fs + 40) 8))
        (sp - 8) (coreAMD64PrevectorChangeBase + 128) ∧
      t.regs 4 = sp - 8 ∧ t.regs 3 = r 3 ∧ t.regs 5 = word n ∧
      t.regs 7 = word n ∧ t.regs 12 = word h ∧ t.regs 13 = r 13 ∧
      t.regs 14 = r 14 ∧ t.regs 15 = r 15) := by
  have zx := (Spend.signatureWord limit).1
  have old := (Spend.signatureWord (Nat.le_trans small (by decide))).1
  x86_block code
  simp only [zeroAdd, dst, top]
  rw [size]
  refine ⟨access, tls, Spend.xSlot write (by decide), ?_⟩
  have held := code.afterStore 8 (readLE m (fs + 40) 8)
    ((Payload.textAway write ex).storeField 8 8 (by decide))
  x86_block held
  rw [cap, Barrier.above, ite_eq_left (by simp [word]; omega)]
  x86_block held
  simp only [old, cap, zx]
  rw [ite_eq_left (by simp [word]; omega)]
  x86_block held
  simp only [top]
  exact ⟨link, by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl⟩


/-- The linked PLT entry reads the actual relocated malloc slot
and transfers all state except the PC to its resolved destination. -/
theorem mallocArrives {fn : Word}
    (mapped : Mapped coreAMD64MallocPLTBase coreAMD64MallocPLT m)
    (ex : UserSpan p.executable coreAMD64MallocPLTBase coreAMD64MallocPLT.size)
    (slot : UserSpan p.readable coreAMD64MallocSlot 8)
    (value : readLE m coreAMD64MallocSlot 8 = fn)
    (valid : fn.toNat < 2 ^ 47) :
    CheckedTrace p ⟨coreAMD64MallocPLTBase, r, f, m, fs⟩ ⟨fn, r, f, m, fs⟩ := by
  suffices CheckedArrives p ⟨coreAMD64MallocPLTBase + 0, r, f, m, fs⟩
      (fun t => t = ⟨fn, r, f, m, fs⟩) by
    obtain ⟨_, _, path, rfl⟩ := this
    exact path
  x86_block mapped
  change readLE m (coreAMD64MallocPLTBase + 0xf654a8#64) 8 = fn at value
  simp only [BitVec.reduceAdd, value]
  exact ⟨slot, valid, _, .refl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.Signature
