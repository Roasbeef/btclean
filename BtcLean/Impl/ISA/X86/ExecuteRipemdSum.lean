import BtcLean.Impl.ISA.X86.ExecuteRipemdInvoke

/-!
  # The x86-64 RIPEMD-160 Sum call

  Checked claims:
  * The caller uses two overlapping vector stores to clear twenty
    bytes ending just below the 104-byte receiver.
  * The next CALL sets a zero length and capacity twenty and pushes
    the Ripemd160 +187 continuation.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp vm fs main ptr len capacity : Word} {d : Nat}

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

/-- The output stores start at offset 44 and end at 64, before the
receiver and the wrapper's saved base pointer. -/
def beforeSum (m : Memory) (sp : Word) : Memory :=
  storeLE 8 (clearPair (clearPair m sp 44) sp 48) sp (btcdAMD64Ripemd160Base + 187)

/-- The two zero stores and the pushed continuation stay strictly
below the address of the receiver. -/
theorem beforeSum_framed (m : Memory) (sp : Word) : Framed m (beforeSum m sp) sp 64 := by
  have eq (x : Memory) (v : Word) : storeLE 8 x sp v = storeLE 8 x (sp + 0#64) v := by
    rw [BitVec.add_zero]
  unfold beforeSum clearPair
  rw [eq]
  iterate 5 apply Framed.write (by decide)
  exact fun _ _ _ => rfl

/-- The call after Write uses the buffered receiver and appends to
the linked caller's own empty 20-byte slice. -/
theorem invokeSum (mapped : Mapped btcdAMD64Ripemd160Base btcdAMD64Ripemd160 m)
    (ex : UserSpan p.executable btcdAMD64Ripemd160Base btcdAMD64Ripemd160.size)
    (write : UserSpan p.writable sp 64)
    (top : r 4 = sp + 8) (lo : r 46 = 0) (hi : r 47 = 0) :
    CheckedArrives p ⟨btcdAMD64Ripemd160Base + 156, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64RipemdSumBase ∧ t.regs 4 = sp ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = 0 ∧ t.regs 47 = 0 ∧
      t.regs 0 = sp + 64 ∧ t.regs 3 = sp + 44 ∧ t.regs 1 = 0 ∧ t.regs 7 = 20 ∧
      t.mem = beforeSum m sp) := by
  have safe := missesText write ex
  x86_block mapped
  simp only [zeroAdd, top, lo, hi, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have a := mapped.afterStore 8 0 (safe.storeField 44 8 (by decide))
  have b := a.afterStore 8 0 (safe.storeField 52 8 (by decide))
  x86_block b
  simp only [zeroAdd, lo, hi, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have c := b.afterStore 8 0 (safe.storeField 48 8 (by decide))
  have d := c.afterStore 8 0 (safe.storeField 56 8 (by decide))
  x86_block d
  simp only [zeroAdd, top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg,
    BitVec.reduceAdd, BitVec.add_zero]
  exact ⟨by simpa using write.field 0 8 (by decide), by dsimp only; decide, _, .refl,
    rfl, rfl, rfl, rfl, rfl, lo, hi, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
