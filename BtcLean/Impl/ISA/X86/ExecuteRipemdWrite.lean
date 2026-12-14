import BtcLean.Impl.ISA.X86.ExecuteRipemdClear

/-!
  # The x86-64 caller initializes the RIPEMD-160 state

  Checked claims:
  * Three linked stores set the five chaining words and the last
    vector store clears both 64-bit counters.
  * The checked CALL pushes Ripemd160 +156 and passes the original
    32-byte input slice alongside the digest pointer.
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

/-- The five IV words, the two counters and the Write return link
are installed after clearing the digest. -/
def ripemdInit (m : Memory) (sp : Word) : Memory :=
  let a := storeLE 4 m (sp + 64) 0x67452301
  let b := storeLE 8 a (sp + 68) 0x98badcfeefcdab89
  let c := storeLE 8 b (sp + 76) 0xc3d2e1f010325476
  storeLE 8 (clearPair c sp 152) sp (btcdAMD64Ripemd160Base + 156)

/-- The wrapper initializes the chaining words and calls the pinned
Write method with the digest and the same input slice. -/
theorem ripemdWrite (mapped : Mapped btcdAMD64Ripemd160Base btcdAMD64Ripemd160 m)
    (ex : UserSpan p.executable btcdAMD64Ripemd160Base btcdAMD64Ripemd160.size)
    (write : UserSpan p.writable sp 216)
    (top : r 4 = sp + 8) (lo : r 46 = 0) (hi : r 47 = 0) (obj : r 2 = sp + 64) :
    CheckedArrives p ⟨btcdAMD64Ripemd160Base + 91, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64RipemdWriteBase ∧ t.regs 4 = sp ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = 0 ∧ t.regs 47 = 0 ∧
      t.regs 0 = sp + 64 ∧ t.regs 3 = r 0 ∧ t.regs 1 = r 3 ∧ t.regs 7 = r 1 ∧
      t.mem = ripemdInit m sp) := by
  have safe := missesText write ex
  x86_block mapped
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have a := mapped.afterStore 4 0x67452301 (safe.storeField 64 4 (by decide))
  x86_block a
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have b := a.afterStore 8 0x98badcfeefcdab89 (safe.storeField 68 8 (by decide))
  x86_block b
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have c := b.afterStore 8 0xc3d2e1f010325476 (safe.storeField 76 8 (by decide))
  x86_block c
  simp only [top, zeroAdd, lo, hi, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have d := c.afterStore 8 0 (safe.storeField 152 8 (by decide))
  have e := d.afterStore 8 0 (safe.storeField 160 8 (by decide))
  x86_block e
  simp only [top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg,
    BitVec.reduceAdd, BitVec.add_zero]
  exact ⟨by simpa using write.field 0 8 (by decide), by dsimp only; decide, _, .refl,
    rfl, rfl, rfl, rfl, rfl, lo, hi, obj, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
