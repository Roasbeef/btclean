import BtcLean.Impl.ISA.X86.ExecuteShaResult

/-!
  # The x86-64 transfer from SHA-256 to RIPEMD-160

  Checked claims:
  * Hash160 loads two vectors from the SHA-256 result and
    stores both in its RIPEMD-160 argument area.
  * The linked CALL pushes Hash160 +87 and supplies the second
    routine with a slice of exactly 32 bytes.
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

/-- The two vector copies and the pushed continuation are the
only memory changes before entering scriptcrypto.Ripemd160. -/
def ripemdStores (m : Memory) (sp : Word) : Memory :=
  let a := storeLE 8 m (sp + 228#64) (readLE m (sp + 168#64) 8)
  let b := storeLE 8 a (sp + 236#64) (readLE m (sp + 176#64) 8)
  let c := storeLE 8 b (sp + 244#64) (readLE m (sp + 184#64) 8)
  let d := storeLE 8 c (sp + 252#64) (readLE m (sp + 192#64) 8)
  storeLE 8 d (sp + 160#64) (btcdAMD64Hash160Base + 87)

/-- The continuation reads the actual SHA-256 return, sets both
length and capacity to 32 and calls the linked RIPEMD-160 routine. -/
theorem invokeRipemd (mapped : Mapped btcdAMD64Hash160Base btcdAMD64Hash160 m)
    (ex : UserSpan p.executable btcdAMD64Hash160Base btcdAMD64Hash160.size)
    (read : UserSpan p.readable sp 448) (write : UserSpan p.writable sp 448)
    (top : r 4 = sp + 168) :
    CheckedArrives p ⟨btcdAMD64Hash160Base + 48, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64Ripemd160Base ∧ t.regs 4 = sp + 160 ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = sp + 228 ∧ t.regs 3 = 32 ∧ t.regs 1 = 32 ∧
      t.mem = ripemdStores m sp) := by
  have safe := missesText write ex
  x86_block mapped
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot read (by decide), Spend.xSlot write (by decide), ?_⟩
  have a := mapped.afterStore 8 (readLE m (sp + 168#64) 8) (safe.storeField 228 8 (by decide))
  have b := a.afterStore 8 (readLE m (sp + 176#64) 8) (safe.storeField 236 8 (by decide))
  x86_block b
  simp (disch := decide) only [zeroAdd, BitVec.reduceAdd, DisjointRead.read_field]
  refine ⟨Spend.xSlot read (by decide), Spend.xSlot write (by decide), ?_⟩
  have c := b.afterStore 8 (readLE m (sp + 184#64) 8) (safe.storeField 244 8 (by decide))
  have d := c.afterStore 8 (readLE m (sp + 192#64) 8) (safe.storeField 252 8 (by decide))
  x86_block d
  simp only [top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_, _, .refl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  dsimp only
  decide

end BtcLean.Impl.ISA.X86.Execute
