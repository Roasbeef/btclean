import BtcLean.Impl.ISA.X86.ExecuteSerializerBound

/-!
  # The fallback slice header

  Checked claims:
  * The real header stores install the accepted buffer,
    length and allocation bound in the receive destination.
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

/-- The old receive slice becomes the returned slice. -/
def serializerHeader (m : Memory) (sp ptr : Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 m (sp + 120) ptr) (sp + 128) 8) (sp + 136) 8

/-- The pointer and the two checked counts reach consecutive
local words. All registers retain their prior values. -/
theorem serializerSlice
    (mapped : Mapped btcdAMD64TxEncodeBase btcdAMD64TxEncode m)
    (ex : UserSpan p.executable btcdAMD64TxEncodeBase btcdAMD64TxEncode.size)
    (write : UserSpan p.writable sp 160)
    (top : r 4 = sp) (cap : r 11 = 8) :
    CheckedArrives p ⟨btcdAMD64TxEncodeBase + 178, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64TxEncodeBase + 203 ∧ t.regs = r ∧ t.fsBase = fs ∧
      t.mem = serializerHeader m sp (r 2)) := by
  have safe := missesText write ex
  x86_block mapped
  simp only [top, zeroAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have addr := mapped.afterStore 8 (r 2) (safe.storeField 120 8 (by decide))
  x86_block addr
  simp only [top, zeroAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have count := addr.afterStore 8 8 (safe.storeField 128 8 (by decide))
  x86_block count
  simp only [top, zeroAdd, cap]
  exact ⟨Spend.xSlot write (by decide), by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
