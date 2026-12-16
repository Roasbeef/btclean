import BtcLean.Impl.ISA.X86.ExecuteWireLockReturn

/-!
  # Disarming the x86-64 encoder release

  Checked claims:
  * The linked stores preserve both actual nil errors and clear the active flag.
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

/-- The two saved nil words and the cleared flag occupy seventeen bytes. -/
def wireDisarm (m : Memory) (sp : Word) : Memory :=
  storeLE 1 (storeLE 8 (storeLE 8 m (sp + 64) 0) (sp + 72) 0) (sp + 63) 0

/-- The actual successful body return saves nil for both interface
words, disarms the release and leaves the closure untouched. -/
theorem wireDeferClear
    (mapped : Mapped btcdAMD64TxEncodeBase btcdAMD64TxEncode m)
    (ex : UserSpan p.executable btcdAMD64TxEncodeBase btcdAMD64TxEncode.size)
    (write : UserSpan p.writable sp 152)
    (top : r 4 = sp) (nil : r 0 = 0) (obj : r 3 = 0) :
    CheckedArrives p ⟨btcdAMD64TxEncodeBase + 319, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64TxEncodeBase + 334 ∧ t.regs = r ∧ t.fsBase = fs ∧
      t.mem = wireDisarm m sp) := by
  have safe := missesText write ex
  x86_block mapped
  simp only [zeroAdd, top, nil]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have mapped := mapped.afterStore 8 0 (safe.storeField 64 8 (by decide))
  x86_block mapped
  simp only [zeroAdd, top, obj]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have mapped := mapped.afterStore 8 0 (safe.storeField 72 8 (by decide))
  x86_block mapped
  simp only [zeroAdd, top]
  exact ⟨Spend.xSlot write (by decide), by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
