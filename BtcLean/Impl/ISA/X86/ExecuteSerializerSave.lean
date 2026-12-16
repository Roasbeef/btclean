import BtcLean.Impl.ISA.X86.ExecuteSerializerStart

/-!
  # The linked serializer saves its arguments

  Checked claims:
  * The five stores leave the body, table, receiver, protocol
    and encoding selector above the caller's return address.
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

/-- The encoder saves the protocol and selector as adjacent
four-byte values, and the remaining arguments as words. -/
def serializerArguments (m : Memory) (sp tx table obj : Word) : Memory :=
  let m₁ := storeLE 8 m (sp + 168) tx
  let m₂ := storeLE 4 (storeLE 4 m₁ (sp + 192) 0) (sp + 196) 1
  storeLE 8 (storeLE 8 m₂ (sp + 184) obj) (sp + 176) table

/-- The actual base-mode arguments reach the five spills
without changing the caller's registers. -/
theorem serializerSave
    (mapped : Mapped btcdAMD64TxEncodeBase btcdAMD64TxEncode m)
    (ex : UserSpan p.executable btcdAMD64TxEncodeBase btcdAMD64TxEncode.size)
    (write : UserSpan p.writable sp 200)
    (top : r 4 = sp) (proto : r 7 = 0) (mode : r 6 = 1) :
    CheckedArrives p ⟨btcdAMD64TxEncodeBase + 36, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64TxEncodeBase + 74 ∧ t.regs = r ∧ t.fsBase = fs ∧
      t.mem = serializerArguments m sp (r 0) (r 3) (r 1)) := by
  have safe := missesText write ex
  x86_block mapped
  simp only [top, zeroAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have tx := mapped.afterStore 8 (r 0) (safe.storeField 168 8 (by decide))
  x86_block tx
  simp only [top, zeroAdd, proto]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have tx₁ := tx.afterStore 4 0 (safe.storeField 192 4 (by decide))
  x86_block tx₁
  simp only [top, zeroAdd, mode]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have tx₂ := tx₁.afterStore 4 1 (safe.storeField 196 4 (by decide))
  x86_block tx₂
  simp only [top, zeroAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have tx₃ := tx₂.afterStore 8 (r 1) (safe.storeField 184 8 (by decide))
  x86_block tx₃
  simp only [top, zeroAdd]
  exact ⟨Spend.xSlot write (by decide), by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
