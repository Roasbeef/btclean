import BtcLean.Impl.ISA.X86.ExecuteSerializerDefer

/-!
  # The active release flag and closure pointer

  Checked claims:
  * Both linked stores select the deferred routine before
    reloading the encoder arguments.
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

/-- The local pointer targets the first word of the closure,
and the release flag is set to one. -/
def serializerArmMem (m : Memory) (sp : Word) : Memory :=
  storeLE 1 (storeLE 8 m (sp + 144) (sp + 80)) (sp + 63) 1

/-- The closure and armed flag reach the five reloads. -/
theorem serializerArm
    (mapped : Mapped btcdAMD64TxEncodeBase btcdAMD64TxEncode m)
    (ex : UserSpan p.executable btcdAMD64TxEncodeBase btcdAMD64TxEncode.size)
    (write : UserSpan p.writable sp 160) (top : r 4 = sp) :
    CheckedArrives p ⟨btcdAMD64TxEncodeBase + 246, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64TxEncodeBase + 264 ∧ t.regs = put r 12 (sp + 80) ∧
      t.fsBase = fs ∧ t.mem = serializerArmMem m sp) := by
  have safe := missesText write ex
  x86_block mapped
  simp only [top, zeroAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have set := mapped.afterStore 8 (sp + 80) (safe.storeField 144 8 (by decide))
  x86_block set
  simp only [top, zeroAdd]
  exact ⟨Spend.xSlot write (by decide), by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
