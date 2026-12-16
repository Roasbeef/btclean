import BtcLean.Impl.ISA.X86.ExecuteSerializerSlice

/-!
  # The linked deferred buffer release

  Checked claims:
  * The encoder loads the channel again and records the linked
    deferred routine, current handle and actual buffer slice.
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

/-- The closure contains the linked entry point, the channel and
the captured slice, in the order written by the encoder. -/
def serializerDeferMem (m : Memory) (sp ptr ch : Word) : Memory :=
  let m₁ := storeLE 8 m (sp + 80) btcdAMD64TxEncodeDeferBase
  let m₂ := storeLE 8 m₁ (sp + 88) ch
  let m₃ := storeLE 8 (storeLE 8 m₂ (sp + 104) 8) (sp + 112) 8
  storeLE 8 m₃ (sp + 96) ptr

/-- The linked capture still names the same buffer and the channel
fetched by the second actual global load. -/
theorem serializerDefer
    (mapped : Mapped btcdAMD64TxEncodeBase btcdAMD64TxEncode m)
    (ex : UserSpan p.executable btcdAMD64TxEncodeBase btcdAMD64TxEncode.size)
    (write : UserSpan p.writable sp 160)
    (read : UserSpan p.readable btcdAMD64BinarySerializer 8)
    (top : r 4 = sp) (cap : r 11 = 8) :
    CheckedArrives p ⟨btcdAMD64TxEncodeBase + 203, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64TxEncodeBase + 246 ∧ t.fsBase = fs ∧
      t.regs = put (put r 12 (readLE m btcdAMD64BinarySerializer 8)) 13
        btcdAMD64TxEncodeDeferBase ∧
      t.mem = serializerDeferMem m sp (r 2) (readLE m btcdAMD64BinarySerializer 8)) := by
  have safe := missesText write ex
  x86_block mapped
  simp only [top, zeroAdd]
  refine ⟨read, Spend.xSlot write (by decide), ?_⟩
  have method := mapped.afterStore 8 btcdAMD64TxEncodeDeferBase (safe.storeField 80 8 (by decide))
  x86_block method
  simp only [top, zeroAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have channel := method.afterStore 8 (readLE m btcdAMD64BinarySerializer 8)
    (safe.storeField 88 8 (by decide))
  x86_block channel
  simp only [top, zeroAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have size := channel.afterStore 8 8 (safe.storeField 104 8 (by decide))
  x86_block size
  simp only [top, zeroAdd, cap]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have bound := size.afterStore 8 8 (safe.storeField 112 8 (by decide))
  x86_block bound
  simp only [top, zeroAdd]
  exact ⟨Spend.xSlot write (by decide), by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
