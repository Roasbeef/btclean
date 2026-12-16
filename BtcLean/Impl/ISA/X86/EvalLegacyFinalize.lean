import BtcLean.Impl.ISA.X86.EvalLegacyTrailer

/-!
  # The first x86-64 Finalize invocation

    The destination comes from SignatureHash's saved result pointer.
  Two unaligned vector stores clear that same buffer before binding
  its address to both the call and the reset continuation.

  Checked claims:
  * The cleared region is exactly 32 bytes at the caller's saved pointer.
  * The first invocation reaches Finalize with its receiver and destination.
-/

namespace BtcLean.Impl.ISA.X86.Eval.LegacyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs : Word} {s t : State}

/-- The four stores that clear the result before the first finalization. -/
def clearDigest (m : Memory) (dst : Word) : Memory :=
  let a := storeLE 8 m dst 0
  let b := storeLE 8 a (dst + 8) 0
  let c := storeLE 8 b (dst + 16) 0
  storeLE 8 c (dst + 24) 0

/-- Only writes to the 32-byte result can change any read. -/
theorem clearDigest_frame (m : Memory) (dst : Word) :
    Scan.Framed m (clearDigest m dst) dst 32 := by
  intro a k gap
  have first : DisjointRead dst 8 a k := by simpa using gap.storeField 0 8 (by decide)
  dsimp only [clearDigest]
  erw [(gap.storeField 24 8 (by decide)).read_store,
    (gap.storeField 16 8 (by decide)).read_store,
    (gap.storeField 8 8 (by decide)).read_store, first.read_store]

/-- The shared call shape records the destination in RBX, the writer
in R13 and the actual receiver passed in RDI. -/
def DigestCall (m : Memory) (sp fs : Word) (r : Nat → Word)
    (target link obj buf : Word) (t : State) : Prop :=
  t.pc = target ∧ t.fsBase = fs ∧ t.mem = storeLE 8 m (sp - 8) link ∧
    t.regs 4 = sp - 8 ∧ t.regs 3 = buf ∧ t.regs 13 = r 13 ∧ t.regs 7 = obj

/-- The saved result pointer supplies both vector stores and RSI at the
first Finalize call. RBX retains that pointer across the call. -/
theorem finalizeFirst {dst : Word} (code : Mapped base coreAMD64SignatureHash m)
    (ex : UserSpan p.executable base coreAMD64SignatureHash.size)
    (top : r 4 = sp) (out : readLE m (sp + 48) 8 = dst)
    (read : UserSpan p.readable (sp + 48) 8) (write : UserSpan p.writable dst 32)
    (link : UserSpan p.writable (sp - 8) 8) (user : (base + 98672).toNat < 2 ^ 47) :
    CheckedArrives p ⟨base + 1045, r, f, m, fs⟩ (fun t =>
      DigestCall (clearDigest m dst) sp fs r (base + 98672) (base + 1072) (r 13) dst t ∧
      t.regs 6 = dst) := by
  have first : UserSpan p.writable dst 16 := by simpa using write.field 0 16 (by decide)
  have safe := Payload.textAway write ex
  have low : DisjointRead dst 8 base coreAMD64SignatureHash.size :=
    fun j hj => (by decide : 8 ≤ 32).trans (safe j hj)
  x86_block code
  simp only [top, out, zeroAdd, addZero]
  refine ⟨read, first, ?_⟩
  have a := (code.afterStore 8 0 low).afterStore 8 0 (safe.storeField 8 8 (by decide))
  x86_block a
  simp only [zeroAdd, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have b := (a.afterStore 8 0 (safe.storeField 16 8 (by decide))).afterStore 8 0
    (safe.storeField 24 8 (by decide))
  x86_block b
  simp only [top, BitVec.reduceAdd]
  exact ⟨link, user, _, .refl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.LegacyHash
