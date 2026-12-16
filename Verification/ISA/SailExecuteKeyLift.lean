import SailExecuteKeyDup

/-!
  # Preserving reached constructor states under wider permissions

  The general btcd client model allows a wider set of reads than
  ordinary RAM. A constructor checked in ordinary RAM can therefore
  serve a later checked caller with no change to the service replies.

  Checked claims:
  * A single step preserves its fetched instruction and actual successor.
  * All four allocations, descriptors, frame fields and the checked
    constructor return survive enlargement of the permission sets.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open EngineWitness (permissions)
open PushFixture (ram ordinary)
open NewEngine (Returned ViaObject ViaStack Allocated)

set_option maxRecDepth 65536

variable {p q : Permissions} {protect : Word → Prop} {reply : State → Option State}
  {m heap : Memory} {r : Nat → Word} {s t : State}
  {sp g link typ ptr vm pair main alt script len cap : Word}
  {desc : Array (BitVec 8)} {n : Nat}

/-- Every ordinary RAM access of this client already has permission
in the original checked engine. -/
theorem within : ram.Within permissions := by
  refine ⟨fun _ h => h, ?_, fun _ h => h⟩
  rintro _ (low | high)
  · exact low.trans_le (by decide)
  exact high.2

/-- A fetched instruction with permission to execute and access data
still performs the same step under a wider permission policy. -/
theorem liftStep (sub : p.Within q) (step : CheckedStep p s t) : CheckedStep q s t := by
  obtain ⟨even, op, size, fetched, span, allowed, actual⟩ := step
  exact ⟨even, op, size, fetched, span.mono sub.1, allowed.mono sub, actual⟩

private theorem alloc (sub : p.Within q) (h : Allocated p protect sp ptr n) :
    Allocated q protect sp ptr n :=
  ⟨⟨h.1.1, h.1.2.1.mono sub.2.1, h.1.2.2⟩, h.2.1.mono sub.2.2, h.2.2⟩

private theorem objectPath (sub : p.Within q)
    (via : ViaObject p protect reply sp g link typ desc n ptr s t) :
    ViaObject q protect reply sp g link typ desc n ptr s t := by
  obtain ⟨call, back, run, ⟨pc, ra, top, thread, arg, image, ex, data, read, size⟩,
    result, resume, out, storage, tail⟩ := via
  exact ⟨call, back, run.mono sub, ⟨pc, ra, top, thread, arg, image,
    ⟨ex.1, ex.2.mono sub.1⟩, data, read.mono sub.2.1, size⟩,
    result, resume, out, alloc sub storage, tail.mono sub⟩

private theorem stackPath (sub : p.Within q)
    (via : ViaStack p protect reply sp g link n ptr s t) :
    ViaStack q protect reply sp g link n ptr s t := by
  obtain ⟨call, back, run, ⟨pc, ra, top, thread, arg, length, size, image,
    ex, data, read, bound⟩, result, resume, out, storage, tail⟩ := via
  exact ⟨call, back, run.mono sub, ⟨pc, ra, top, thread, arg, length, size, image,
    ⟨ex.1, ex.2.mono sub.1⟩, data, read.mono sub.2.1, bound⟩,
    result, resume, out, alloc sub storage, tail.mono sub⟩

/-- A checked constructor return under narrower permissions supplies
the same checked states, allocations and frame under wider permissions. -/
theorem liftReturn (sub : p.Within q)
    (h : Returned p protect reply sp vm pair main alt r m script len cap s) :
    Returned q protect reply sp vm pair main alt r m script len cap s := by
  obtain ⟨before, ⟨u, v, ⟨w, first, second⟩, third, fourth⟩, ret, last, pc, top, thread,
    val, valid, ok, err, slots, backup, data⟩ := h
  exact ⟨before, ⟨u, v, ⟨w, objectPath sub first, objectPath sub second⟩,
    stackPath sub third, stackPath sub fourth⟩, ret, liftStep sub last, pc, top, thread,
    val, valid, ok, err, alloc sub slots, alloc sub backup,
    alloc sub data.engine, alloc sub data.array, data.bytes, data.unlocking, data.locking,
    data.pairSlot, data.vmSlot, data.saved, data.kept⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.within
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.liftStep
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.liftReturn

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
