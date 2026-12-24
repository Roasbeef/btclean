import BtcLean.Impl.ISA.RV64.VerifyKeyHashGrowthAllocation

/-!
  # The complete RV64 capacity call to malloc

  The old count is still inline and the new capacity is at least
  43 bytes. The stack saves and the original object survive allocation.

  Checked claims:
  * The real allocation reply returns non-null, disjoint storage.
  * The only writes up to that response are the seven private saves.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {n width : Nat}
  {ptr address array : Word} {script hash signature key : List UInt8}
  {s t u v w x y z b : State}

open Core.SequencePool (signatureBuffer)

variable {keep : Word → Prop} {total : Nat}

/-- The concrete nested call and its allocator reply end immediately
before the null check with the full original header still inline. -/
structure AfterMalloc (keep : Word → Prop) (width cap : Nat) (s t : State) : Prop where
  /-- The call executes the prologue and the malloc stub, then returns fresh storage. -/
  path : ∃ call, CheckedTrace permissions s call ∧ MallocPath keep cap call t
  /-- The response resumes at the malloc continuation. -/
  pc : t.pc = coreRV64PrevectorChangeBase + 112
  /-- The allocator supplied the fresh buffer and preserved both counts. -/
  args : t.regs 10 = signatureBuffer ∧ t.regs 9 = word cap ∧ t.regs 18 = word width
  /-- The frame, object, guard and unspilled registers survive. -/
  regs : GrowthLive s.regs t.regs
  /-- The seven saves are the only writes so far. -/
  mem : t.mem = growthSave s.mem s.regs

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- One checked call, stub and allocator response preserve all the
linked bytes required by the subsequent header copy. -/
theorem AfterMalloc.image {cap : Nat} (h : AfterMalloc keep width cap s t)
    (image : ScriptImage script s.mem) : ScriptImage script t.mem := by
  obtain ⟨_, path, _, stub, _, _, _, _, _, _, _, _, mem, _⟩ := h.path
  rw [mem]
  exact (image.trace path).trace stub

/-- A large signature reaches the real malloc continuation with an
allocation sized from the actual total and disjoint from the caller. -/
theorem GrowthArgs.allocate (h : GrowthArgs r ptr n width total s)
    (image : ScriptImage script s.mem) (size : script.length ≤ 10000)
    (count : readLE s.mem (pushObject + 28) 4 = word width)
    (guard : readLE s.mem 0x6028 8 = 0xc0ffee)
    (few : width ≤ 3) (large : 28 < total) (limit : total ≤ 523)
    (fresh : Core.Heap.Fresh keep permissions.readable permissions.writable 0 0
      signatureBuffer (Spend.signatureCapacity total)) :
    ∃ t, AfterMalloc keep width (Spend.signatureCapacity total) s t := by
  obtain ⟨lo, hi, _⟩ := Spend.signatureCapacity_bounds large limit
  have code := image.mapped size (imageIndex coreRV64PrevectorChangeBase) rfl (by decide)
  have ex := executable .prevectorChange (by decide)
  obtain ⟨pc, _, obj, cap, _, _, regs⟩ := h
  have slot : readLE s.mem 0xd04a98 8 = 0x6028 := image.field size rfl (by decide)
  obtain ⟨u, start, site, held, capacity, threshold, len, mem⟩ :=
    saveGrowth code ex regs.1.1 obj cap lo hi count few slot guard
  rw [← pc] at start
  obtain ⟨call, path, args⟩ :=
    callMalloc (start.mapped code ex.2) ex held capacity threshold len few hi
  rw [← site] at path
  have whole : CheckedTrace permissions s call := start.trans path
  obtain ⟨t, response, link, buf, room, old, liveAt, heap⟩ :=
    args.invoke (image.trace whole) size lo hi fresh
  exact ⟨t, ⟨call, whole, response⟩, link, ⟨buf, room, old⟩, liveAt, heap.trans mem⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
