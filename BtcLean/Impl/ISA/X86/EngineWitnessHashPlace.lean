import BtcLean.Impl.ISA.X86.EngineWitnessHashStack

/-!
  # Checked x86-64 digest publication

  Checked claims:
  * The handler reads the result pointer from its own frame.
  * The capacity check and the four stores use the reached engine,
    the disabled write barrier and the existing stack.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

open BtcLean.Impl.ISA.RV64.EngineWitness (prior priorSpan)

variable {u t ret : State} {heap : Memory}

/-- The checked return from Hash160 proceeds through the digest copy
and all four stores. The nil-error epilogue is next. -/
structure PlacedHash (ret post : State) : Prop where
  /-- The resumed handler executes the checked blocks to the epilogue. -/
  path : CheckedTrace permissions ret post
  /-- Execution is ready for the nil-error return. -/
  pc : post.pc = btcdAMD64OpcodeHash160Base + 312
  /-- The stack pointer still addresses the same handler frame. -/
  top : post.regs 4 = hashFrame + 296
  /-- The goroutine and segment base are unchanged. -/
  thread : post.regs 14 = 0x6000 ∧ post.fsBase = 0
  /-- Both halves of XMM15 retain the ABI zero value. -/
  zero : post.regs 46 = 0 ∧ post.regs 47 = 0
  /-- No memory changes beyond the result, depth and slot. -/
  memory : post.mem = published ret.mem

/-- The linked handler copies the digest, reads the actual two-entry
header and publishes the allocation in the third slot. -/
theorem AfterHash.place (start : AfterHash m sig signature key u t ret)
    (env : Setup permissions live old m)
    (image : Loaded live old m btcdAMD64OpcodeHash160Base btcdAMD64OpcodeHash160
      (UserSpan permissions.executable btcdAMD64OpcodeHash160Base btcdAMD64OpcodeHash160.size))
    (links : HashLinks ret.mem) : ∃ post, PlacedHash ret post := by
  have data := start.held.data
  have code := image.after data.kept
  have read : UserSpan permissions.readable hashFrame 448 := readable (by decide)
  obtain ⟨_, a, copy, pc, sp, ptr, g, fs, lo, hi, saved⟩ :=
    installHash (r := ret.regs) (f := ret.flags) (fs := ret.fsBase)
      code.1 code.2.1 read digestSpace.2.1 (separate (by decide) (by decide) (by decide))
      start.top start.held.result
  rw [← start.pc] at copy
  have same : Core.Heap.Preserved live old 296 m a.mem := by
    rw [saved]
    intro x n held gap
    have low : RV64.Span (prior 4) x n :=
      held.mono fun _ h => lt_of_lt_of_le h.1 (by decide : 0x4000000 ≤ (window 4).toNat)
    exact (digestRead low _).trans (data.kept x n held gap)
  have flag := env.after same
  have hot := image.after same
  have receiver : readLE a.mem (hashFrame + 440#64) 8 = window 0 := by
    rw [saved, digestRead (priorSpan (by decide))]
    exact links.vm
  obtain ⟨_, b, room, here, top, _, th, tls, low, high, vm, main, depth, result, mem⟩ :=
    hashRoom (r := a.regs) (f := a.flags) (fs := a.fsBase) (d := 2) (slots := 1003)
      hot.1 hot.2.1 read (readable (by decide)) sp receiver
      (by rw [saved]; exact installedHeader data.head) (by decide) (by decide)
  rw [← pc] at room
  have engine : Allocated permissions (prior 0) old (window 0) 440 :=
    allocate (fun _ h => h) (by decide) (by decide)
  have array : Allocated permissions (prior 2) old (window 2) 72 :=
    allocate (fun _ h => h) (by decide) (by decide)
  have write : UserSpan permissions.writable (StackPush.slot (window 2) 2) 24 :=
    array.2.1.field 48 24 (by decide)
  obtain ⟨_, post, path, dest, rsp, _, thread, segment, z, z', done⟩ :=
    hashStore (m := b.mem) (r := b.regs) (f := b.flags) (fs := b.fsBase) (d := 2)
      (by rw [mem]; exact hot.1) hot.2.1 (missesText engine.2.1 hot.2.1)
      (missesText write hot.2.1) engine.2.1 write
      (separate (by decide) (by decide) (by decide)) (separate (by decide) (by decide) (by decide))
      flag.flag (by rw [mem]; exact flag.disabled) vm main depth (result.trans ptr)
  rw [← here] at path
  refine ⟨post, (copy.trans room).trans path, dest, rsp.trans (top.trans sp),
    ⟨thread.trans (th.trans (g.trans start.thread.1)),
      segment.trans (tls.trans (fs.trans start.thread.2))⟩,
    ⟨z.trans (low.trans (lo.trans start.zero.1)), z'.trans (high.trans (hi.trans start.zero.2))⟩,
    ?_⟩
  rw [done, mem, saved]
  rfl

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
