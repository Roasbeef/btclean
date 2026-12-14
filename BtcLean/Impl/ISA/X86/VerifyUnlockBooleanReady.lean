import BtcLean.Impl.ISA.X86.VerifyUnlockBooleanRequest

/-!
  # The two Boolean placement paths converge at EvalScript +17955

  On a match the saved return address identifies a one-byte
  allocation. A mismatch skips the call. Both routes preserve the
  selected global and comparison byte in the same registers.

  Checked claims:
  * Both branches reach the same header initialization, with
    changes confined to the third slot and the pushed link.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.StackItems (Items withRegion withItems prior)
open Core.SequencePool (reader payload headers)
open StackCopy (DataAllocation)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature key : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
variable {array fresh : Word} {last ctor back call done ripemd fin result ended : State}
  {scratch heap : Memory} {r : Nat → Word} {a : Word} {n : Nat}

variable {checked next start entry w u out req alloc : State} {yes : Bool}

/-- The destination address is the retired digest slot for true,
and a null pointer for false. -/
def booleanPtr (yes : Bool) : Word :=
  if yes then payload 2 else 0

/-- The caller returns from one allocation exactly for true.
The empty-vector branch makes no allocation. -/
def ViaBoolean (yes : Bool) (req alloc : State) : Prop :=
  if yes then
    ∃ s, respond req = some s ∧ GetOp.Resumes live req s ∧ s.regs 0 = payload 2 ∧
      s.pc = coreAMD64EvalScriptBase + 17952 ∧ CheckedTrace permissions s alloc
  else
    alloc = req

/-- The same spare slot and comparison reach the common
placement code with a one-byte or null destination. -/
structure BooleanReady (yes : Bool) (array : Word) (w alloc : State) : Prop where
  /-- The request and any reply are explicitly bound to the reached states. -/
  via : ∃ req, BooleanRequest yes array w req ∧ ViaBoolean yes req alloc
  /-- Control is at the shared initialization sequence. -/
  pc : alloc.pc = coreAMD64EvalScriptBase + 17955
  /-- The interpreter retains its original frame and script registers. -/
  regs : Eval.Live sp (registers 6) alloc.regs
  /-- The thread segment base remains intact. -/
  tls : alloc.fsBase = 0x6000
  /-- The direction flag stays clear. -/
  direction : alloc.directionFlag = false
  /-- RCX selects the target byte or the empty vector. -/
  dest : alloc.regs 1 = booleanPtr yes
  /-- RBX addresses the first unused header. -/
  next : alloc.regs 3 = array + 48
  /-- The Boolean byte survives in R13B. -/
  bit : (alloc.regs 13).truncate 8 = if yes then 1 else 0
  /-- The original Boolean vector remains the source. -/
  src : alloc.regs 14 = Eval.Equal.boolVector yes
  /-- R15 contains exactly the selected allocation size. -/
  size : alloc.regs 15 = if yes then 1 else 0
  /-- Only the third header and return slot may change. -/
  frame : SlotFrame array w.mem alloc.mem
  /-- The linked interpreter remains mapped. -/
  code : Mapped coreAMD64EvalScriptBase coreAMD64EvalScript alloc.mem

private theorem cleared (m : Memory) (array : Word) :
    Scan.Framed m (StackCopy.cleared m (array + 48#64)) (array + 48#64) 24 := by
  unfold StackCopy.cleared
  iterate 3 apply Scan.Framed.write (by decide)
  exact fun _ _ _ => rfl

/-- The empty path bypasses allocation. The match takes the
modeled allocator at its exact link, then executes the return move. -/
theorem BooleanRequest.prepare (h : BooleanRequest yes array w req)
    (chosen : Selected yes array u w) :
    ∃ alloc, BooleanReady yes array w alloc := by
  obtain ⟨seg, next, bp, script, bit, src, width, route⟩ := h.edge
  cases yes
  · obtain ⟨pc, top, dst, mem⟩ := route
    refine ⟨req, ⟨req, h, rfl⟩, pc, ⟨top.trans chosen.regs.1, bp.trans chosen.regs.2.1,
      script.trans chosen.regs.2.2⟩, seg.trans chosen.tls, h.path.direction.trans chosen.direction,
      dst, next, by rw [bit, chosen.bit], src.trans chosen.source, width, ?_, h.code⟩
    intro a n _ slot
    rw [mem]
    exact cleared _ _ _ _ slot
  obtain ⟨pc, _, len, mem⟩ := route
  obtain ⟨_, _, entry⟩ := h.alloc rfl
  have reply := booleanAt pc entry.1 (by rw [← entry.1]; exact entry.2.2.2.2.1) len
  have abi := VerifyWitness.resume_abi live req (payload 2)
  have keep := abi.2.2.2.1
  have before : (VerifyWitness.resume req (payload 2)).pc = coreAMD64EvalScriptBase + 17952 :=
    abi.1.trans entry.2.2.2.2.1
  have ex : UserSpan permissions.executable coreAMD64EvalScriptBase coreAMD64EvalScript.size :=
    executable (by decide) (by decide +kernel)
  obtain ⟨_, alloc, trace, site, state, tls, dst, rsp, same⟩ :=
    Eval.Equal.pickup (s := VerifyWitness.resume req (payload 2)) h.code before ex
  have saved (i) (hi : i ∈ [3, 5, 12, 13, 14, 15]) :=
    (same i hi).trans (keep i hi)
  refine ⟨alloc, ⟨req, h, ⟨_, reply, abi, rfl, before, trace⟩⟩, site,
    ⟨?_, (saved 5 (by decide)).trans (bp.trans chosen.regs.2.1),
      (saved 12 (by decide)).trans (script.trans chosen.regs.2.2)⟩,
    tls.trans (abi.2.2.1.trans (seg.trans chosen.tls)),
    trace.direction.trans (VerifyWitness.resume_direction ..).1, dst,
    (saved 3 (by decide)).trans next, ?_, (saved 14 (by decide)).trans (src.trans chosen.source),
    (saved 15 (by decide)).trans width, ?_, Eval.preserve trace h.code ex⟩
  · rw [rsp, abi.2.1, entry.1]
    rfl
  · rw [saved 13 (by decide), bit, chosen.bit]
  intro a n lo hi
  change alloc.mem = req.mem at state
  rw [state, mem, chosen.regs.1, lo.read_store]
  exact cleared _ _ _ _ hi

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
