import BtcLean.Impl.ISA.RV64.EngineWitnessFindView

/-!
  # The first scan cursor in RV64 findAndDelete

  Checked claims:
  * The checked post-allocation instructions reload the original
    capacity and set both cursors, length and deletion bit to zero.
  * The scan starts with an empty output in separate storage.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {i : Nat} {sig h : List UInt8} {signature key : Script.Token}
  {body : TxBody} {input : TxIn} {method : UInt8}
  {m heap : Memory} {a s t u v w out : State}

variable {y b d z r x j k l : State} {bytes : List UInt8}
variable {sp buf : Word} {n : Nat} {scratch : Memory}

variable {f g c e : State} {idx len : Nat}

/-- The loop tracks the input cursor, previous cut, retained bytes
and whether any signature has been removed. -/
structure FindAt (h bytes : List UInt8) (idx cut : Nat) (output : List UInt8)
    (changed : Bool) (s : State) : Prop where
  /-- The guard, code, saved headers and both original operands are available. -/
  view : FindView h bytes s.mem
  /-- The next operation is to reload the input capacity. -/
  pc : s.pc = btcdRV64FindAndDeleteBase + 122
  /-- The caller's current stack and goroutine are unchanged. -/
  caller : s.regs 2 = findSP ∧ s.regs 27 = 0x6000
  /-- Two input offsets, output capacity, length, deletion bit and pointer are live. -/
  args : s.regs 5 = word idx ∧ s.regs 6 = word cut ∧ s.regs 7 = 25 ∧
    s.regs 8 = word output.length ∧ s.regs 9 = (if changed then 1 else 0) ∧
    s.regs 10 = deletionPtr
  /-- All candidate positions are opcode starts or the final cursor. -/
  cursor : idx ∈ [0, 1, 2, 23, 24, 25]
  /-- At most the bytes before the previous cut have been emitted. -/
  room : output.length ≤ cut ∧ cut ≤ idx
  /-- Every emitted byte occupies its own position in the supplied buffer. -/
  stored : ∀ i (hi : i < output.length), s.mem (deletionPtr + word i) = output[i].toBitVec

/-- The service returns to the actual initialization instructions.
The first iteration starts at offset zero without altering memory. -/
theorem FindAllocation.start (grant : FindAllocation scratch g u)
    (ask : FindRequest f g) (view : FindView h bytes u.mem) :
    ∃ s, CheckedTrace permissions u s ∧ s.mem = u.mem ∧ FindAt h bytes 0 0 [] false s := by
  have pc : u.pc = btcdRV64FindAndDeleteBase + 84 := grant.caller.1.trans ask.call.link
  have top := grant.caller.2.1.trans ask.call.stack
  have thread := grant.caller.2.2.1.trans ask.call.thread
  have code := view.code 4 rfl
  have run : CheckedArrives permissions
      ⟨btcdRV64FindAndDeleteBase + 84, u.regs, u.mem⟩ (fun s =>
      s.mem = u.mem ∧ FindAt h bytes 0 0 [] false s) := by
    have mapped := code.1
    have ex := code.2.1
    rv_block mapped
    rw [top, view.slots.2.2.2.1]
    refine ⟨⟨by decide, readable (by decide)⟩, ?_⟩
    exact ⟨_, .refl, rfl, view, rfl, ⟨top, thread⟩, ⟨rfl, rfl, rfl, rfl, rfl, grant.ptr⟩,
      by simp, ⟨by decide, by decide⟩, by simp⟩
  rw [← pc] at run
  exact run

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
