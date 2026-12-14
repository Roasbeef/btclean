import BtcLean.Impl.ISA.RV64.EngineWitnessShaEffect

/-!
  # The RV64 SHA-256 result on the original public-key bytes

  Checked claims:
  * For any conforming primitive response, each returned byte
    agrees with Lean SHA-256 on the selected public key.
  * The ABI protects the caller's saved return link even though
    the immediately adjacent intervals may both change.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {m : Memory} {u back : State}


open BtcLean.Impl.ISA.Scan (Framed)

/-- A read missing the scratch and the 56 caller bytes is unchanged. -/
theorem ShaReturned.keep (answer : ShaReturned u back) {a : Word} {n : Nat}
    (low : DisjointRead 0x7000 shaScratch a n)
    (out : DisjointRead (u.regs 2 + 8) 56 a n) :
    readLE back.mem a n = readLE u.mem a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have same := answer.abi.2.2.2 _ ⟨low n (by omega), out n (by omega)⟩
    rw [readLE, readLE, ih (fun j hj => low j (by omega)) (fun j hj => out j (by omega)), same]

/-- Only stack bytes from the guard through the last argument spill
can change. The saved link between the two regions is separately protected. -/
theorem ShaReturned.frame (answer : ShaReturned u back) (req : ShaRequest u) :
    Framed u.mem back.mem 0x7000 (shaScratch + 64) := by
  intro a n gap
  apply answer.keep (fun j hj => le_trans (Nat.le_add_right _ 64) (gap j hj))
  rw [req.stack]
  exact gap.storeField (shaScratch + 8) 56 (by omega)

/-- The caller sees all 32 digest bytes in the stack result area,
even for a response that clobbers its volatile argument registers. -/
theorem ShaAt.digest (run : ShaAt m i sig h signature key u)
    (answer : ShaReturned u back)
    (j : Nat) (hj : j < (Sha256.sha256 key.data).length) :
    back.mem (back.regs 2 + 8 + word j) = (Sha256.sha256 key.data)[j].toBitVec := by
  obtain ⟨_, _, _, _, bound, len, _, _, input⟩ := run
  rw [answer.abi.2.1]
  exact (answer.output j (hj.trans_le (Sha256.sha256_length key.data).le)).trans
    (ShaReply.digest len (by omega) input j hj)

/-- The return reached from the SHA-256 call restores its stack and
goroutine register and protects the caller's link and spills. -/
structure ShaAnswer (key : Script.Token) (u back : State) : Prop where
  /-- The primitive satisfies the machine ABI and memory contract. -/
  returned : ShaReturned u back
  /-- The continuation is the first instruction after the SHA call. -/
  pc : back.pc = btcdRV64Hash160Base + 128
  /-- The stack pointer is back at the Hash160 frame. -/
  stack : back.regs 2 = hashBase old + 16
  /-- The goroutine register is preserved. -/
  thread : back.regs 27 = 0x6000
  /-- Only callee scratch and the caller's output and argument words may change. -/
  effect : Framed u.mem back.mem 0x7000 (shaScratch + 64)
  /-- The surrounding link is intact even though it is inside the frame bound. -/
  outer : readLE back.mem (back.regs 2) 8 = btcdRV64OpcodeHash160Base + 94
  /-- The result is the independent SHA-256 computation on this key. -/
  digest : ∀ j (hj : j < (Sha256.sha256 key.data).length),
    back.mem (back.regs 2 + 8 + word j) = (Sha256.sha256 key.data)[j].toBitVec

/-- Every allowed response to this request restores the caller and
supplies the digest of the same second unlocking item. -/
theorem ShaAt.answer (run : ShaAt m i sig h signature key u)
    (answer : ShaReturned u back) : ShaAnswer key u back := by
  obtain ⟨_, _, call⟩ := run.1
  obtain ⟨pc, stack, thread, _⟩ := answer.abi
  refine ⟨answer, pc.trans call.link, stack.trans call.stack, thread.trans call.thread,
    answer.frame run.request, ?_, run.digest answer⟩
  rw [stack]
  apply Eq.trans _ call.outer
  apply answer.keep <;> rw [call.stack] <;> exact separate (by decide) (by decide) (by decide)

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
