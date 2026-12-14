import BtcLean.Impl.ISA.X86.EngineWitnessShaEffect

/-!
  # The x86-64 SHA-256 primitive at its reached state

  Checked claims:
  * The exact pc, continuation, input range, scratch and upper
    caller areas satisfy the primitive's access contract.
  * Every modeled response in this state resumes with the selected
    key's SHA-256 digest, regardless of lower stack contents.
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

open BtcLean.Impl.ISA.Scan (Framed)
variable {t u back : State}

/-- The reached primitive entry includes its actual mapping, link and
access permissions, including all three argument slots. -/
def ShaRequest (u : State) : Prop :=
  u.pc = btcdAMD64Sha256Base ∧
    Loaded live old u.mem btcdAMD64Sha256Base btcdAMD64Sha256
      (UserSpan permissions.executable btcdAMD64Sha256Base btcdAMD64Sha256.size) ∧
    u.regs 4 = hashFrame + 160 ∧
    readLE u.mem (u.regs 4) 8 = btcdAMD64Hash160Base + 48 ∧
    UserSpan permissions.readable (u.regs 4) 8 ∧
    UserSpan permissions.readable (u.regs 0) (u.regs 3).toNat ∧
    UserSpan permissions.writable (u.regs 4 + 8) 32 ∧
    UserSpan permissions.writable (u.regs 4 + 40) 24 ∧
    UserSpan permissions.writable 0x7000 (shaScratch (u.regs 4))

/-- A possible response uses the explicit primitive with any permitted
contents of the private stack below the incoming RSP. -/
def ShaReturned (u back : State) : Prop := ∃ scratch, shaReply scratch u = some back

/-- The primitive's permissions follow from the checked entry and
the fixture's user stack. -/
theorem ShaAt.request (run : ShaAt m i sig h signature key u) : ShaRequest u := by
  obtain ⟨⟨_, _, call⟩, data, _, bound, len, input, link, result, _⟩ := run
  refine ⟨call.pc, data.sha, call.top, call.link, link, ?_, result, ?_, ?_⟩
  · rw [len, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact input
  · rw [call.top]
    exact writable (by decide) (by decide)
  · rw [call.top]
    exact writable (by decide) (by decide)

/-- A modeled return restores the caller and fills the result area and
the three argument slots above it. -/
structure ShaAnswer (key : Script.Token) (u back : State) : Prop where
  /-- RBP, the thread state and caller bytes above the spill area survive. -/
  abi : Next.Resumes shaLive u back
  /-- Execution continues from the pushed link. -/
  pc : back.pc = btcdAMD64Hash160Base + 48
  /-- The caller's RSP points at the 32-byte digest. -/
  top : back.regs 4 = hashFrame + 168
  /-- Only the callee stack and the designated caller area may be overwritten. -/
  effect : Framed u.mem back.mem 0x7000 (shaScratch (hashFrame + 160) + 64)
  /-- The spilled pointer, length and capacity are the incoming registers. -/
  spills : SliceAt back.mem (u.regs 4 + 40) (u.regs 0) (u.regs 3) (u.regs 1)
  /-- The caller reads the exact SHA-256 digest of the selected public key. -/
  digest : ∀ j (hj : j < (Sha256.sha256 key.data).length),
    back.mem (back.regs 4 + word j) = (Sha256.sha256 key.data)[j].toBitVec

private theorem returned (s : State) (m : Memory) : (resume s 0xdead m).mem = m := rfl

/-- Every permitted scratch choice gives the same ABI, input spills
and digest at the continuation inside Hash160. -/
theorem ShaAt.answer (run : ShaAt m i sig h signature key u)
    (answer : ShaReturned u back) : ShaAnswer key u back := by
  obtain ⟨scratch, h⟩ := answer
  have ret := Option.some.inj (h.symm.trans (run.accept scratch))
  obtain ⟨_, _, call⟩ := run.1
  have abi := call.abi scratch
  have mem : back.mem = shaEffect scratch u :=
    (congrArg State.mem ret).trans (returned u _)
  rw [← ret] at abi
  refine ⟨abi, abi.1.trans call.link, ?_, ?_, ?_, ?_⟩
  · rw [abi.2.1, call.top, BitVec.add_assoc]
    rfl
  · rw [mem]
    exact call.effect scratch
  · rw [mem]
    exact call.arguments scratch
  · rw [mem, abi.2.1]
    exact run.digest scratch

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
