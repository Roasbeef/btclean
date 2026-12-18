import BtcLean.Impl.ISA.X86.VerifyUnlockFlagSpace

/-!
  # The two P2SH backup allocation links

  The first call requests both headers. The repeated second call
  selects a slot by its actual destination cursor, even when both
  payloads have the same size. The original copy runtime still
  handles a transfer through the resolved memmove entry.

  Checked claims:
  * The two allocation sites have fresh, ABI-conforming replies.
  * Every valid request at the resolved copy entry has its usual reply.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Secp256k1
open Eval.Consensus (argument)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {s t u v w first entry middle signed result : State}
  {flags : Script.Flags} {signature key : List UInt8} {m : Memory}
  {array ptr address slot pc link : Word} {ok : Bool}

open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (resume)
open Eval.Numeric (ViaNew)

namespace Backup

/-- A response is defined at the two allocator links and the resolved copy entry. -/
def answer (s : State) : Option State :=
  if s.pc = coreAMD64OperatorNewBase ∧ s.regs 4 = sp + 1864 then
    let link := readLE s.mem (s.regs 4) 8
    if link = coreAMD64VerifyScriptBase + 1302 ∧ s.regs 7 = 48 then
      some (resume s vector)
    else if link = coreAMD64VerifyScriptBase + 1342 ∧
        0 < (s.regs 7).toNat ∧ (s.regs 7).toNat ≤ 520 then
      if s.regs 13 = cursor false then some (resume s (buffer false))
      else if s.regs 13 = cursor true then some (resume s (buffer true)) else none
    else none
  else if s.pc = move then respond s else none

/-- A measured request gets the designated fresh allocation and
resumes at the exact continuation on the original stack. -/
structure Granted (link : Word) (dst : Word) (n : Nat) (s t : State) : Prop where
  /-- The caller supplied a checked argument and readable link. -/
  call : CopyCall permissions coreAMD64VerifyScriptBase sp link (word n) s
  /-- Both access permissions hold on disjoint aligned storage. -/
  fresh : Fresh dst n
  /-- The received state uses the normal allocator ABI. -/
  via : ViaNew permissions (occupied dst) answer coreAMD64OperatorNewBase
    (coreAMD64VerifyScriptBase + link) (sp + 1864) (word n) dst s t
  /-- The reached request receives this very response. -/
  result : answer s = some t
  /-- This instance of the service leaves every byte unchanged. -/
  memory : t.mem = s.mem
  /-- The return follows the active stack word. -/
  pc : t.pc = coreAMD64VerifyScriptBase + link
  /-- The saved caller stack is restored. -/
  rsp : t.regs 4 = sp + 1872
  /-- The current object address is returned. -/
  value : t.regs 0 = dst
  /-- The callee-saved integer registers and FS are preserved. -/
  keep : GetOp.Resumes (occupied dst) s t

private theorem grantAt {link dst : Word} {n : Nat}
    (call : CopyCall permissions coreAMD64VerifyScriptBase sp link (word n) s)
    (fresh : Fresh dst n) (reply : answer s = some (resume s dst)) :
    Granted link dst n s (resume s dst) := by
  have args := call
  obtain ⟨pc, text, ex, stack, _, _, ret, arg⟩ := args
  have abi := VerifyWitness.resume_abi (occupied dst) s dst
  refine ⟨call, fresh, ⟨s, resume s dst, .refl, pc, text, ex, stack,
    by rw [← stack]; exact ret, arg, reply, abi, rfl, .refl⟩,
    reply, rfl, ret, ?_, rfl, abi⟩
  exact abi.2.1.trans (by rw [stack]; rfl)

/-- The checked two-header call returns the disjoint vector base. -/
theorem headers (request : SavedPairRequest t s) : Granted 1302 vector 48 s (resume s vector) := by
  refine grantAt request.call vectorFresh ?_
  obtain ⟨pc, _, _, stack, _, _, ret, arg⟩ := request.call
  have fn : s.pc = coreAMD64OperatorNewBase := pc
  simp only [answer, fn, arg, stack]
  rw [stack] at ret
  erw [ret]
  rfl

/-- Each active cursor selects its own payload slot from the
actual request and the same measured linked call. -/
theorem payload {n : Nat} {second : Bool}
    (call : CopyCall permissions coreAMD64VerifyScriptBase sp 1342 (word n) s)
    (pos : 0 < n) (small : n ≤ 520) (index : s.regs 13 = cursor second) :
    Granted 1342 (buffer second) n s (resume s (buffer second)) := by
  refine grantAt call (bufferFresh second small) ?_
  obtain ⟨pc, _, _, stack, _, _, ret, arg⟩ := call
  have fn : s.pc = coreAMD64OperatorNewBase := pc
  rw [stack] at ret
  simp only [answer, fn, arg, stack, index, word, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), pos, small]
  erw [ret]
  cases second <;> rfl

/-- Requests at the resolved memmove entry receive the unchanged copy contract. -/
theorem transfer (keep : Word → Prop) : Memmove.Runtime permissions keep move answer := by
  intro n s req
  obtain ⟨t, response, post⟩ := library keep n s req
  refine ⟨t, ?_, post⟩
  simp only [answer, req.1, ↓reduceIte]
  exact response

end Backup

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
