import BtcLean.Impl.ISA.RV64.VerifyStackPool
import BtcLean.Impl.ISA.X86.VerifyUnlockFlagCopy

/-!
  # Storage for a saved x86-64 stack of any legal size

  With P2SH the verifier copies the whole stack before the locking script
  runs. The stack may hold 1 to 1,000 items. Both ports use the same region
  of the address space for the copy, one header and one payload slot for
  each index.

  Checked claims:
  * Every header array and every payload lies in fresh, writable storage.
  * The two allocation sites of the copy loop receive exactly these
    addresses. Every answer of the original pool is retained.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.StackBackup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged (backup)
open BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup (cell area regionSize cellIndex
  cell_toNat area_toNat cellIndex_cell)
open VerifyWitness (sp resume)
open Eval.Numeric (ViaNew)
open GetOp (UserPermit)

set_option maxRecDepth 65536

variable {s t : State} {a dst link : Word} {i j n k : Nat}

/-- Everything below this address, and everything above the region, stays. -/
def occupied (dst x : Word) : Prop := x.toNat < dst.toNat ∨ 0x4390000 ≤ x.toNat

/-- Fresh storage supplies both permissions and the allocator's alignment. -/
def Fresh (dst : Word) (n : Nat) : Prop :=
  Heap.Fresh (occupied dst) (UserPermit permissions.readable)
    (UserPermit permissions.writable) 0 0 dst n

private theorem grant (start : 0x4300000 ≤ dst.toNat) (endAt : dst.toNat + n ≤ 0x4390000)
    (align : dst.toNat % 16 = 0) : Fresh dst n := by
  apply Core.SequencePool.space access (by omega) (by omega) align
  intro x lo hi
  unfold occupied
  omega

/-- The header array of a legal stack is fresh. -/
theorem arrayFresh (limit : n ≤ 1000) : Fresh backup (24 * n) :=
  grant (by decide) (by change 0x4300000 + 24 * n ≤ _; omega) (by decide)

/-- The payload slot of each index is fresh. -/
theorem areaFresh (legal : i < 1000) (bound : n ≤ 520) : Fresh (area i) n := by
  have eq := area_toNat legal.le
  apply grant <;> rw [eq] <;> omega

/-- Every header is readable and writable. -/
theorem cellWrite (legal : i < 1000) : UserSpan permissions.writable (cell i) 24 :=
  (arrayFresh (n := 1000) le_rfl).2.1.field (24 * i) 24 (by omega)

/-- The original pool answers first. The two allocation sites of the copy
loop get the array and the payload of the current index. -/
def stackReply (s : State) : Option State :=
  respond s <|>
    if s.pc = coreAMD64OperatorNewBase ∧ s.regs 4 = sp + 1864 then
      if readLE s.mem (sp + 1864) 8 = coreAMD64VerifyScriptBase + 1302 ∧
          1 ≤ (s.regs 7).toNat ∧ (s.regs 7).toNat ≤ 24000 then
        some (resume s backup)
      else if readLE s.mem (sp + 1864) 8 = coreAMD64VerifyScriptBase + 1342 ∧
          cellIndex (s.regs 13) < 1000 ∧ 1 ≤ (s.regs 7).toNat ∧ (s.regs 7).toNat ≤ 520 then
        some (resume s (area (cellIndex (s.regs 13))))
      else none
    else none

/-- Extending the pool retains every answer of the original service. -/
theorem stackReply_kept (answer : respond s = some t) : stackReply s = some t := by
  rw [stackReply, answer]
  rfl

private theorem blank (pc : s.pc = coreAMD64OperatorNewBase) (top : s.regs 4 = sp + 1864)
    (ret : readLE s.mem (sp + 1864) 8 = link)
    (site : link = coreAMD64VerifyScriptBase + 1302 ∨ link = coreAMD64VerifyScriptBase + 1342) :
    respond s = none := by
  rcases site with rfl | rfl <;>
  · simp only [respond, pc, top, ret]
    rfl

/-- The array request of a stack with 1 to 1,000 items gets the region's start. -/
theorem arrayReply (call : CopyCall permissions coreAMD64VerifyScriptBase sp 1302
      (word (24 * n)) s) (pos : 0 < n) (limit : n ≤ 1000) :
    stackReply s = some (resume s backup) := by
  obtain ⟨pc, _, _, top, _, _, ret, arg⟩ := call
  have pc : s.pc = coreAMD64OperatorNewBase := pc
  rw [top] at ret
  have len : (s.regs 7).toNat = 24 * n := by
    rw [arg, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [stackReply, blank pc top ret (.inl rfl), ite_eq_left ⟨pc, top⟩, len,
    ite_eq_left ⟨ret, by omega, by omega⟩]
  rfl

/-- The payload request for a nonempty item gets the storage of its index. -/
theorem payloadReply (call : CopyCall permissions coreAMD64VerifyScriptBase sp 1342 (word n) s)
    (slot : s.regs 13 = cell i) (legal : i < 1000) (pos : 0 < n) (size : n ≤ 520) :
    stackReply s = some (resume s (area i)) := by
  obtain ⟨pc, _, _, top, _, _, ret, arg⟩ := call
  have pc : s.pc = coreAMD64OperatorNewBase := pc
  rw [top] at ret
  have len : (s.regs 7).toNat = n := by
    rw [arg, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [stackReply, blank pc top ret (.inr rfl), ite_eq_left ⟨pc, top⟩, len, slot,
    cellIndex_cell legal.le, ret, ite_eq_right (fun h => (by decide :
      coreAMD64VerifyScriptBase + 1342 ≠ coreAMD64VerifyScriptBase + 1302) h.1),
    ite_eq_left ⟨rfl, legal, pos, size⟩]
  rfl

/-- The same resolved memmove contract holds at the copy sites. -/
theorem transfer (keep : Word → Prop) : Memmove.Runtime permissions keep move stackReply := by
  intro n s req
  obtain ⟨t, reply, back⟩ := library keep n s req
  exact ⟨t, stackReply_kept reply, back⟩

/-- A measured request gets the designated fresh allocation and resumes at
the continuation on the original stack. -/
structure Granted (link dst : Word) (n : Nat) (s t : State) : Prop where
  /-- The caller supplied a checked argument and a readable link. -/
  call : CopyCall permissions coreAMD64VerifyScriptBase sp link (word n) s
  /-- Both permissions hold on separate aligned storage. -/
  fresh : Fresh dst n
  /-- The received state uses the normal allocator ABI. -/
  via : ViaNew permissions (occupied dst) stackReply coreAMD64OperatorNewBase
    (coreAMD64VerifyScriptBase + link) (sp + 1864) (word n) dst s t
  /-- This instance of the service leaves every byte unchanged. -/
  memory : t.mem = s.mem
  /-- The return follows the active stack word. -/
  pc : t.pc = coreAMD64VerifyScriptBase + link
  /-- The caller's stack pointer is restored. -/
  rsp : t.regs 4 = sp + 1872
  /-- The current object address is returned. -/
  value : t.regs 0 = dst
  /-- The callee-saved integer registers and FS are preserved. -/
  keep : GetOp.Resumes (occupied dst) s t

private theorem granted (call : CopyCall permissions coreAMD64VerifyScriptBase sp link (word n) s)
    (fresh : Fresh dst n) (reply : stackReply s = some (resume s dst)) :
    Granted link dst n s (resume s dst) := by
  have args := call
  obtain ⟨pc, text, ex, stack, _, _, ret, arg⟩ := args
  have abi := VerifyWitness.resume_abi (occupied dst) s dst
  refine ⟨call, fresh, ⟨s, resume s dst, .refl, pc, text, ex, stack,
    by rw [← stack]; exact ret, arg, reply, abi, rfl, .refl⟩, rfl, ret, ?_, rfl, abi⟩
  exact abi.2.1.trans (by rw [stack]; rfl)

/-- The checked array call returns the start of the region. -/
theorem array (call : CopyCall permissions coreAMD64VerifyScriptBase sp 1302 (word (24 * n)) s)
    (pos : 0 < n) (limit : n ≤ 1000) : Granted 1302 backup (24 * n) s (resume s backup) :=
  granted call (arrayFresh limit) (arrayReply call pos limit)

/-- The checked payload call returns the slot of the current index. -/
theorem payload (call : CopyCall permissions coreAMD64VerifyScriptBase sp 1342 (word n) s)
    (slot : s.regs 13 = cell i) (legal : i < 1000) (pos : 0 < n) (size : n ≤ 520) :
    Granted 1342 (area i) n s (resume s (area i)) :=
  granted call (areaFresh legal size) (payloadReply call slot legal pos size)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.StackBackup
