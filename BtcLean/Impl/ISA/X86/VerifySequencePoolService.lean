import BtcLean.Impl.ISA.X86.VerifySequencePoolLayout

/-!
  # A deterministic heap and library service for the x86-64 interpreter

  The linked return address distinguishes a reader or interpreter
  temporary, a header array and a payload. The private counter advances
  for each appended payload. The digest replacement reuses the third
  payload slot. The true CHECKSIG vector can reuse that slot after the
  EQUALVERIFY byte has been released. Deletion preserves memory. Bulk copy reads
  the original source range before writing any destination byte.

  Checked claims:
  * The allocation sites and sized delete use the saved SysV link.
  * The payload response preserves every reserved caller byte.
  * The CHECKSIG link accepts exactly a one-byte request.
  * Every permitted resolved memmove copies all requested bytes.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE store64 DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment separate interval)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open GetOp (UserPermit)
open Core.StackItems (Items withItems withRegion)
open Core.SequencePool
open VerifyWitness (sp low resume regs)
open Eval.Payload Eval.Payload.Sequence

set_option maxRecDepth 32768

variable {s t u : State} {keep : Word → Prop} {m out : Memory}
  {buf ptr array link stack base : Word} {n d cap count : Nat} {items : Items}

/-- Number of payload requests completed by this service. -/
def issued (m : Memory) : Nat := (readLE m tag 8).toNat

/-- Allocate the next payload slot and advance the private counter. -/
def give (s : State) (i : Nat) : State :=
  { resume s (payload i) with mem := store64 s.mem tag (word (i + 1)) }

/-- Copy exactly RDX bytes from RSI to RDI and return RDI. -/
def copy (s : State) : State :=
  { resume s (s.regs 7) with
    mem := fun x =>
      if (x - s.regs 7).toNat < (s.regs 2).toNat then
        s.mem (s.regs 6 + (x - s.regs 7)) else s.mem x }

/-- Dispatch only the linked calls and the resolved external transfer. -/
def respond (s : State) : Option State :=
  let link := readLE s.mem (s.regs 4) 8
  if s.pc = coreAMD64OperatorNewBase then
    if link = coreAMD64GetOpBase + 409 ∨ link = coreAMD64EvalScriptBase + 6749 ∨
        link = coreAMD64EvalScriptBase + 2675 then
      some (resume s (reader (s.regs 7).toNat))
    else if link = coreAMD64StackCopyBase + 540 then
      some (resume s (headers ((s.regs 7).toNat / 24)))
    else if link = coreAMD64StackCopyBase + 206 ∨ link = coreAMD64EvalScriptBase + 1824 then
      some (give s (issued s.mem))
    else if (link = coreAMD64EvalScriptBase + 2969 ∧ s.regs 7 = 20) ∨
        (link = coreAMD64EvalScriptBase + 17952 ∧ s.regs 7 = 1) then
      some (resume s (payload 2))
    else if link = coreAMD64EvalScriptBase + 13923 ∧ s.regs 7 = 1 then
      some (resume s (payload 2))
    else none
  else if s.pc = coreAMD64SizedDeleteBase then some (resume s 0)
  else if s.pc = move then some (copy s)
  else none

/-- The reader receives storage at its requested capacity. -/
theorem readAt (pc : s.pc = coreAMD64OperatorNewBase) (top : s.regs 4 = stack)
    (ret : readLE s.mem stack 8 = coreAMD64GetOpBase + 409)
    (arg : s.regs 7 = word n) (bound : n < 2 ^ 31) :
    respond s = some (resume s (reader n)) := by
  simp only [respond, pc, top, ret, arg, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt
    (by omega : n < 2 ^ 64), true_or, ↓reduceIte]

/-- OP_DUP allocates its temporary from the same size classes as
the reader. Its caller must establish freshness independently. -/
theorem duplicateAt (pc : s.pc = coreAMD64OperatorNewBase) (top : s.regs 4 = stack)
    (ret : readLE s.mem stack 8 = coreAMD64EvalScriptBase + 6749)
    (arg : s.regs 7 = word n) (bound : n ≤ 520) :
    respond s = some (resume s (reader n)) := by
  simp only [respond, pc, top, ret, arg, word, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), true_or, or_true, ↓reduceIte]

/-- The 20-byte hash request uses its own link and returns the
corresponding reader slot without touching the item counter. -/
theorem digestAt (pc : s.pc = coreAMD64OperatorNewBase) (top : s.regs 4 = stack)
    (ret : readLE s.mem stack 8 = coreAMD64EvalScriptBase + 2675)
    (arg : s.regs 7 = 20) : respond s = some (resume s (reader 20)) := by
  simp only [respond, pc, top, ret, arg, or_true, ↓reduceIte]
  rfl

/-- The array request size determines the new capacity and address. -/
theorem headerAt (pc : s.pc = coreAMD64OperatorNewBase) (top : s.regs 4 = stack)
    (ret : readLE s.mem stack 8 = coreAMD64StackCopyBase + 540)
    (arg : s.regs 7 = word (24 * count)) (bound : count ≤ 2000) :
    respond s = some (resume s (headers count)) := by
  simp only [respond, pc, top, ret, arg, word, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : 24 * count < 2 ^ 64), Nat.mul_div_cancel_left _ (by decide :
      0 < 24), ↓reduceIte]
  rfl

/-- Both payload allocations use the current private counter. -/
theorem payloadAt (pc : s.pc = coreAMD64OperatorNewBase) (top : s.regs 4 = stack)
    (ret : readLE s.mem stack 8 = link)
    (site : link = coreAMD64StackCopyBase + 206 ∨ link = coreAMD64EvalScriptBase + 1824)
    (current : issued s.mem = d) : respond s = some (give s d) := by
  rcases site with rfl | rfl
  all_goals
    simp only [respond, pc, top, ret, current, ↓reduceIte, true_or, or_true]
    rfl

/-- HASH160 can reuse the third slot after retiring the key copy.
The caller must prove the reached sized delete and freshness before
it installs the result. The payload counter remains unchanged. -/
theorem replacementAt (pc : s.pc = coreAMD64OperatorNewBase)
    (top : s.regs 4 = stack)
    (ret : readLE s.mem stack 8 = coreAMD64EvalScriptBase + 2969) (length : s.regs 7 = 20) :
    respond s = some (resume s (payload 2)) := by
  simp only [respond, pc, top, ret, length, and_self, true_or, ↓reduceIte]
  rfl

/-- The matching EQUALVERIFY path allocates one byte at the
retired digest slot. The caller must establish its freshness. -/
theorem booleanAt (pc : s.pc = coreAMD64OperatorNewBase) (top : s.regs 4 = stack)
    (ret : readLE s.mem stack 8 = coreAMD64EvalScriptBase + 17952) (length : s.regs 7 = 1) :
    respond s = some (resume s (payload 2)) := by
  simp only [respond, pc, top, ret, length, and_self, or_true, ↓reduceIte]
  rfl

/-- CHECKSIG requests the single byte of its true result. The
caller must establish that the comparison has freed this slot. -/
theorem checkSigAt (pc : s.pc = coreAMD64OperatorNewBase) (top : s.regs 4 = stack)
    (ret : readLE s.mem stack 8 = coreAMD64EvalScriptBase + 13923) (length : s.regs 7 = 1) :
    respond s = some (resume s (payload 2)) := by
  simp only [respond, pc, top, ret, length]
  rfl

/-- Every other size at this CHECKSIG link has no allocation response. -/
theorem checkSigAt_wrongSize (pc : s.pc = coreAMD64OperatorNewBase) (top : s.regs 4 = stack)
    (ret : readLE s.mem stack 8 = coreAMD64EvalScriptBase + 13923) (bad : s.regs 7 ≠ 1) :
    respond s = none := by
  simp only [respond, pc, top, ret, bad, and_false]
  rfl

/-- The runtime consumes a sized delete and preserves all memory. -/
theorem deleteAt (pc : s.pc = coreAMD64SizedDeleteBase) :
    respond s = some (resume s 0) := by
  simp only [respond, pc]
  rfl

/-- The private payload counter is separate from all live regions. -/
theorem give_keeps (h : Reserved d keep) (small : d ≤ 1000) (s : State) :
    GetOp.Resumes keep s (give s d) := by
  refine ⟨rfl, rfl, rfl, (VerifyPairExample.resumed keep s _).2.2.2.1, ?_⟩
  intro x hx
  apply ite_eq_right
  intro belongs
  exact h.privateByte small
    (Core.SequencePool.region (pointer := tag) (n := 8) (by decide) belongs).1 hx

/-- Every legal copy request has a response that moves the requested
bytes, preserves the live set and returns through its saved link. -/
theorem library (keep : Word → Prop) : Memmove.Runtime permissions keep move respond := by
  rintro n s ⟨pc, _, _, _, _, _, _, bound, size, _, _, _, free⟩
  have len : (s.regs 2).toNat = n := by
    rw [size, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨copy s, ?_, ⟨rfl, rfl, rfl, (VerifyPairExample.resumed keep s _).2.2.2.1, ?_⟩,
    rfl, ?_⟩
  · simp only [respond, pc]
    rfl
  · intro x hx
    apply ite_eq_right
    rw [len]
    intro lt
    have away := free.2 _ lt
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at away
    exact away hx
  intro i hi
  simp only [copy, len, BitVec.add_comm (s.regs 7), BitVec.add_sub_cancel,
    word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), hi, ↓reduceIte]

end BtcLean.Impl.ISA.X86.Verify.SequencePool
