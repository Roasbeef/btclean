import BtcLean.Impl.ISA.X86.VerifyUnlockEncodingImage

/-!
  # Relating the released pointer to the earlier allocation

  The canonical push length determines whether the builder
  obtained a reservation. The caller still reads the pointer and
  capacity from its actual local object on the indirect branch.

  Checked claims:
  * The physical count at +552 selects the branch at 28 encoded bytes.
  * The indirect pointer and capacity match the very same allocation.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open Eval.Encoding
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {m : Memory} {ptr address array : Word}
  {v u entry s t z stub back done out : State}

open Eval.InlineInsert

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
variable {y x : State} {n : Nat} {link slot src dst : Word}

open Core.SequencePool (signatureBuffer)
variable {buffer : Word} {last first middle after : State}

variable {heap heap' : Memory} {r : Nat → Word} {cursor : Word} {bytes : List UInt8}

variable {frag : List UInt8} {h deleted : Nat} {data : Word}

variable {i : Nat}

/-- The indirect case of the original builder contains the checked
malloc call and reply for the full capacity of this signature. -/
def Reserved (array ptr address : Word) (signature key : List UInt8) (m : Memory) : Prop :=
  ∃ start atPLT returned, ResizeEntry signature start atPLT ∧
    Allocated array ptr address signature key atPLT returned ∧
    readLE m pushObject 8 = returned.regs 0 ∧
    readLE m (pushObject + 8) 4 = atPLT.regs 7

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Above the direct limit the buffer pointer and saved capacity
survive the scan and match the real prior allocator response. -/
theorem AtFindReturn.reserved
    (h : AtFindReturn hash signature key ptr address array buffer v u last s t done out)
    (limit : signature.length ≤ 520) (large : 27 < signature.length) :
    Reserved array ptr address signature key out.mem := by
  obtain ⟨_, _, _, built⟩ := h.scan.start.1
  have info := (built.objects limit).data
  rw [ite_eq_right (not_le.mpr ((Spend.signatureGrowth limit).2 large))] at info
  obtain ⟨_, _, _, _, _, _, _, _, _, _, short | indirect⟩ := built.path
  · exact False.elim ((not_le.mpr large) short.1)
  obtain ⟨_, _, cap, _, ⟨_, _, _, _, request, reply, _⟩, _⟩ := indirect
  refine ⟨_, _, _, request, reply, ?_, ?_⟩
  · rw [h.writes _ _ (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide)), info.2, reply.pointer]
  rw [h.writes _ _ (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide)), cap, request.request.count]

/-- The same measured count in the signature object sends a 1–27
byte signature to the common test and a longer one to free. -/
theorem AtFindReturn.branch
    (h : AtFindReturn hash signature key ptr address array buffer v u last s t done out)
    (size : hash.length = 20) (limit : signature.length ≤ 520) :
    ∃ first, CheckedTrace permissions out first ∧
      first.pc = coreAMD64EvalCheckSigBase + (if signature.length ≤ 27 then 563 else 832) ∧
      first.mem = out.mem ∧ first.fsBase = out.fsBase ∧ first.regs = out.regs := by
  obtain ⟨_, _, _, built⟩ := h.scan.start.1
  have input := built.objects limit
  let n := (Script.pushEncoding signature).length
  have small : physicalCount n ≤ 784 := by
    have := input.size.2
    unfold physicalCount n
    split <;> omega
  have test : (physicalCount n ≤ 28) = (signature.length ≤ 27) := by
    have : 28 < n ↔ 27 < signature.length := Spend.signatureGrowth limit
    unfold physicalCount
    apply propext
    split <;> omega
  have count : readLE out.mem (helperSP + 108) 4 = word (physicalCount n) := by
    rw [h.writes _ _ (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))]
    exact input.count
  obtain ⟨_, first, steps, pc, tls, mem, kept⟩ :=
    temporary (f := out.flags) (fs := out.fsBase) (h.source.checkSigCode size)
      (executable (by decide) (by decide +kernel)) h.result.frame.1 count (readable (by decide))
      small
  rw [← h.result.pc] at steps
  simp only [test] at pc
  exact ⟨first, steps, pc, mem, tls, kept⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
