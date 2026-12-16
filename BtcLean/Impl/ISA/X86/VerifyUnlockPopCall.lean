import BtcLean.Impl.ISA.X86.VerifyUnlockBooleanBranch
import BtcLean.Impl.ISA.X86.EvalEqualPopStack

/-!
  # The matched EQUALVERIFY path reaches Core's popstack helper

  The actual low-byte test controls the branch. Both the target and
  the heap vector come from the concrete verifier state.

  Checked claims:
  * `BooleanResult.invokePop` enters the linked helper with its live vector.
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

open BtcLean.Impl.Btcd.RiscV (storeLE)
open Eval.Equal (matchCode match_eq)
variable {t pop : State}

/-- A checked call from the EQUALVERIFY test with the actual caller link. -/
structure BooleanPop (t pop : State) : Prop where
  /-- The branch and the caller execute up to the helper. -/
  trace : CheckedTrace permissions t pop
  /-- Control reaches the standalone helper. -/
  pc : pop.pc = coreAMD64PopStackBase
  /-- The pinned helper remains mapped at entry. -/
  code : Mapped coreAMD64PopStackBase coreAMD64PopStack pop.mem
  /-- The ABI slot contains the actual caller link. -/
  entry : LibraryEntry pop (coreAMD64EvalScriptBase + 12725)
  /-- The guard segment base survives. -/
  tls : pop.fsBase = 0x6000
  /-- The caller frame pointer survives. -/
  bp : pop.regs 5 = sp + 1840
  /-- The locking script remains in R12. -/
  script : pop.regs 12 = registers 6
  /-- The main vector is cached in RBX. -/
  saved : pop.regs 3 = sp + 1984#64
  /-- The helper's argument is the main vector. -/
  arg : pop.regs 7 = sp + 1984#64
  /-- The link push is the only memory update. -/
  mem : pop.mem = storeLE 8 t.mem (sp - 8) (coreAMD64EvalScriptBase + 12725)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- A matching key hash takes the linked call with both the stack
argument and the saved register pointing at the main vector. -/
theorem BooleanResult.invokePop
    (h : BooleanResult hash signature key array ptr address v u t)
    (handler : EqualAt hash array items next entry v) (size : hash.length = 20)
    (same : Hash160.hash160 key = hash) : ∃ pop, BooleanPop t pop := by
  obtain ⟨b, path, pc, regs, mem, tls⟩ := h.choose
  rw [ite_eq_left same] at pc
  obtain ⟨_, result⟩ := h.via
  obtain ⟨_, _, ready⟩ := result.start.via
  obtain ⟨source, image, _, main⟩ := handler.loaded size h.reads
  have ex : UserSpan permissions.executable coreAMD64EvalScriptBase coreAMD64EvalScript.size :=
    executable (by decide) (by decide +kernel)
  have code := region_mapped (Eval.preserve path image ex) 12710 37
  have run := region_span ex (by decide +kernel : 12710 + 37 ≤ coreAMD64EvalScript.size)
  rw [← match_eq] at code run
  have call := Eval.Equal.popCall (f := b.flags) (fs := b.fsBase) (r := b.regs)
    (sp := sp) (stack := sp + 1984#64) code rfl run (by rw [regs]; exact result.regs.1)
    (by rw [regs]; exact result.regs.2.1)
    (by rw [mem]; exact main) (readable (by decide)) (writable (by decide) (by decide))
  rw [show coreAMD64EvalScriptBase + 12710#64 + 0 = b.pc from pc.symm] at call
  obtain ⟨pop, edge, site, thread, top, bp, script, held, arg, heap⟩ := call.2
  have trace : CheckedTrace permissions t pop := path.trans edge
  rw [mem] at heap
  rw [regs] at script
  have link : readLE pop.mem (sp - 8) 8 = coreAMD64EvalScriptBase + 12725 := by
    rw [heap, Scan.read_eight]
  have df := trace.direction.trans (result.trace.direction.trans ready.direction)
  exact ⟨pop, trace, site, Eval.preserve trace (source.globals size).2
    (executable (by decide) (by decide +kernel)), libraryEntry top df link (by decide),
    thread.trans (tls.trans result.tls), bp, script.trans result.regs.2.2, held, arg, heap⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
