import BtcLean.Impl.ISA.RV64.EvalDupCopy

/-!
  # Temporary storage for the top inherited RV64 item

  The main stack has no spare room. Its last occupied slot can
  follow earlier items. The original array and payloads remain
  live until insertion.

  Checked claims:
  * The linked allocation and setup protect all live data outside
    the temporary and prepare a fresh buffer of the right size.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Dup

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Payload.Spare (Held)

set_option maxRecDepth 65536

variable {p : Permissions} {base sp array slot buf ptr : Word}
  {r regs : Nat → Word} {m : Memory} {n : Nat}

open BtcLean.Impl.ISA.Tokenizer (Keeps)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages

variable {live : Word → Prop} {response : State → Option State}
  {bias fn finish limit : Word} {s t u : State} {bytes : List UInt8}

/-- The interpreter, its frame, the full stack and
the original payload are accessible at the OP_DUP handler. -/
structure Temporary (p : Permissions) (live : Word → Prop) (base : Word)
    (r : Nat → Word) (m : Memory) (slot buf : Word) (bytes : List UInt8)
    (array : Word := slot) : Prop where
  /-- The original interpreter image is loaded. -/
  image : Text.Mapped base coreRV64EvalScript m
  /-- The linked handler and both continuations are executable. -/
  exec : TextAccess p base coreRV64EvalScript.size
  /-- The runtime keeps the interpreter image intact. -/
  code : Span live base coreRV64EvalScript.size
  /-- The allocation entry is loaded at the same bias. -/
  alloc : Text.Mapped (base + 0x20f6be) coreRV64OperatorNew m
  /-- The allocation entry is executable. -/
  entry : TextAccess p (base + 0x20f6be) coreRV64OperatorNew.size
  /-- Runtime calls keep the interpreter frame intact. -/
  frame : Span live (r 2) 1744
  /-- The temporary fields can be written. -/
  write : Span p.writable (r 2) 1744
  /-- The caller meets the ABI alignment. -/
  aligned : (r 2).toNat % 16 = 0
  /-- The outer stack survives runtime calls. -/
  obj : Span live (r 9) 24
  /-- All stack pointers are readable. -/
  stack : Span p.readable (r 9) 24
  /-- The stack header is aligned. -/
  sa : (r 9).toNat % 8 = 0
  /-- Header writes in the frame cannot touch the stack object. -/
  outside : DisjointRead (r 2) 1744 (r 9) 24
  /-- The last occupied slot finishes at the allocation limit. -/
  header : Output.Header m (r 9) array (slot + 24) (slot + 24)
  /-- The end of the stack differs from its beginning. -/
  occupied : slot + 24 ≠ array
  /-- The slot remains live while making the temporary copy. -/
  protect : Span live slot 24
  /-- The top slot is readable. -/
  access : Span p.readable slot 24
  /-- The slot has aligned fields. -/
  wa : slot.toNat % 8 = 0
  /-- Writes in the frame avoid the original slot. -/
  separate : DisjointRead (r 2) 1744 slot 24
  /-- The top item owns all the source bytes. -/
  item : Output.Holds m slot buf (buf + word bytes.length) bytes
  /-- The source stays live. -/
  source : Span live buf bytes.length
  /-- The source bytes are readable. -/
  read : Span p.readable buf bytes.length
  /-- The temporary header cannot overlap the copied bytes. -/
  gap : DisjointRead (r 2) 1744 buf bytes.length

/-- Only the allocator reached by this trace must return a fresh
buffer, preserving all live bytes and callee-saved registers. -/
def Allocate (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base sp : Word) (n : Nat) (s : State) : Prop :=
  ∀ call, CheckedTrace p s call → call.pc = base + 0x20f6be →
    Text.Mapped call.pc coreRV64OperatorNew call.mem →
    TextAccess p call.pc coreRV64OperatorNew.size →
    call.regs 2 = sp → sp.toNat % 16 = 0 → call.regs 1 = base + 4672 →
    call.regs 10 = word n →
    ∃ t, response call = some t ∧ GetOp.Resumes live call t ∧
      Heap.Fresh live p.readable p.writable 0 0 (t.regs 10) n

/-- From handler entry the linked code allocates the temporary and
installs its header. All other live reads agree with handler entry. -/
theorem Temporary.allocate (env : Temporary p live base r m slot buf bytes array)
    (pos : 0 < bytes.length) (bound : bytes.length ≤ 520)
    (runtime : Allocate p live response base (r 2) bytes.length ⟨base + 4600, r, m⟩) :
    ∃ ptr t, Numeric.ViaNew p live response (base + 0x20f6be) (base + 4672) (r 2)
        (word bytes.length) ptr ⟨base + 4600, r, m⟩ t ∧
      Heap.Fresh live p.readable p.writable 0 0 ptr bytes.length ∧
      t.pc = base + 4688 ∧ Held r t.regs ∧ t.regs 8 = slot ∧ t.regs 15 = ptr ∧
      Heap.Preserved live (r 2 + 648) 24 m t.mem ∧
      Output.Header t.mem (r 2 + 648) ptr ptr (ptr + word bytes.length) := by
  have align : (r 2).toNat % 8 = 0 := by have := env.aligned; omega
  obtain ⟨call, path, pc, link, len, held, atSlot, size, mem⟩ :=
    request env.image env.exec env.write align env.stack env.sa env.header.1
      env.header.2.1 env.occupied env.access env.wa env.item.1.1 env.item.1.2.1 pos bound
  have image : Text.Mapped call.pc coreRV64OperatorNew call.mem := by
    rw [pc]
    exact path.mapped env.alloc env.entry.2
  have exec : TextAccess p call.pc coreRV64OperatorNew.size := pc.symm ▸ env.entry
  have top := held 2 (by decide)
  obtain ⟨back, reply, resume, fresh⟩ :=
    runtime call path pc image exec top env.aligned link len
  have keep : Heap.Preserved live (r 2 + 648) 24 m back.mem := by
    apply Heap.Preserved.respond _ resume.2.2
    rw [mem]
    exact Heap.of_framed (StackCopy.clearHeader_frame _ _)
  have mapped := resume.2.2.mapped env.code (path.mapped env.image env.exec.2)
  obtain ⟨t, more, site, held', cursor, dest, same⟩ :=
    install mapped env.exec env.write align (held.resume resume)
      ((resume.2.1 _ (by decide)).trans atSlot) ((resume.2.1 _ (by decide)).trans size) rfl
  rw [← resume.1.trans link] at more
  refine ⟨_, t, ⟨call, back, path, pc, image, exec, top, link, len, reply, resume, rfl, more⟩,
    fresh, site, held', cursor, dest, ?_, ?_⟩
  · rw [same]
    exact keep.trans (Heap.of_framed (prepare_frame _ _ _ _))
  rw [same]
  exact prepare_header ..

end BtcLean.Impl.ISA.RV64.Eval.Dup
