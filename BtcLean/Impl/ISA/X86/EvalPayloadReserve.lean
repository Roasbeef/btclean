import BtcLean.Impl.ISA.X86.EvalPayloadAppend

/-!
  # The x86-64 allocation request after a full stack

  The first insertion creates a full singleton stack. The second
  insertion grows it to two slots. The same count calculation holds
  for any full stack up to the interpreter's depth limit.

  Checked claims:
  * The linked allocator receives twice the old allocation size.
  * The second push requests 48 bytes with the previous item intact.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Scan (Framed)
open GetOp (newPC deletePC UserPermit)
open Numeric (LiveExit)

set_option maxRecDepth 4096

variable {live : Word → Prop} {p : Permissions} {m heap out : Memory} {f : Flags}
  {r regs : Nat → Word} {base sp low fs err ret data stop canary buf a : Word}
  {op : UInt8} {tail rest : List UInt8} {token : Script.Token} {n k : Nat}
  {s t u : State} {response : State → Option State}

variable {ptr bias fn fresh : Word} {bytes : List UInt8}

open StackCopy (DataAllocation withHeader)
open Numeric (pushLink pushLink_read)


variable {next : UInt8} {cursor old dest : Word} {cap : Nat}
  {loop invoke : State} {suffix : List UInt8}

open StackCopy (PendingAt)

/-- At operator new, the helper has saved the previous iterators,
source, requested capacity, caller registers and guard. The only
possible changes are in its private frame below the caller link. -/
def GrowthRequest (p : Permissions) (base sp fs canary beginPtr : Word) (n : Nat)
    (regs : Nat → Word) (m : Memory) (s : State) : Prop :=
  s.pc = base + 0x33d460 ∧ Mapped s.pc coreAMD64OperatorNew s.mem ∧
  UserSpan p.executable s.pc coreAMD64OperatorNew.size ∧ s.regs 4 = sp ∧ sp.toNat % 16 = 8 ∧
  readLE s.mem sp 8 = base + 540 ∧ s.regs 7 = word (48 * n) ∧ s.fsBase = fs ∧
  PendingAt beginPtr n regs s.regs ∧ readLE s.mem (sp + 16#64) 8 = regs 2 ∧
  readLE s.mem (sp + 24#64) 8 = word (2 * n) ∧ Framed m s.mem sp 112 ∧
  StackCopy.Saved s.mem sp canary regs

/-- Entering the helper at the exact end of a full nonempty stack
reaches the mapped allocator with room for twice the old depth. -/
theorem requestGrowth {beginPtr : Word}
    (env : Eval.Copy.Resources p live m base sp low (r 7) fs canary)
    (stack : r 4 = low + 128#64) (pos : 0 < n) (bound : n ≤ 1000)
    (header : Output.Header m (r 7) beginPtr
      (beginPtr + word (24 * n)) (beginPtr + word (24 * n)))
    (it : r 6 = beginPtr + word (24 * n)) :
    ∃ s, CheckedTrace p ⟨base + -0x677e6, r, f, m, fs⟩ s ∧
      GrowthRequest p (base + -0x677e6) (low + 16) fs canary beginPtr n r m s := by
  obtain ⟨_, valid, value, guardSafe, _⟩ := env.key
  obtain ⟨_, vec, _, sep⟩ := env.output
  have stackAt : r 4 = low + 16 + 112 := by rw [stack, BitVec.add_assoc]; rfl
  have write : UserSpan p.writable (low + 16) 112 :=
    by simpa using env.write.field 0 112 (by decide)
  obtain ⟨_, ⟨pc, rs, flags, mem, thread⟩, entry, dest, segment, init, frame, saved, ptr⟩ :=
    StackCopy.startFull (f := f) bound env.code.mapped env.code.apart write stackAt vec
      (sep.storeField 16 112 (by decide)) header it valid
      (guardSafe.storeField 16 112 (by decide)) value env.exec
  dsimp only at dest segment init frame saved ptr
  subst pc thread
  have target := (env.entry.2 0 (by decide +kernel)).1
  rw [BitVec.add_zero] at target
  obtain ⟨_, s, call, site, tls, rsp, size, link, across, offset, count, scratch, localSaves⟩ :=
    StackCopy.requestFull (f := flags) (fs := fs) pos bound
      (preserve entry env.code.mapped env.exec) env.code.apart
      (by simpa using env.read.field 0 112 (by decide)) write init saved ptr target env.exec
  have path := entry.trans call
  refine ⟨s, path, site, ?_, ?_, rsp, env.aligned, link, size, tls, across, offset, count,
    fun a j h => (scratch a j h).trans (frame a j h), localSaves⟩
  · rw [site]
    exact preserve path env.alloc.mapped env.entry
  · rw [site]
    exact env.entry

/-- The linked second insertion asks for exactly 48 bytes. Up to this
request no runtime step is needed and the copy helper leaves both
arguments, the caller frame and the caller link intact. -/
theorem AtAppend.request
    (state : AtAppend p live base sp low fs err canary ret data stop cursor dest fresh ptr
      k cap r bytes token m u)
    (call : AppendCall base sp low fs (r 7) (r 6) (fresh + 24) heap u)
    (safe : DisjointRead sp 1848 (fs + 40) 8)
    (reader : DataAllocation live p old bytes.length)
    (alloc : StackMove.Allocation (withBuffer live old bytes.length) p fresh)
    (storage : DataAllocation (withHeader (withBuffer live old bytes.length) fresh)
      p ptr bytes.length)
    (fits : token.data.length ≤ cap) :
    ∃ s, CheckedTrace p u s ∧
      GrowthRequest p (base + 1094 + -0x677e6) (low + 16) fs canary fresh 1 u.regs u.mem s ∧
      s.regs 7 = 48 ∧ readLE s.mem (u.regs 4) 8 = base + 1094 + 1017 ∧
      LoopFrame p live r m low sp fs err ret stop fresh ptr bytes s.mem ∧
      readLE s.mem (sp + 184#64) 8 = cursor + word token.byteSize ∧
      Output.Holds s.mem (u.regs 2) dest (dest + word cap) token.data := by
  obtain ⟨pc, regs, flags, mem, thread⟩ := u
  obtain ⟨env, _, _, frame, link, nextAt, header, buffer, vec⟩ := state
  obtain ⟨site, tls, top, _, _, dst, pos, src, _⟩ := call
  dsimp only at env frame link nextAt header vec site tls top dst pos src
  subst pc thread
  have resources := env.copy
  rw [← dst] at resources
  rw [pos] at header
  obtain ⟨s, path, req⟩ :=
    requestGrowth (n := 1) (f := flags) resources top (by decide) (by decide) header pos
  obtain ⟨_, _, _, _, _, _, size, _, _, _, _, kept, _⟩ := id req
  have before : ReadKeeps (withStack live fresh ptr bytes.length) low sp mem s.mem :=
    fun a j _ gap _ _ _ => kept a j (Output.narrow gap (by decide))
  have current := frame.after env safe reader alloc storage before
  have parent := (above env.copy.depth).storeField 16 112 (by decide)
  refine ⟨s, path, req, size, ?_, current, ?_, ?_, ?_⟩
  · dsimp only
    rw [top] at link ⊢
    have gap := StackCopy.link_apart (low + 16)
    rw [BitVec.add_assoc] at gap
    exact (kept _ _ gap).trans link
  · exact (kept _ _ (parent.field 184 8 (by decide))).trans nextAt
  · apply vec.1.after
    intro i hi
    rw [src]
    exact kept _ _ ((parent.field 288 24 (by decide)).field i 8 hi)
  intro i hi
  have more : Span (withStack live fresh ptr bytes.length) (low + 16) 120 :=
    env.copy.frame.mono fun _ h => .inl (.inl h)
  exact (kept.byte (Output.narrow (buffer.apart more).flip (by decide))
    (lt_of_lt_of_le hi fits)).trans (vec.2 i hi)

end BtcLean.Impl.ISA.X86.Eval.Payload
