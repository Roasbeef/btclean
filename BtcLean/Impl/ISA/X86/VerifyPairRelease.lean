import BtcLean.Impl.ISA.X86.VerifyPairStorage

/-!
  # The two x86-64 payload releases

  Both nonnull pointers reach the same linked call site. The caller
  keeps the original array bounds and result across the two responses.

  Checked claims:
  * Each reached call uses the current header's pointer and capacity.
  * The payload releases preserve the result, array bounds and caller.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m heap out : Memory} {f : Flags}
  {base sp fs canary ret array ptr address buf cap err code : Word} {ok : Bool}
  {live : Word → Prop} {response : State → Option State} {s t u : State}
  {n k : Nat}

open Eval.Payload (withBuffer)

/-- The checked load of a nonnull payload leads through its
sized delete, preserving the current cursor, end, and verdict. -/
theorem releaseAt {item stop : Word} {protect : Word → Prop}
    (env : Cleanup p live base sp s.fsBase canary ret r s.mem)
    (sub : ∀ a, live a → protect a)
    (read : UserSpan p.readable item 24)
    (limit : readLE s.mem (item + 16) 8 = buf + cap)
    (nz : buf ≠ 0)
    (load : CheckedArrives p s (fun t =>
      t.pc = base + 776 ∧ t.fsBase = s.fsBase ∧ t.mem = s.mem ∧
      Leaving sp array stop ok t.regs ∧ t.regs 14 = item ∧ t.regs 7 = buf))
    (runtime : ∀ call, Request p base sp 798 buf cap s call →
      ∃ back, response call = some back ∧ GetOp.Resumes protect call back) :
    ∃ back, ViaDelete p protect response base sp 798 buf cap s back ∧
      back.pc = base + 798 ∧ back.fsBase = s.fsBase ∧ Leaving sp array stop ok back.regs ∧
      back.regs 14 = item ∧ Cleanup p live base sp back.fsBase canary ret r back.mem ∧
      Retained protect sp s.mem back.mem := by
  obtain ⟨_, ⟨pc, regs, flags, mem, tls⟩, path, dest, thread, same, leave, cursor, data⟩ := load
  dsimp only at dest thread same leave cursor data
  subst pc tls mem
  obtain ⟨_, _, more, args, bp, start, last, result, idx⟩ :=
    dropPayloadAt (f := flags) (fs := s.fsBase) env.code.1 env.write leave cursor data
      read limit env.target env.code.2.1
  exact env.releaseLive sub (path.trans more) args bp start last result idx nz runtime

/-- The two checked calls reach mapped sized delete in push order.
Both keep the array and the first also protects the second payload. -/
def ViaPayloads (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base sp array ptr address : Word) (n k : Nat) (s u : State) : Prop :=
  let block := withBuffer live array 48
  ∃ t, ViaDelete p (withBuffer block address k) response base sp 798 ptr (word n) s t ∧
    t.pc = base + 798 ∧ ViaDelete p block response base sp 798 address (word k) t u ∧
    u.pc = base + 798

/-- Two disjoint nonempty payloads are released in order. The array,
the saved result and the caller frame survive both responses. -/
theorem releaseBoth (env : Cleanup p live base sp s.fsBase canary ret r s.mem)
    (entry : s.pc = base + 750) (state : Leaving sp array (array + 48) ok s.regs)
    (owned : PairOwned p live array ptr address n k)
    (apart : DisjointRead (sp + 1864#64) 104 array 48)
    (first : Core.Output.Header s.mem array ptr (ptr + word n) (ptr + word n))
    (second : Core.Output.Header s.mem (array + 24) address (address + word k)
      (address + word k))
    (runtime : PairReleases p live response base sp array ptr address n k s) :
    ∃ u, ViaPayloads p live response base sp array ptr address n k s u ∧
      u.fsBase = s.fsBase ∧ Leaving sp array (array + 48) ok u.regs ∧ u.regs 14 = array + 24 ∧
      Cleanup p live base sp u.fsBase canary ret r u.mem ∧ Retained live sp s.mem u.mem := by
  obtain ⟨head, _, _, free, freeNext, _⟩ := owned.spans
  obtain ⟨_, _, a, block, b⟩ := owned
  have read : UserSpan p.readable array 48 := block.1.2.1
  have readFirst : UserSpan p.readable array 24 := by simpa using read.field 0 24 (by decide)
  have readNext := read.field 24 24 (by decide)
  obtain ⟨pc, regs, flags, mem, fs⟩ := s
  dsimp only at entry state first second
  subst pc
  have load := destroyFirst (f := flags) (fs := fs) env.code.1 state (by simp)
    readFirst first.1 env.code.2.1
  simp only [ite_eq_right a.1.1] at load
  obtain ⟨⟨pc, rs, f, heap, tls⟩, left, whereTo, thread, leave, cursor, next, retained⟩ :=
    releaseAt (s := ⟨base + 750, regs, flags, mem, fs⟩) env
      (fun _ h => .inl (.inl h)) readFirst first.2.2 a.1.1 load
      (runtime.1 free)
  obtain ⟨reply, _⟩ := runtime.2 _ left whereTo
  dsimp only at whereTo thread leave cursor next retained
  subst pc tls
  have slot := head.field 24 24 (by decide)
  have gap := apart.field 24 24 (by decide)
  have after := second.after fun i hi => retained _ _ (slot.field i 8 hi) (gap.field i 8 hi)
  have again := destroySecond (f := f) (fs := fs) next.code.1 leave cursor readNext
    after.1 b.1.1 next.code.2.1
  obtain ⟨u, right, pc, tls, held, atEnd, final, intact⟩ :=
    releaseAt (s := ⟨base + 798, rs, f, heap, fs⟩) next
      (fun _ h => .inl h) readNext after.2.2 b.1.1 again (reply freeNext)
  refine ⟨u, ⟨_, left, rfl, right, pc⟩, tls, held, atEnd, final, ?_⟩
  intro x j span safe
  exact (intact _ _ (span.mono (fun _ h => .inl h)) safe).trans
    (retained _ _ (span.mono (fun _ h => .inl (.inl h))) safe)

end BtcLean.Impl.ISA.X86.Verify
