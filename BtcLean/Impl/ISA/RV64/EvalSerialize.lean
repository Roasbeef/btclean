import BtcLean.Impl.ISA.RV64.Number
import BtcLean.Impl.ISA.RV64.StackMove
import BtcLean.Impl.ISA.RV64.EvalDispatch

/-!
  # From the RV64 dispatch table to a serialized number

  The first helper allocates a byte for the number. The second helper
  will allocate a stack element, so its live set must include that byte.

  Checked claims:
  * The linked dispatch and serializer return the expected temporary vector.
  * The first call preserves the live inputs of the move helper.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Numeric

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Core

set_option maxRecDepth 8192

variable {live : Word → Prop} {p : Permissions} {r rs : Nat → Word}
  {m out : Memory} {base low slot stack sp guard canary buf a : Word} {n : Nat}

/-- The next allocation must preserve the byte reserved for the number. -/
def owned (live : Word → Prop) (buf x : Word) := live x ∨ x = buf

/-- The one-byte range at the fresh pointer lies in the extended live set. -/
theorem own (live : Word → Prop) (buf : Word) : Span (owned live buf) buf 1 := by
  refine ⟨by have := buf.isLt; omega, ?_⟩
  intro i hi
  have : i = 0 := by omega
  subst i
  exact .inr (BitVec.add_zero _)

/-- A live range outside both the serializer frame and its output vector. -/
def Outside (live : Word → Prop) (low slot a : Word) (n : Nat) : Prop :=
  Span live a n ∧ DisjointRead low 144 a n ∧ DisjointRead slot 24 a n

/-- All protected reads retain their value across the first call. -/
def Keeps (live : Word → Prop) (low slot : Word) (m out : Memory) : Prop :=
  ∀ a n, Outside live low slot a n → readLE out a n = readLE m a n

/-- Each field of a protected range is itself protected. -/
theorem Outside.field (h : Outside live low slot a n) (i k : Nat) (bound : i + k ≤ n) :
    Outside live low slot (a + BitVec.ofNat 64 i) k :=
  ⟨h.1.field i k bound, h.2.1.field i k bound, h.2.2.field i k bound⟩

/-- All pinned bytes within a protected range survive the call. -/
theorem Keeps.mapped {image : Array (BitVec 8)} (keep : Keeps live low slot m out)
    (safe : Outside live low slot a image.size) (old : Text.Mapped a image m) :
    Text.Mapped a image out := by
  intro i hi
  have eq := keep _ _ (safe.field i 1 (by omega))
  rw [readByte, readByte] at eq
  apply Eq.trans _ (old i hi)
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

/-- A protected function stays available to the next call with the new live set. -/
theorem Keeps.image {code : Array (BitVec 8)} (keep : Keeps live low slot m out)
    (safe : Outside live low slot a code.size) (old : Heap.Image live sp 112 m a code) :
    Heap.Image (owned live buf) sp 112 out a code :=
  ⟨old.span.mono (fun _ h => .inl h), old.apart, keep.mapped safe old.mapped⟩

/-- The link and first two arguments that determine the helper's input layout. -/
def arguments (r : Nat → Word) (link dst src : Word) : Nat → Word
  | 1 => link
  | 10 => dst
  | 11 => src
  | i => r i

/-- The first call's actual registers meet the serializer entry conditions
once its link, stack and vector pointers match the required layout. -/
theorem numberInputs {value : Word}
    (h : Number.Inputs p live m (arguments r (base + 114) (r 2 + 360) value)
    (base + -0x732) low guard canary)
    (link : rs 1 = base + 114) (stack : rs 2 = r 2) (vec : rs 10 = r 2 + 360) :
    Number.Inputs p live m rs (base + -0x732) low guard canary := by
  refine ⟨h.code, h.alloc, h.exec, h.entry, stack.trans h.stack, h.aligned, ?_,
    h.frame, h.read, h.write, h.cell, ?_, ?_⟩
  · rw [link]
    exact h.link
  · rw [vec]
    exact h.key
  · rw [vec]
    exact h.output

/-- The second call needs these ranges unchanged across serialization. -/
structure Stable (live : Word → Prop) (base low slot stack guard : Word) : Prop where
  /-- The handler is unchanged across both calls. -/
  handler : Outside live low slot base dispatch.size
  /-- The insertion helper is available after the first allocation. -/
  code : Outside live low slot (base + -0x1a28) coreRV64StackMove.size
  /-- Operator new is still available at the second call. -/
  alloc : Outside live low slot (base + -0x1a28 + 0x210bc0) coreRV64OperatorNew.size
  /-- The guard indirection is unchanged. -/
  cell : Outside live low slot (base + -0x1a28 + 0x6bcf4a#64) 8
  /-- The canary is unchanged. -/
  key : Outside live low slot guard 8
  /-- The first vector size constant is unchanged. -/
  inv : Outside live low slot (base + -0x1a28 + 0x2ac97a#64) coreRV64InverseThree.size
  /-- The second vector size constant is unchanged. -/
  maximum : Outside live low slot (base + -0x1a28 + 0x2af80a#64) coreRV64VectorMax.size
  /-- The stack header is unchanged. -/
  empty : Outside live low slot stack 24

/-- The first return and the next call site establish the move helper's input
conditions, with the newly allocated byte added to the live set. -/
theorem moveInputs
    (h : StackMove.Inputs p live m (arguments r (base + 122) (r 9) (r 2 + 360))
      (base + -0x1a28) sp guard canary)
    (safe : Stable live base low (r 2 + 360) (r 9) guard)
    (keep : Keeps live low (r 2 + 360) m out)
    (link : rs 1 = base + 122) (stack : rs 2 = r 2)
    (dst : rs 10 = r 9) (src : rs 11 = r 2 + 360) :
    StackMove.Inputs p (owned live buf) out rs (base + -0x1a28) sp guard canary := by
  obtain ⟨v, sr, sw, sa, gap, sep⟩ := h.stackVec
  obtain ⟨ptr, access, write, aligned, apart⟩ := h.source
  obtain ⟨key, check, value, outside, s, t⟩ := h.key
  refine ⟨keep.image safe.code h.code, keep.image safe.alloc h.alloc,
    h.exec, h.entry, stack.trans h.stack, h.aligned, ?_, h.frame.mono (fun _ v => .inl v),
    h.read, h.write, ⟨h.cell.1, (keep _ _ safe.cell).trans h.cell.2.1, h.cell.2.2⟩,
    ⟨keep.mapped safe.inv h.inv.1, h.inv.2⟩,
    ⟨keep.mapped safe.maximum h.maximum.1, h.maximum.2⟩, ?_, ?_, ?_⟩
  · rw [link]
    exact h.link
  · rw [dst, src]
    exact ⟨v.mono (fun _ x => .inl x), sr, sw, sa, gap, sep⟩
  · rw [src]
    exact ⟨ptr.mono (fun _ x => .inl x), access, write, aligned, apart⟩
  · rw [dst, src]
    exact ⟨key.mono (fun _ x => .inl x), check, (keep _ _ safe.key).trans value,
      outside, s, t⟩

variable {response : State → Option State} {s t u : State}

/-- Checked execution with one external response at a mapped operator new entry.
The call records its size, stack and link, and the pointer returned in a0. -/
def ViaNew (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (entry link sp size ptr : Word) (s t : State) : Prop :=
  ∃ call back, CheckedTrace p s call ∧ call.pc = entry ∧
    Text.Mapped call.pc coreRV64OperatorNew call.mem ∧
    TextAccess p call.pc coreRV64OperatorNew.size ∧ call.regs 2 = sp ∧
    call.regs 1 = link ∧ call.regs 10 = size ∧ response call = some back ∧
    GetOp.Resumes live call back ∧ back.regs 10 = ptr ∧ CheckedTrace p back t

/-- A checked continuation adds no further external response. -/
theorem ViaNew.append {entry link size ptr : Word}
    (first : ViaNew p live response entry link sp size ptr s t)
    (rest : CheckedTrace p t u) : ViaNew p live response entry link sp size ptr s u := by
  obtain ⟨call, back, path, pc, mapped, ex, top, ret, arg, reply, keep, buf, more⟩ := first
  exact ⟨call, back, path, pc, mapped, ex, top, ret, arg, reply, keep, buf, more.trans rest⟩

/-- The serializer returns to the linked call site with the temporary vector
populated. The original stack pointer, stack object and saved values remain live. -/
def Serialized (p : Permissions) (live : Word → Prop) (base low : Word)
    (r : Nat → Word) (m : Memory) (n : Nat) (buf : Word) (t : State) : Prop :=
  t.pc = base + 114 ∧ t.regs 8 = r 2 + 360 ∧
  (∀ j, j ∈ [2, 3, 4, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] → t.regs j = r j) ∧
  Number.Allocation live p buf ∧
  Output.Holds t.mem (r 2 + 360) buf (buf + 1) (Script.ScriptNum.encode n) ∧
  Keeps live low (r 2 + 360) m t.mem

/-- The allocator contract is required only for a reached serializer call. -/
def FirstRuntime (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base low : Word) (r : Nat → Word) (m : Memory) (site : Word := base) : Prop :=
  ∀ rs, CheckedTrace p ⟨site, r, m⟩ ⟨base + -0x732, rs, m⟩ →
    rs 1 = base + 114 → rs 2 = r 2 → rs 10 = r 2 + 360 →
    Number.Runtime p live response (base + -0x732) low ⟨base + -0x732, rs, m⟩

/-- For OP_1 through OP_16 the table dispatch reaches the mapped serializer,
which requests one byte and returns the exact encoding to the interpreter. -/
theorem serialize (pos : 0 < n) (bound : n ≤ 16)
    (op : r 11 = BitVec.ofNat 64 (80 + n))
    (code : Text.Mapped base dispatch m) (ex : TextAccess p base dispatch.size)
    (tab : Text.Mapped (base + 0x365c6e#64) coreRV64EvalDispatch m)
    (read : DataAccess p.readable (base + 0x365c6e#64 + BitVec.ofNat 64 (4 * (n + 1))) 4)
    (env : Number.Inputs p live m (arguments r (base + 114) (r 2 + 360) (BitVec.ofNat 64 n))
      (base + -0x732) low guard canary)
    {site : Word} (runtime : FirstRuntime p live response base low r m site)
    (entry : NumberEntry base site r := by exact .inl rfl) :
    ∃ t buf, ViaNew p live response (base + 0x20f198) (base + -0x732 + 192) low 1 buf
      ⟨site, r, m⟩ t ∧ Serialized p live base low r m n buf t := by
  have opcode : r 11 = BitVec.ofNat 64 (79 + (n + 1)) := by rw [op]; congr 1; omega
  obtain ⟨⟨pc, regs, heap⟩, path, target, link, slot, dst, value, same, kept⟩ :=
    callNumber (i := n + 1) (by omega) (by omega) code tab read opcode ex site entry
  dsimp only at target link slot dst value same kept
  subst pc heap
  have top := kept 2 (by decide) (by decide) (by decide)
  have arg : regs 11 = BitVec.ofNat 64 n := by
    rw [value, BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _
  obtain ⟨call, back, run, pc, image, exec, stack, ret, size, reply, resume,
      before, t, after, _, step, atLink, restored, _, fresh, holds, outside⟩ :=
    Number.returns_small pos bound arg (numberInputs env link top dst)
      (runtime regs path link top dst)
  have addr : call.pc = base + 0x20f198 := by rw [pc, BitVec.add_assoc]; rfl
  refine ⟨t, back.regs 10,
    ⟨call, back, path.trans run, addr, image, exec, stack, ret, size, reply, resume,
      rfl, after.tail step⟩,
    atLink.trans link, restored.2.2.2.2.1.trans slot, ?_, fresh, ?_, ?_⟩
  · obtain ⟨_, a, b, c, _, d, e, f, g, h, i, j, k, l, x, y⟩ := restored
    intro reg hreg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
    rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      apply Eq.trans _ (kept _ (by decide) (by decide) (by decide))
      assumption
  · rw [dst] at holds
    exact holds
  · rw [dst] at outside
    exact fun a j h => outside a j h.1 h.2.1 h.2.2

end BtcLean.Impl.ISA.RV64.Eval.Numeric
