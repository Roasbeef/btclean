import BtcLean.Impl.ISA.X86.Number
import BtcLean.Impl.ISA.X86.StackMove
import BtcLean.Impl.ISA.X86.EvalDispatch

/-!
  # The linked x86-64 number call from EvalScript

  Both helper calls push a return address at the same location.
  Together with that word the first call uses 136 bytes. The second
  call needs 104 bytes and must preserve the newly serialized byte.

  Checked claims:
  * The dispatch and serializer return the expected one-byte vector.
  * The linked call preserves the recovered stack pointer and live caller reads.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Numeric

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead readByte)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.RV64 (Span Permissions)

set_option maxRecDepth 65536

variable {live : Word → Prop} {p : Permissions} {r rs : Nat → Word}
  {m out : Memory} {base low slot sp fs canary buf a : Word} {n : Nat}
  {f : Flags}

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
  Span live a n ∧ DisjointRead low 136 a n ∧ DisjointRead slot 24 a n

/-- All protected reads retain their value across the first call. -/
def Keeps (live : Word → Prop) (low slot : Word) (m out : Memory) : Prop :=
  ∀ a n, Outside live low slot a n → readLE out a n = readLE m a n

/-- Each field of a protected range is itself protected. -/
theorem Outside.field (h : Outside live low slot a n) (i k : Nat) (bound : i + k ≤ n) :
    Outside live low slot (a + BitVec.ofNat 64 i) k :=
  ⟨h.1.field i k bound, h.2.1.field i k bound, h.2.2.field i k bound⟩

/-- All pinned bytes within a protected range survive the call. -/
theorem Keeps.mapped {image : Array (BitVec 8)} (keep : Keeps live low slot m out)
    (safe : Outside live low slot a image.size) (old : Mapped a image m) :
    Mapped a image out := by
  intro i hi
  have eq := keep _ _ (safe.field i 1 (by omega))
  rw [readByte, readByte] at eq
  apply Eq.trans _ (old i hi)
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

/-- A pushed link occupies the last eight bytes of the reserved range. -/
def pushLink (m : Memory) (low link : Word) : Memory :=
  storeLE 8 m (low + 128#64) link

/-- A protected read is disjoint from either call's pushed return address. -/
theorem pushLink_read {link : Word} (h : DisjointRead low 136 a n) (m : Memory) :
    readLE (pushLink m low link) a n = readLE m a n :=
  (h.storeField 128 8 (by decide)).read_store _ _

/-- The stack pointer and two argument registers for the linked call. -/
def arguments (r : Nat → Word) (low dst src : Word) : Nat → Word
  | 4 => low + 128#64
  | 7 => dst
  | 6 => src
  | j => r j

/-- At the call the checked RSP and RDI establish the serializer's input layout. -/
theorem numberInputs {value : Word}
    (h : Number.Inputs p live m (arguments r low slot value) (base + -0x726) low fs canary)
    (top : rs 4 = low + 128#64) (dst : rs 7 = slot) :
    Number.Inputs p live m rs (base + -0x726) low fs canary := by
  refine ⟨h.code, h.alloc, h.exec, h.entry, top, h.aligned, h.frame, h.read, h.write,
    ?_, ?_, ?_⟩
  · rw [top]
    exact h.link
  · rw [dst]
    exact h.key
  · rw [dst]
    exact h.output

variable {response : State → Option State} {s t u : State}

/-- A checked path with one external allocation call. It records the
pushed return address and the pointer supplied by the allocator. -/
def ViaNew (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (entry link sp size ptr : Word) (s t : State) : Prop :=
  ∃ call back, CheckedTrace p s call ∧ call.pc = entry ∧
    Mapped call.pc coreAMD64OperatorNew call.mem ∧
    UserSpan p.executable call.pc coreAMD64OperatorNew.size ∧ call.regs 4 = sp ∧
    readLE call.mem sp 8 = link ∧ call.regs 7 = size ∧ response call = some back ∧
    GetOp.Resumes live call back ∧ back.regs 0 = ptr ∧ CheckedTrace p back t

/-- A checked continuation adds no further external response. -/
theorem ViaNew.append {entry link size ptr : Word}
    (first : ViaNew p live response entry link sp size ptr s t)
    (rest : CheckedTrace p t u) : ViaNew p live response entry link sp size ptr s u := by
  obtain ⟨call, back, path, pc, mapped, ex, top, ret, arg, reply, keep, buf, more⟩ := first
  exact ⟨call, back, path, pc, mapped, ex, top, ret, arg, reply, keep, buf, more.trans rest⟩

/-- On return RBX addresses the temporary and the other saved registers
and stack pointer have their original values. -/
def Registers (r rs : Nat → Word) : Prop :=
  rs 3 = r 5 + -1488 ∧ rs 4 = r 4 ∧ rs 5 = r 5 ∧ rs 12 = r 12 ∧
  rs 13 = r 13 ∧ rs 14 = r 14 ∧ rs 15 = r 15

/-- The temporary vector holds the encoding at the serializer's return site. -/
def Serialized (p : Permissions) (live : Word → Prop) (base low fs : Word)
    (r : Nat → Word) (m : Memory) (n : Nat) (buf : Word) (t : State) : Prop :=
  t.pc = base + 1159 ∧ t.fsBase = fs ∧ Registers r t.regs ∧
  Number.Allocation live p buf ∧
  Output.Holds t.mem (r 5 + -1488) buf (buf + 1) (Script.ScriptNum.encode n) ∧
  Keeps live low (r 5 + -1488) m t.mem

private theorem canonical {a : Word} {n : Nat} {permit : Word → Prop}
    (span : UserSpan permit a n) (pos : 0 < n) : a.toNat < 2 ^ 47 := by
  simpa using (span.2 0 pos).1

/-- On OP_1 through OP_16 the linked dispatch and serializer make a
single one-byte request and return the corresponding encoded vector. -/
theorem serialize (pos : 0 < n) (bound : n ≤ 16)
    (op : r 6 = BitVec.ofNat 64 (80 + n))
    (code : Mapped base dispatch m) (ex : UserSpan p.executable base dispatch.size)
    (tab : Mapped (base + 0x45e312#64) coreAMD64EvalDispatch m)
    (read : UserSpan p.readable (base + 0x45e312#64 + BitVec.ofNat 64 (4 * (n + 1))) 4)
    (spEq : r 4 = low + 136) (push : UserSpan p.writable (r 4 - 8) 8)
    (env : Number.Inputs p live (pushLink m low (base + 1159))
      (arguments r low (r 5 + -1488) (BitVec.ofNat 64 n)) (base + -0x726) low fs canary)
    (runtime : Number.Runtime p live response (base + -0x726) low ⟨base + 0, r, f, m, fs⟩) :
    ∃ t buf, ViaNew p live response (base + 0x2d5c7a) (base + -0x726 + 262) low 1 buf
      ⟨base + 0, r, f, m, fs⟩ t ∧ Serialized p live base low fs r m n buf t := by
  have opcode : r 6 = BitVec.ofNat 64 (79 + (n + 1)) := by rw [op]; congr 1; omega
  have target := canonical env.exec (by decide +kernel)
  obtain ⟨_, ⟨pc, regs, flags, heap, thread⟩, path, site, tls, top₀, temp, dst, value, same,
      kept⟩ :=
    callNumber (f := f) (fs := fs) (i := n + 1) (by omega) (by omega) code tab read opcode
      push target ex
  dsimp only at site tls top₀ temp dst value same kept
  subst pc thread
  have off : r 4 - 8 = low + 128#64 := by
    rw [spEq, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have top := top₀.trans off
  rw [off] at same
  subst heap
  have arg : regs 6 = BitVec.ofNat 64 n := by
    rw [value, BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _
  obtain ⟨call, back, run, pc, image, exec, rsp, ret, size, reply, resume, before, t, after,
      _, step, atLink, segment, restored, _, fresh, holds, outside⟩ :=
    Number.returns_small (f := flags) pos bound arg (numberInputs env top dst)
      (fun s h => runtime s (path.trans h))
  have addr : call.pc = base + 0x2d5c7a := by rw [pc, BitVec.add_assoc]; rfl
  refine ⟨t, back.regs 0,
    ⟨call, back, path.trans run, addr, image, exec, rsp, ret, size, reply, resume, rfl,
      after.tail step⟩, ?_, segment, ?_, fresh, ?_, ?_⟩
  · rw [atLink, top]
    exact Scan.read_eight ..
  · obtain ⟨top', slot, bp, a, b, c, d⟩ := restored
    refine ⟨slot.trans temp, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [top', top₀, BitVec.sub_add_cancel]
    all_goals
      apply Eq.trans _ (kept _ (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide))
      assumption
  · rw [dst] at holds
    exact holds
  · rw [dst] at outside
    intro a j h
    exact (outside a j h.1 (Output.narrow h.2.1 (by decide)) h.2.2).trans (pushLink_read h.2.1 m)

end BtcLean.Impl.ISA.X86.Eval.Numeric
