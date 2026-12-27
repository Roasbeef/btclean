import BtcLean.Impl.ISA.Core.RelocatedMany
import BtcLean.Impl.ISA.X86.InterpreterGrowCopy
import BtcLean.Impl.ISA.X86.StackCopyMoveLoop

/-!
  # A loop that moves headers on x86-64

  The compiler wrote the same loop several times. RAX is the header to be
  read and RDX is its new place. The other registers stay as they are.

  Checked claims:
  * `moveAll`: if one round of a loop moves one header, then the loop moves
    all of them in their order.
  * `growRound`: the first loop of the function that grows a stack is one.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed)

/-- Two parts of a path. -/
theorem _root_.BtcLean.Impl.ISA.X86.CheckedArrives.andThen {p : Permissions} {s : State}
    {mid post : State → Prop} (first : CheckedArrives p s mid)
    (rest : ∀ t, CheckedTrace p s t → mid t → CheckedArrives p t post) :
    CheckedArrives p s post := by
  obtain ⟨valid, t, path, at_⟩ := first
  obtain ⟨-, u, path', done⟩ := rest t path at_
  exact ⟨valid, u, path.trans path', done⟩

/-- The registers of the loop. -/
def Cursors (g : Nat → Word) (src dest : Word) (r : Nat → Word) : Prop :=
  (∀ j ∈ [3, 4, 5, 12, 13, 14, 15], r j = g j) ∧ r 0 = src ∧ r 2 = dest

/-- One round moves one header. The loop ends when the next header is at `stop`. -/
def MoveRound (p : Permissions) (base : Word) (img : Array (BitVec 8)) (fs : Word)
    (loop done : Nat) (stop : Word) (g : Nat → Word) : Prop :=
  ∀ ⦃m : Memory⦄ ⦃r : Nat → Word⦄ ⦃f : Flags⦄ ⦃src dest : Word⦄, Mapped base img m →
    Cursors g src dest r → UserSpan p.readable src 24 → UserSpan p.writable dest 24 →
    CheckedArrives p ⟨base + BitVec.ofNat 64 loop, r, f, m, fs⟩ (fun t =>
      t.pc = (if src + 24#64 = stop then base + BitVec.ofNat 64 done
        else base + BitVec.ofNat 64 loop) ∧ t.fsBase = fs ∧
      Cursors g (src + 24#64) (dest + 24#64) t.regs ∧ t.mem = StackCopy.moved m src dest)

variable {p : Permissions} {base fs out array stop : Word} {img : Array (BitVec 8)}
  {loop done count : Nat} {g : Nat → Word} {m : Memory}

private theorem moved_frame (m : Memory) (src dest : Word) :
    Framed m (StackCopy.moved m src dest) dest 24 := by
  unfold StackCopy.moved
  iterate 2 apply Framed.write (by decide)
  intro a j safe
  exact (Output.narrow safe (by decide : 8 ≤ 24)).read_store _ _

private theorem moved_header {src dest a b c : Word} (head : Output.Header m src a b c) :
    Output.Header (StackCopy.moved m src dest) dest a b c := by
  unfold Output.Header StackCopy.moved
  refine ⟨?_, ?_, (Scan.read_eight ..).trans head.2.2⟩
  · conv => lhs; arg 2; rw [← BitVec.add_zero dest]
    simp (disch := decide) only [DisjointRead.read_field]
    rw [BitVec.add_zero]
    exact (Scan.read_eight ..).trans head.1
  · rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
    exact (Scan.read_eight ..).trans head.2.1

/-- The loop moves all remaining headers. -/
theorem moveAll {heap : Memory} {regs : Nat → Word} {f : Flags} {i : Nat}
    (round : MoveRound p base img fs loop done stop g) (mapped : Mapped base img heap)
    (ex : UserSpan p.executable base img.size) (read : UserSpan p.readable out (24 * count))
    (write : UserSpan p.writable array (24 * count))
    (apart : DisjointRead array (24 * count) out (24 * count))
    (bound : count ≤ 4000256) (more : i < count) (at_ : stop = out + word (24 * count))
    (prev : Relocated m heap out array i)
    (held : Cursors g (out + word (24 * i)) (array + word (24 * i)) regs) :
    CheckedArrives p ⟨base + BitVec.ofNat 64 loop, regs, f, heap, fs⟩ (fun t =>
      t.pc = base + BitVec.ofNat 64 done ∧ t.fsBase = fs ∧
      Cursors g stop (array + word (24 * count)) t.regs ∧
      Relocated m t.mem out array count) := by
  obtain ⟨valid, ⟨pc, next, flags, mem, thread⟩, steps, branch, tls, saved, value⟩ :=
    round (f := f) mapped held (read.field (24 * i) 24 (by omega))
      (write.field (24 * i) 24 (by omega))
  dsimp only at branch tls saved value
  subst thread
  have next24 (a : Word) : a + word (24 * i) + 24#64 = a + word (24 * (i + 1)) :=
    Relocated.advanceSlot a i
  rw [next24, next24] at saved
  rw [next24, at_] at branch
  have movedAll : Relocated m mem out array (i + 1) := by
    rw [value]
    exact prev.advanceMany apart more (by omega) (moved_frame _ _ _) (fun _ _ _ => moved_header)
  by_cases last : i + 1 = count
  · rw [last, ite_eq_left rfl] at branch
    rw [last] at saved movedAll
    exact ⟨valid, _, steps, branch, rfl, at_ ▸ saved, movedAll⟩
  rw [ite_eq_right (mt (Relocated.sameSlotMany out (by omega) (by omega)).mp last)] at branch
  subst pc
  obtain ⟨_, w, rest, result⟩ := moveAll (heap := mem) (regs := next) (f := flags)
    (i := i + 1) round (Eval.preserve steps mapped ex) ex read write apart bound
    (by omega : i + 1 < count) at_ movedAll saved
  exact ⟨valid, w, steps.trans rest, result⟩
termination_by count - i

/-- The end behind the last header that a loop moved. The code computes it
from the last header. -/
theorem lastPlace {n : Nat} (some : 0 < n) (small : n ≤ 4000256) :
    (out + (word (24 * n) + (18446744073709551592#64 + -out))) >>> 3 <<< 3 + 24#64 =
      word (24 * n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have back : out + (word (24 * (k + 1)) + (18446744073709551592#64 + -out)) = word (24 * k) := by
    rw [← BitVec.add_assoc (word _), BitVec.add_comm (word _ + _), ← BitVec.add_assoc,
      BitVec.add_right_neg, BitVec.zero_add, Nat.mul_succ, ← Counts.add, BitVec.add_assoc]
    exact BitVec.add_zero _
  rw [back]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Counts.value (by omega),
    Counts.value (by omega), Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  simp only [BitVec.toNat_ofNat]
  omega

/-- Finish one round after its stores. -/
macro "round_done " src:ident stop:term:max "[" facts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
  refine ⟨by dsimp only; split <;> decide, _, .refl, ?_, rfl,
    ⟨by simp [put_apply, $facts,*], by simp [put_apply], by simp [put_apply]⟩, rfl⟩
  by_cases last : $src + 24#64 = $stop
  · simp [last]
  · simp [last, Ne.symm last]))

set_option maxRecDepth 65536 in
/-- One round of the loop that moves the headers in front of the new element. -/
theorem growRound (ex : UserSpan p.executable growEntry coreAMD64StackCopy.size) :
    MoveRound p growEntry coreAMD64StackCopy fs 304 333 (g 3) g := by
  intro m r f src dest linked held read write
  obtain ⟨kept, r0, r2⟩ := held
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at kept
  obtain ⟨r3, r4, r5, r12, r13, r14, r15⟩ := kept
  have s0 : UserSpan p.readable src 16 := by simpa using read.field 0 16 (by decide)
  have s16 : UserSpan p.readable (src + 16#64) 8 := read.field 16 8 (by decide)
  have w0 : UserSpan p.writable dest 16 := by simpa using write.field 0 16 (by decide)
  have w16 : UserSpan p.writable (dest + 16#64) 8 := write.field 16 8 (by decide)
  x86_steps 3 linked ex write [r0, r2, r3]
  round_done src (g 3) [r3, r4, r5, r12, r13, r14, r15]

end BtcLean.Impl.ISA.X86.Interpreter
