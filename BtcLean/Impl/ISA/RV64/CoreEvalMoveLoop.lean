import BtcLean.Impl.ISA.Core.RelocatedMany
import BtcLean.Impl.ISA.RV64.CoreEvalGrowMove

/-!
  # A loop that moves headers on RV64

  The compiler wrote the same loop several times. A5 is the header to be
  read and A4 is its new place. The callee-saved registers stay as they
  are.

  Checked claims:
  * `moveAll`: if one round of a loop moves one header, then the loop moves
    all of them in their order.
  * `growRound`: the first loop of the function that grows a stack is one.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Scan (Framed)
open CoreSha (saved)

/-- Two parts of a path. -/
theorem _root_.BtcLean.Impl.ISA.RV64.CheckedArrives.andThen {p : Permissions} {s : State}
    {mid post : State → Prop} (first : CheckedArrives p s mid)
    (rest : ∀ t, CheckedTrace p s t → mid t → CheckedArrives p t post) :
    CheckedArrives p s post := by
  obtain ⟨t, path, at_⟩ := first
  obtain ⟨u, path', done⟩ := rest t path at_
  exact ⟨u, path.trans path', done⟩

/-- The registers of the loop. -/
def Cursors (g : Nat → Word) (src dest : Word) (r : Nat → Word) : Prop :=
  (∀ j ∈ 2 :: saved, r j = g j) ∧ r 15 = src ∧ r 14 = dest

/-- One round moves one header. The loop ends when the next header is at `stop`. -/
def MoveRound (p : Permissions) (base : Word) (img : Array (BitVec 8))
    (loop done : Nat) (stop : Word) (g : Nat → Word) : Prop :=
  ∀ ⦃m : Memory⦄ ⦃r : Nat → Word⦄ ⦃src dest : Word⦄, Mapped base img m →
    Cursors g src dest r → Span p.readable src 24 → src.toNat % 8 = 0 →
    Span p.writable dest 24 → dest.toNat % 8 = 0 →
    CheckedArrives p ⟨base + BitVec.ofNat 64 loop, r, m⟩ (fun t =>
      t.pc = (if src + 24#64 = stop then base + BitVec.ofNat 64 done
        else base + BitVec.ofNat 64 loop) ∧
      Cursors g (src + 24#64) (dest + 24#64) t.regs ∧ t.mem = StackCopy.moved m src dest)

variable {p : Permissions} {base out array stop : Word} {img : Array (BitVec 8)}
  {loop done count : Nat} {g : Nat → Word} {m : Memory}

private theorem moved_frame (m : Memory) (src dest : Word) :
    Framed m (StackCopy.moved m src dest) dest 24 := by
  unfold StackCopy.moved
  conv => arg 2; arg 2; rw [← show dest + 0 = dest from BitVec.add_zero _]
  iterate 3 apply Framed.write (by decide)
  exact fun _ _ _ => rfl

private theorem moved_header {src dest a b c : Word} (head : Output.Header m src a b c) :
    Output.Header (StackCopy.moved m src dest) dest a b c := by
  have zero (m : Memory) (v : Word) :
      Btcd.RiscV.store64 m dest v = Btcd.RiscV.store64 m (dest + 0) v := by simp
  unfold StackCopy.moved Output.Header
  rw [zero]
  conv => lhs; arg 1; arg 2; rw [← show dest + 0 = dest from BitVec.add_zero _]
  simp (disch := decide) only [Btcd.RiscV.store64, DisjointRead.read_field, Scan.read_eight]
  exact head

/-- The loop moves all remaining headers. -/
theorem moveAll {heap : Memory} {regs : Nat → Word} {i : Nat}
    (round : MoveRound p base img loop done stop g) (mapped : Mapped base img heap)
    (ex : TextAccess p base img.size) (read : Span p.readable out (24 * count))
    (evenOut : out.toNat % 8 = 0) (write : Span p.writable array (24 * count))
    (evenArray : array.toNat % 8 = 0)
    (apart : DisjointRead array (24 * count) out (24 * count))
    (bound : count ≤ 1152) (more : i < count) (at_ : stop = out + word (24 * count))
    (prev : Relocated m heap out array i)
    (held : Cursors g (out + word (24 * i)) (array + word (24 * i)) regs) :
    CheckedArrives p ⟨base + BitVec.ofNat 64 loop, regs, heap⟩ (fun t =>
      t.pc = base + BitVec.ofNat 64 done ∧
      Cursors g stop (array + word (24 * count)) t.regs ∧
      Relocated m t.mem out array count) := by
  have level (a : Word) (even : a.toNat % 8 = 0) : (a + word (24 * i)).toNat % 8 = 0 := by
    rw [word]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  obtain ⟨⟨pc, next, mem⟩, steps, branch, saved, value⟩ :=
    round mapped held (read.field (24 * i) 24 (by omega)) (level out evenOut)
      (write.field (24 * i) 24 (by omega)) (level array evenArray)
  dsimp only at branch saved value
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
    exact ⟨_, steps, branch, at_ ▸ saved, movedAll⟩
  rw [ite_eq_right (mt (Relocated.sameSlotMany out (by omega) (by omega)).mp last)] at branch
  subst pc
  obtain ⟨w, rest, result⟩ := moveAll (heap := mem) (regs := next) (i := i + 1) round
    (steps.mapped mapped ex.2) ex read evenOut write evenArray apart bound
    (by omega : i + 1 < count) at_ movedAll saved
  exact ⟨w, steps.trans rest, result⟩
termination_by count - i

/-- Finish one round after its stores. -/
macro "rv_round_done " src:ident stop:term:max "[" facts:Lean.Parser.Tactic.simpLemma,* "]" :
    tactic =>
  `(tactic| (
  refine ⟨_, .refl, ?_, ⟨by simp [CoreSha.saved, Btcd.RiscV.put_apply, $facts,*],
    by simp [Btcd.RiscV.put_apply], by simp [Btcd.RiscV.put_apply]⟩, rfl⟩
  by_cases last : $src + 24#64 = $stop
  · simp [last]
  · simp [last, Ne.symm last]))

private theorem headerIndex : ∀ k < 1152,
    ((word (24 * k) >>> 3 * spanThird) <<< 3) >>> 3 + 1#64 = word (k + 1) := by
  decide +kernel

/-- The number of headers that a loop moved. The code computes it from the
last header with a division by three. -/
theorem lastCount {n : Nat} (some : 0 < n) (small : n ≤ 1152) :
    ((((out + (word (24 * n) + (18446744073709551592#64 + -out))) >>> 3 * spanThird) <<< 3) >>> 3 +
      1#64) = word n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have back : out + (word (24 * (k + 1)) + (18446744073709551592#64 + -out)) = word (24 * k) := by
    rw [← BitVec.add_assoc (word _), BitVec.add_comm (word _ + _), ← BitVec.add_assoc,
      BitVec.add_right_neg, BitVec.zero_add, Nat.mul_succ, ← X86.Counts.add, BitVec.add_assoc]
    exact BitVec.add_zero _
  rw [back]
  exact headerIndex k (by omega)

set_option maxRecDepth 65536 in
/-- One round of the loop that moves the headers in front of the new element. -/
theorem growRound (ex : TextAccess p growEntry coreRV64StackCopy.size) :
    MoveRound p growEntry coreRV64StackCopy 210 230 (g 22) g := by
  intro m r src dest linked held read evenSrc write evenDest
  obtain ⟨kept, r15, r14⟩ := held
  simp only [saved, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true] at kept
  obtain ⟨r2, r3, r4, r8, r9, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27⟩ := kept
  have s0 := CoreSpend.first_access read evenSrc 8 (by decide) (by decide)
  have s8 := CoreSpend.field_access read evenSrc 8#64 8 (by decide) (by decide)
  have s16 := CoreSpend.field_access read evenSrc 16#64 8 (by decide) (by decide)
  have w0 := CoreSpend.first_access write evenDest 8 (by decide) (by decide)
  have w8 := CoreSpend.field_access write evenDest 8#64 8 (by decide) (by decide)
  have w16 := CoreSpend.field_access write evenDest 16#64 8 (by decide) (by decide)
  rv_steps 4 linked ex w0 [r15, r14, r22]
  rv_round_done src (g 22) [r2, r3, r4, r8, r9, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27]

end BtcLean.Impl.ISA.RV64.CoreEval
