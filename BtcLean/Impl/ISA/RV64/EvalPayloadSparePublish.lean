import BtcLean.Impl.ISA.Core.Relocated
import BtcLean.Impl.ISA.RV64.EvalPayloadSpareData

/-!
  # Publishing the new RV64 stack end

  The interpreter reads the previous stack bounds, writes the
  payload's finish pointer and reloads the reciprocal used to divide
  by 24. Only then does it publish the stack end.

  Checked claims:
  * The live stack count increases by exactly one on the linked path.
  * The 1001st item reaches the depth-error branch after publication.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload.Spare

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word Keeps)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {bias base fn sp stack array slot buf ptr stop a : Word} {m heap out : Memory}
  {s t u v : State} {r regs : Nat → Word} {d count n k cap : Nat} {bytes : List UInt8}

/-- Publication updates only the element and stack finish fields. -/
def published (m : Memory) (stack slot ptr : Word) (n : Nat) : Memory :=
  store64 (store64 m (slot + 8) (ptr + word n)) (stack + 8) (slot + 24)

/-- The combined depth test reads the newly computed main count,
the reciprocal and the two empty alternate stack cursors. -/
def Ready (base : Word) (d : Nat) (r : Nat → Word) (m : Memory) (t : State) : Prop :=
  t.pc = base + 484 ∧ Held r t.regs ∧ t.regs 24 = -1 ∧ t.regs 12 = word (d + 1) ∧
    t.regs 20 = 0xaaaaaaaaaaaaaaab ∧ t.regs 25 = 0 ∧ t.regs 26 = 0 ∧ t.mem = m

set_option maxHeartbeats 1600000 in
-- The two finish stores surround the reciprocal load and alternate stack reads.
/-- The linked code advances both finish pointers and computes the
depth from the byte difference, preserving the caller registers. -/
theorem publish (mapped : Text.Mapped base coreRV64EvalScript m)
    (access : Span p.readable (r 2) 1744) (aligned : (r 2).toNat % 8 = 0)
    (stack : Span p.readable (r 9) 24) (write : Span p.writable (r 9) 24)
    (sa : (r 9).toNat % 8 = 0)
    (space : Span p.writable slot 24) (wa : slot.toNat % 8 = 0)
    (frame : DisjointRead slot 24 (r 2) 1744)
    (inv : Text.Mapped (base + 0x2ab478#64) coreRV64InverseThree m)
    (read : DataAccess p.readable (base + 0x2ab478#64) 8)
    (gap : DisjointRead slot 24 (base + 0x2ab478#64) 8)
    (first : readLE m (r 9) 8 = array) (finish : readLE m (r 9 + 8) 8 = slot)
    (atEnd : slot = array + word (24 * d)) (size : d ≤ 1000)
    (alt : readLE m (r 2 + 336) 8 = 0) (last : readLE m (r 2 + 344) 8 = 0)
    (held : Held r regs) (point : regs 8 = slot) (len : regs 20 = word n)
    (dst : regs 15 = ptr) (ex : TextAccess p base coreRV64EvalScript.size) :
    CheckedArrives p ⟨base + 1258, regs, m⟩
      (Ready base d r (published m (r 9) slot ptr n)) := by
  rv_window mapped ex
  rw [held 9 (by decide), point, len, dst]
  refine ⟨Spend.rvSlot stack sa (by decide) (by decide) (by decide),
    ⟨sa, by simpa using stack.field 0 8 (by decide)⟩, ?_⟩
  rw [finish, first]
  refine writeWord ex (Spend.rvSlot space wa (by decide) (by decide) (by decide)) mapped ?_
  intro after
  rv_window after ex
  simp only [BitVec.reduceNeg, BitVec.reduceAdd, held 2 (by decide), held 9 (by decide)]
  refine ⟨read, Spend.rvSlot access aligned (by decide) (by decide) (by decide),
    Spend.rvSlot access aligned (by decide) (by decide) (by decide), ?_⟩
  have loaded (a : Word) (away : DisjointRead slot 24 a 8) :
      readLE (store64 m (slot + 8) (ptr + word n)) a 8 = readLE m a 8 :=
    (away.storeField 8 8 (by decide)).read_store m (ptr + word n)
  have main : (slot + 24 - array).sshiftRight 3 * 0xaaaaaaaaaaaaaaab = word (d + 1) := by
    rw [atEnd, Relocated.advanceSlot]
    exact Eval.count array (by omega)
  rw [loaded _ gap, StackMove.inverse inv,
    loaded (r 2 + 344) (frame.field 344 8 (by decide)), last,
    loaded (r 2 + 336) (frame.field 336 8 (by decide)), alt, main]
  refine writeWord ex (Spend.rvSlot write sa (by decide) (by decide) (by decide)) after ?_
  intro done
  rv_window done ex
  refine ⟨_, .refl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  intro j hj
  refine Eq.trans ?_ (held j hj)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rfl

/-- A count of 1000 before the push reaches the linked stack
overflow path. Every smaller count reaches the cursor test. -/
theorem Ready.check (state : Ready base d r m t) (size : d ≤ 1000)
    (mapped : Text.Mapped base coreRV64EvalScript m)
    (ex : TextAccess p base coreRV64EvalScript.size) :
    CheckedArrives p t (fun u =>
      u.pc = (if d = 1000 then base + 5608 else base + 508) ∧
      Held r u.regs ∧ u.regs 24 = -1 ∧ u.mem = m) := by
  obtain ⟨pc, rs, mem⟩ := t
  obtain ⟨atTest, held, active, main, inv, alt, last, same⟩ := state
  dsimp only at atTest held active main inv alt last same
  subst pc mem
  rv_window mapped ex
  simp only [main, inv, alt, last, BitVec.sub_self, BitVec.zero_sshiftRight, BitVec.zero_mul,
    BitVec.zero_add, word, BitVec.toNat_ofNat, BitVec.reduceToNat, decide_eq_true_eq]
  by_cases many : d = 1000
  case' pos =>
    rw [ite_eq_right (by omega), ite_eq_left many]
    rv_window mapped ex
  case' neg => rw [ite_eq_left (by omega), ite_eq_right many]
  all_goals
    refine ⟨_, .refl, rfl, ?_, active, rfl⟩
    intro j hj
    refine Eq.trans ?_ (held j hj)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rfl

end BtcLean.Impl.ISA.RV64.Eval.Payload.Spare
