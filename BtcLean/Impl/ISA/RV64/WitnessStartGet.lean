import BtcLean.Impl.ISA.RV64.WitnessStartCopy
import BtcLean.Impl.ISA.RV64.WitnessStartSettled
import BtcLean.Impl.ISA.RV64.WitnessStartSizes
import BtcLean.Impl.ISA.RV64.WitnessStartStocked

/-!
  # verifyWitnessProgram asks for the main stack on RV64

  Checked claims:
  * `Stocked.calls`: for a program of version zero the function calls getStack.
  * `Stocked.gets`: getStack makes a copy of the main stack, and the frame keeps its
    words.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessStart

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Handler
open BtcLean.Impl.ISA.Loop (Rows)
open BtcLean.Impl.ISA.Multisig (Item Seen)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {A : Ask} {lib : Library} {q : ListSite} {J : Word → Prop} {e depth fee copy cost : Nat}
  {rest : List Item} {t : State} {post : State → Prop}

/-- The function has called getStack. Nothing else has changed. -/
def Asks (A : Ask) (t u : State) : Prop :=
  u.pc = btcdRV64GetStackBase ∧ u.regs 1 = verify + 1580 ∧ u.regs 2 = A.f ∧
    u.regs 27 = t.regs 27 ∧ u.regs 10 = A.G.vm + 288 ∧ u.mem = t.mem

/-- For a program of version zero the function calls getStack. -/
theorem Stocked.calls (R : Stocked A J cost rest q.done t) (H : Settled A lib e depth fee)
    (which : q = keySite ∨ q = hashSite)
    (known : Known A.G.p t.mem A.G.vm A.prog A.program.length) :
    CheckedArrives A.G.p t (Asks A t) := by
  have code := R.site.code H.code
  obtain ⟨_, r, m⟩ := t
  obtain ⟨⟨pc, stack, thread, P⟩, count, rows⟩ := R
  dsimp only at pc stack thread P count rows code known
  subst pc
  have b := P.body (qs := []) nofun
  exact asksItems which code.self.2.2 code.self.1 b.low.1 b.low.2.2 known.1 known.2.1
    stack (P.words (392, A.G.vm) (by simp [Ask.words, WitnessStart.kept])) known.2.2.1
    known.2.2.2.1 known.2.2.2.2.2

/-- The function calls getStack, which returns a copy of the headers. -/
theorem Stocked.gets (R : Stocked A J cost rest q.done t) (H : Settled A lib e depth fee)
    (call : CheckedArrives A.G.p t (Asks A t)) (few : rest.length ≤ A.G.rows)
    (pay : A.G.H.charge (24 * rest.length) ≤ copy) (rich : copy ≤ A.G.H.room t.mem)
    (next : ∀ u, Stocked A J (cost + copy) rest 1580 u →
      (∀ x, A.G.I x ∨ J x → u.mem x = t.mem x) → u.regs 11 = word rest.length →
      Span A.G.p.readable (u.regs 10) (24 * rest.length) → (u.regs 10).toNat % 8 = 0 →
      Rows u.mem (u.regs 10) rest → Served A.G.p lib post u) :
    Served A.G.p lib post t := by
  have code := R.site.code H.code
  obtain ⟨_, r, m⟩ := t
  obtain ⟨⟨pc, stack, thread, P⟩, count, rows⟩ := R
  dsimp only at pc stack thread P count rows code rich
  subst pc
  have S := P.stage
  refine .block call ?_
  rintro ⟨_, r1, m1⟩ ⟨pc, link, sp, g, a10, mem⟩
  dsimp only at pc link sp g a10 mem
  subst pc m1
  have barrier := code.redeem.refill.barrier
  refine copies_main S (by have := H.deep.1; omega) P.words code.save
    ⟨barrier.2.1, barrier.1, barrier.2.2⟩ count rows few (pay.trans rich) link sp
    (g.trans thread) a10 fun u C => ?_
  have Q := P.close (K := fun _ => False) (mine := []) C.body (by decide) nofun
    nofun nofun nofun .nil nofun
  have keep := Phase.kept (K := fun _ => False) C.body
  simp only [or_false, List.append_nil] at Q keep
  refine next u ⟨⟨C.pc, C.stack, C.thread, Q.raise ?_⟩, ?_, ?_⟩ (fun x mem => (keep x mem).2)
    C.size C.table.1 C.table.2 C.rows
  · exact Nat.add_le_add_left pay _
  · have := C.main _ _ S.depth 0 8 (by decide)
    rw [show (A.G.later J m).vm + 296 + word 0 = A.G.vm + 296 from BitVec.add_zero _] at this
    exact this.trans count
  · exact rows.kept fun o l inner => C.main _ _ S.rows o l (by
      change _ ≤ 24 * A.G.rows
      omega)

end BtcLean.Impl.ISA.RV64.WitnessStart
