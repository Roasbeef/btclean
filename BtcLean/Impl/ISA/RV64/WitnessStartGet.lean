import BtcLean.Impl.ISA.RV64.WitnessStartCopy
import BtcLean.Impl.ISA.RV64.WitnessStartRestacked
import BtcLean.Impl.ISA.RV64.WitnessStartSizes

/-!
  # verifyWitnessProgram asks for the main stack on RV64

  Checked claims:
  * `Restacked.calls`: for a program of version zero the function calls getStack.
  * `Restacked.gets`: getStack makes a copy of the main stack, and the frame keeps its
    words.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessStart

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Handler
open BtcLean.Impl.ISA.Loop (Rows)
open BtcLean.Impl.ISA.Multisig (Item Seen)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {A : Ask} {lib : Library} {q : ListSite} {J I : Word → Prop} {script : List UInt8}
  {arr text g : Word} {e depth fee turn copy cost capacity size n : Nat} {rest front : List Item}
  {t : State} {p : Permissions} {H : GoHeap} {a : StackArea} {start m heap : Memory}
  {post : State → Prop}

/-- The function has called getStack. Nothing else has changed. -/
def Asks (A : Ask) (t u : State) : Prop :=
  u.pc = btcdRV64GetStackBase ∧ u.regs 1 = verify + 1580 ∧ u.regs 2 = A.f ∧
    u.regs 27 = t.regs 27 ∧ u.regs 10 = A.G.vm + 288 ∧ u.mem = t.mem

/-- For a program of version zero the function calls getStack. -/
theorem Restacked.calls (R : Restacked A J cost script arr capacity text size rest q.done t)
    (H : Asked A lib e depth fee turn copy) (which : q = keySite ∨ q = hashSite) :
    CheckedArrives A.G.p t (Asks A t) := by
  have code := R.site.code H.code
  obtain ⟨_, r, m⟩ := t
  obtain ⟨⟨pc, stack, thread, P⟩, fresh, L, count, rows⟩ := R
  dsimp only at pc stack thread P L count rows code
  subst pc
  have b := P.body (qs := []) nofun
  have K := (H.now P fun _ h => h).1
  exact asksItems which code.self.2.2 code.self.1 b.low.1 b.low.2.2 K.1 K.2.1
    stack (P.words (392, A.G.vm) (by simp [Ask.words, WitnessStart.kept])) K.2.2.1 K.2.2.2.1
    K.2.2.2.2.2

/-- The function calls getStack, which returns a copy of the headers. -/
theorem Restacked.gets (R : Restacked A J cost script arr capacity text size rest q.done t)
    (H : Seated A lib e depth fee) (call : CheckedArrives A.G.p t (Asks A t))
    (few : rest.length ≤ 1000) (pay : A.G.H.charge (24 * rest.length) ≤ copy)
    (rich : copy ≤ A.G.H.room t.mem)
    (next : ∀ u, Restacked A J (cost + copy) script arr capacity text size rest 1580 u →
      u.regs 11 = word rest.length → Span A.G.p.readable (u.regs 10) (24 * rest.length) →
      (u.regs 10).toNat % 8 = 0 → Rows u.mem (u.regs 10) rest → Served A.G.p lib post u) :
    Served A.G.p lib post t := by
  have code := R.site.code H.code
  obtain ⟨_, r, m⟩ := t
  obtain ⟨⟨pc, stack, thread, P⟩, fresh, L, count, rows⟩ := R
  dsimp only at pc stack thread P L count rows code rich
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
  refine next u ⟨⟨C.pc, C.stack, C.thread, Q.raise ?_⟩, fresh, L.kept keep, ?_, ?_⟩
    C.size C.table.1 C.table.2 C.rows
  · exact Nat.add_le_add_left pay _
  · have := C.main _ _ S.depth 0 8 (by decide)
    rw [show (A.G.later J m).vm + 296 + word 0 = A.G.vm + 296 from BitVec.add_zero _] at this
    exact this.trans count
  · exact rows.kept fun o l inner => C.main _ _ S.rows o l (by
      have wide := S.wide.1
      change 1003 ≤ A.G.rows at wide
      change _ ≤ 24 * A.G.rows
      omega)

end BtcLean.Impl.ISA.RV64.WitnessStart
