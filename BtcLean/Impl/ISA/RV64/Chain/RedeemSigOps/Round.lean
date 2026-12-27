import BtcLean.Impl.ISA.RV64.Chain.MallocCalls
import BtcLean.Impl.ISA.RV64.Chain.RedeemSigOps.Next
import BtcLean.Impl.ISA.RV64.Chain.RedeemSigOps.Site
import BtcLean.Impl.ISA.RV64.Chain.TokenWalk.Call

/-!
# The loop of the redeem script count

`CScript::GetSigOpCount(const CScript&)` reads the script that spends token by
token and keeps the data of the last push. It returns 0 at the first token that
is not a push.

Checked claims:

* `redeemCall`: one call of the script reader.
* `redeemRound`: one round reads a token and leaves fewer bytes, or finds that
  the script has something other than pushes.
* `redeemLoop`: the loop reaches the end of the script, or finds that.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.Count (sx)
open CoreSpend (Data heapLibrary)
open BtcLean.Script
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {r u : Nat → Word}
  {ptr b cell d s : Word} {c : Nat} {lock sig rest data : List UInt8} {m mid heap : Memory}

/-- The function is in the loop with the bytes `rest` in front of it. -/
def RedeemWalk (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word)
    (r : Nat → Word) (sig : List UInt8) (m : Memory) (stop : Word) (rest : List UInt8)
    (t : State) : Prop :=
  t.pc = (if rest = [] then coreRV64RedeemSigOpCountBase + 136#64
    else coreRV64RedeemSigOpCountBase + 98#64) ∧ t.regs 11 = stop ∧ RedeemRegs cell r t.regs ∧
    RedeemSaved p lib cell r t.mem ∧ ∃ data ptr b c,
      TokenWalk p H (r 2 - 4368#64, 4368) (r 2 - 152#64) (r 2 - 144#64) stop sig m rest data ptr b c
        t.mem

/-- The script of the input is not a sequence of pushes. -/
def RedeemFailed (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word)
    (r : Nat → Word) (sig : List UInt8) (m : Memory) (t : State) : Prop :=
  t.pc = coreRV64RedeemSigOpCountBase + 306#64 ∧ t.regs 2 = r 2 - 160#64 ∧ t.regs 22 = cell ∧
    Keeps [3, 4, 24, 25, 26, 27] t.regs r ∧ RedeemSaved p lib cell r t.mem ∧
    pushOnlyLastData sig [] = none ∧ ∃ spent data b c, spent ≤ sig.length ∧
      HeldVector p H (r 2 - 4368#64, 4368) (r 2 - 144#64) m spent data b c t.mem

set_option maxRecDepth 65536 in
/-- The call of the reader for one token. -/
theorem redeemCall {stop : Word} (cover : lib.Covers (heapLibrary H))
    (site : RedeemSite p H r lock sig m) (saved : RedeemSaved p lib cell r heap)
    (regs : RedeemRegs cell r u) (u11 : u 11 = stop) (more : rest ≠ [])
    (walk : TokenWalk p H (r 2 - 4368#64, 4368) (r 2 - 152#64) (r 2 - 144#64) stop sig m rest data
      ptr b c heap) :
    Leads p lib ⟨coreRV64RedeemSigOpCountBase + 98#64, u, heap⟩ (Reached
      (coreRV64RedeemSigOpCountBase + 110#64) fun q out => ∃ w, w 1 =
        coreRV64RedeemSigOpCountBase + 110#64 ∧ w 12 = r 2 - 156#64 ∧ RedeemRegs cell r q ∧
        RedeemSaved p lib cell r out ∧ TokenStep p H (r 2 - 4368#64, 4368) (r 2 - 152#64)
          (r 2 - 144#64) stop sig m rest w heap ⟨w 1, q, out⟩) := by
  obtain ⟨link, stack, high, taken, lockAt, sigAt, small, room⟩ := site
  obtain ⟨u2, u8, u9, u18, u19, u20, u21, u22, kept⟩ := regs
  have code' := saved.code .redeemSigOpCount
  rv_run code' 110
  have room' : ∃ k, H.room m (k + sig.length) := by
    obtain ⟨k, all⟩ := room
    refine ⟨k, room_fewer (n := sig.length) ?_⟩
    rwa [Nat.add_assoc, ← Nat.two_mul]
  refine (leads_walk saved.host saved.callees cover walk ?_ ?_ ?_ ?_ taken small room' more).mono ?_
  · constructor <;> simp only [↓readPut] <;> first | decide | region
  · rv_fact
  · rv_fact
  · rv_fact
  rintro ⟨pc, q, out⟩ step
  obtain rfl := step.pc
  have top := step.top
  have copy := step.copy (r 2 - 88#64) 88
  have fixed : Keeps CoreSha.saved q _ := step.kept
  have same := step.same
  simp only [↓readPut] at top copy
  refine ⟨rfl, _, rfl, ?_, ?_, saved.copied same (copy ?_ ?_ ?_ ?_ ?_), step⟩
  · rv_fact
  · constructor <;> (try dsimp only) <;> rv_fact
  all_goals region

/-- The object at `a` gives the number `n` of bytes and their address `s`. -/
def Placed (a s : Word) (n : Nat) (m : Memory) : Prop :=
  (readLE m (a + 28#64) 4 = BitVec.ofNat 64 n ∧ n ≤ 28 ∧ a = s) ∨
    readLE m (a + 28#64) 4 = BitVec.ofNat 64 (n + 29) ∧ readLE m a 8 = s

/-- The object is never written. -/
theorem Placed.kept {a : Word} {n : Nat} (h : Placed a s n m) (object : Given p 8 (a, 32))
    (same : Frozen p m heap) : Placed a s n heap := by
  have size := object.field same 28 4 (by decide)
  have first := object.first same 8 (by decide)
  rw [word] at size
  unfold Placed at h ⊢
  rwa [size, first]

set_option maxRecDepth 65536 in
/-- One round of the loop. -/
theorem redeemRound {stop s : Word} (cover : lib.Covers (heapLibrary H))
    (site : RedeemSite p H r lock sig m)
    (place : Placed (r 11) s sig.length m) (stop_ : stop = s + BitVec.ofNat 64 sig.length)
    (more : rest ≠ []) {t : State} (now : RedeemWalk p lib H cell r sig m stop rest t) :
    Leads p lib t fun t => RedeemFailed p lib H cell r sig m t ∨ ∃ tail,
      tail.length < rest.length ∧ RedeemWalk p lib H cell r sig m stop tail t := by
  obtain ⟨pc, u, heap⟩ := t
  obtain ⟨at_, u11, regs, saved, data, ptr, b, c, walk⟩ := now
  dsimp only at at_ u11 regs saved walk
  rw [ite_eq_right more] at at_
  subst at_
  refine (redeemCall cover site saved regs u11 more walk).bind ?_
  rintro ⟨_, q, out⟩ ⟨pc, w, _, w12, regs, saved, step⟩
  dsimp only at pc regs saved
  subst pc
  obtain ⟨-, -, -, -, -, held, next⟩ := step
  dsimp only at held next
  rw [w12] at next
  obtain ⟨spent, dataNow, d, e, few, held⟩ := held
  have stack := site.stack
  have small := site.small
  obtain ⟨u2, u8, u9, u18, u19, u20, u21, u22, kept⟩ := id regs
  have code' := saved.code .redeemSigOpCount
  have failed (q' : Nat → Word) (h2 : q' 2 = r 2 - 160#64) (h22 : q' 22 = cell)
      (rest' : Keeps [3, 4, 24, 25, 26, 27] q' r) (none : pushOnlyLastData sig [] = none) :
      RedeemFailed p lib H cell r sig m ⟨coreRV64RedeemSigOpCountBase + 306#64, q', out⟩ :=
    ⟨rfl, h2, h22, rest', saved, none, spent, dataNow, d, e, few, held⟩
  rcases next with ⟨zero, none⟩ | ⟨tk, tail, less, one, opcode, byte, next⟩
  · rv_run code' 306
    exact .done (.inl (failed _ (by rv_fact) (by rv_fact) (by rv_fact) none))
  · have place := place.kept site.sigAt.object held.same
    have object := site.sigAt.object.shown
    rv_run code' 306 86 126
    rv_run code' 306 86 126
    rw [sext_word (by omega), toInt_small (by omega)]
    refine leads_branch (fun large => ?_) fun push => ?_
    · rw [ite_eq_right (by omega)] at next
      exact .done (.inl (failed _ (by rv_fact) (by rv_fact) (by rv_fact) next))
    rw [ite_eq_left (by omega)] at next
    obtain ⟨dataNext, ptrNext, d, e, walk⟩ := next
    have cursor := walk.cursor
    have close {t : State}
        (done : RedeemNext cell stop r tail out t) : RedeemFailed p lib H cell r sig m t ∨
          ∃ tail, tail.length < rest.length ∧ RedeemWalk p lib H cell r sig m stop tail t := by
      obtain ⟨at_, h11, regs, same⟩ := done
      refine .inr ⟨tail, less, at_, h11, regs, ?_, ?_⟩ <;> rw [same]
      · exact saved
      · exact ⟨_, _, _, _, walk⟩
    have limit : sig.length < 2 ^ 28 + 1 := Nat.lt_succ_of_le small
    rcases place with ⟨size, short, start⟩ | ⟨size, start⟩
    · replace start := fun _ : Unit => start
      rv_run code' 306 86 126
      rw [sext_word (by omega), toNat_small (by omega)]
      refine leads_branch (fun _ => ?_) fun no => absurd short no
      rw [← start ()] at stop_
      subst stop_
      refine (redeemDirect (rest := tail) saved.code ?_ (by rv_fact) (by rv_fact) short walk.stop
        walk.text.room).mono fun _ => close
      constructor <;> rv_fact
    · rv_run code' 306 86 126
      rw [sext_word (by omega), toNat_small (by omega)]
      refine leads_branch (fun yes => absurd yes (by omega)) fun _ => ?_
      subst stop_
      refine (redeemBlock (rest := tail) saved.code object ?_ (by rv_fact) (by rv_fact) (by omega)
        start walk.stop walk.text.room).mono fun _ => close
      constructor <;> rv_fact

/-- The loop goes to the end of the script or to a token that is not a push. -/
theorem redeemLoop {stop s : Word} (cover : lib.Covers (heapLibrary H))
    (site : RedeemSite p H r lock sig m)
    (place : Placed (r 11) s sig.length m) (stop_ : stop = s + BitVec.ofNat 64 sig.length)
    {t : State} (now : RedeemWalk p lib H cell r sig m stop rest t) :
    Leads p lib t fun t => RedeemFailed p lib H cell r sig m t ∨
      RedeemWalk p lib H cell r sig m stop [] t := by
  generalize size : rest.length = n
  induction n using Nat.strong_induction_on generalizing rest t with
  | _ n ih =>
    by_cases more : rest = []
    · subst more
      exact .done (.inr now)
    · refine (redeemRound cover site place stop_ more now).bind ?_
      rintro t (failed | ⟨tail, less, now⟩)
      · exact .done (.inl failed)
      · exact ih tail.length (size ▸ less) now rfl

end BtcLean.Impl.ISA.RV64.Chain
