import BtcLean.Impl.ISA.LoopLower
import BtcLean.Impl.ISA.LoopStackPart

/-!
  # Two functions on the main stack, one after the other

  OP_EQUALVERIFY and OP_NUMEQUALVERIFY call the function of another opcode and
  then abstractVerify. The second function starts from the state that the first
  one leaves. Each of them gets a part of the heap budget.

  Checked claims:
  * After the first function the contract of the loop holds for the new stack.
  * A result of the second function is then a result for both.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (ScriptError)

/-- The same run with another heap budget for each opcode. -/
def Job.paying (j : Job) (n : Nat) : Job := { j with fee := n }

/-- The same opcode with a new main stack and with more inputs. -/
def Visit.renew (v : Visit) (stack : List (List UInt8)) (J : Word → Prop) : Visit :=
  { v with st := { v.st with stack := stack }, I := fun x => v.I x ∨ J x }

variable {j : Job} {v : Visit} {k one two : Nat} {m mid heap out : Memory} {err e : Word}
  {stack : List (List UInt8)} {res : Except ScriptError (List (List UInt8))}

/-- A smaller budget asks for less heap. -/
theorem Given.paying (h : Given j v m) (le : one ≤ j.fee) : Given (j.paying one) v m :=
  { h with enough := le_trans le h.enough }

/-- A larger budget allows more changes. -/
theorem StackAfter.paying (h : StackAfter (j.paying one) v m res err heap) (le : one ≤ j.fee) :
    StackAfter j v m res err heap := ⟨h.1.wider (fun _ mem => mem) le, h.2⟩

/-- A function on the main stack keeps the other premises, also when it returns
an error. -/
theorem StackAfter.extra (h : StackAfter j v m res err heap) (g : Given j v m) :
    j.extra v.I heap :=
  j.steady _ _ _ heap g.extra fun x mem =>
    ⟨mem, (g.holds.inputs (J := v.I) g.frame g.area.2.ge (stack_wide h.1) x mem).2⟩

/-- What the function leaves on the main stack is a result for its caller. -/
theorem StackAfter.raise (h : Given (j.under k) v m) (size : 48 ≤ k)
    (writes : Changes [(v.a.sp - word k, k), slots v.a.sp] m out)
    (done : StackAfter j (v.lower k) out res err heap) :
    StackAfter (j.under k) v m res err heap := by
  have deep : j.need + k ≤ v.a.depth := h.area.1
  have top := h.area.2
  have f := h.frame
  obtain ⟨spent, result⟩ := done
  refine ⟨spent_raise (j := j) h size writes spent, ?_⟩
  have live : j.H.live out = j.H.live m := (j.H.view m out fun x mine =>
    area_writes f.held (by omega) (by omega) writes x (f.held.records x mine)).1
  cases res with
  | error e => exact result
  | ok new => rwa [live] at result

/-- After a function on the main stack the contract holds for the new stack, and
the results of a second function are results for both. -/
theorem StackAfter.chain (g : Given j v m)
    (done : StackAfter (j.paying one) v m (.ok stack) err mid)
    (split : one + two ≤ j.fee) (few : stack.length + v.st.altStack.length ≤ 1000) :
    err = 0 ∧ ∃ J, Given (j.paying two) (v.renew stack J) mid ∧
      ∀ {res e heap}, StackAfter (j.paying two) (v.renew stack J) mid res e heap →
        StackAfter j v m res e heap := by
  have top : 48 ≤ v.a.top := g.area.2.ge
  obtain ⟨spent, nil, J, items, fresh, rfl, st⟩ := done
  have new : ∀ x, J x → ¬j.H.live m x := fun x mem => (fresh x mem).2
  have calm := g.holds.calm (J := J) g.frame top (stack_wide spent) new
  have still {off n : Nat} (add k : Nat) (mem : (j.pl.vm + word off, n) ∈ stillWords j.pl.vm)
      (fits : add + k ≤ n) (le : off + n ≤ 440) :
      readLE mid (j.pl.vm + word (off + add)) k = readLE m (j.pl.vm + word (off + add)) k := by
    have := read_part (calm.2 _ mem).2 (g.holds.engine.read.field off n le).1 fits
    rwa [BitVec.add_assoc, word, word, ← BitVec.ofNat_add] at this
  have tok : (j.pl.vm + word 176, 112) ∈ stillWords j.pl.vm := by simp [stillWords, word]
  have wit : (j.pl.vm + word 384, 48) ∈ stillWords j.pl.vm := by simp [stillWords, word]
  have frame : GoFrame j.p j.H v.a v.g (fun x => v.I x ∨ J x) mid mid :=
    (spent.frame g.frame fun x mem r one => by
      rcases List.mem_cons.mp one with rfl | one
      · exact g.frame.held.off_high (g.frame.off x mem) (by change 8 + 40 ≤ v.a.top; omega)
      · exact (g.holds.owned r (stack_cell one)).apart x mem).rebase.protect
      (fun x mem => g.frame.used.free_off g.frame.held (new x mem))
      fun x mem => GoHeap.fresh_safe g.frame.used.whole (new x mem) (fresh x mem).1
  refine ⟨nil, J, {
    frame := frame
    area := g.area
    holds := g.restacked spent new st
    small := few
    data := item_kept g.data calm.1
    plain := g.plain
    next := ⟨(still 28 4 tok (by decide) (by decide)).trans g.next.1, g.next.2⟩
    position := ⟨(still 32 4 tok (by decide) (by decide)).trans g.position.1, g.position.2⟩
    nested := g.nested
    parses := g.parses
    mode := by
      have one := still 8 8 wit (by decide) (by decide)
      have two := still 0 8 wit (by decide) (by decide)
      have mode := g.mode
      change Mode mid j.pl v.op j.ctx.sigVersion
      revert mode
      cases j.ctx.sigVersion
      · exact fun ⟨tap, old⟩ => ⟨tap, old.imp_left one.trans⟩
      · exact fun ⟨tap, set, old⟩ => ⟨tap, fun no => set (one.symm.trans no), two.trans old⟩
      · exact fun ⟨tap, set, old⟩ => ⟨tap, fun no => set (one.symm.trans no), two.trans old⟩
    enabled := g.enabled
    reached := g.reached
    extra := j.steady _ _ _ _ g.extra calm.1
    enough := by
      have : j.H.room m ≤ j.H.room mid + one := spent.grown.room
      have := g.enough
      change two ≤ j.H.room mid
      omega }, fun {res e heap} ⟨more, result⟩ =>
        ⟨(spent.trans more).wider (fun _ mem => mem) split, ?_⟩⟩
  cases res with
  | error e => exact result
  | ok out =>
    obtain ⟨zero, K, items, fresh', eq, st⟩ := result
    refine ⟨zero, fun x => J x ∨ K x, items, fun x mem => ?_, eq, ?_⟩
    · rcases mem with mem | mem
      · exact ⟨more.grown.live x (fresh x mem).1, new x mem⟩
      · exact ⟨(fresh' x mem).1, fun used => (fresh' x mem).2 (spent.grown.live x used)⟩
    have eq : (fun x => (v.I x ∨ J x) ∨ K x) = fun x => v.I x ∨ J x ∨ K x :=
      funext fun _ => propext or_assoc
    rwa [← eq]

end BtcLean.Impl.ISA.Loop
