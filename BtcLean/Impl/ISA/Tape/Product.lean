import BtcLean.Impl.ISA.Tape.Limbs
import Mathlib.Data.Int.ModEq

/-!
  # Functions that multiply

  Checked claims:
  * A checked function gives the product of its arguments modulo a number.
-/

namespace BtcLean.Impl.ISA.Tape

open BtcLean.Impl.Btcd.RiscV (Word)

/-- Two extracts with the same operations and results are equal. -/
theorem Extract.eq_of {a b : Extract} (h : a.ops = b.ops ∧ a.outs = b.outs) : a = b := by
  cases a
  cases b
  exact congrArg₂ Extract.mk h.1 h.2

/-- The result words of a function. -/
def Extract.result (e : Extract) (F : Calls) (args : List Word) : List Word :=
  (List.range e.outs.length).map (e.eval F args)

/-- The result words are the words of the run. -/
theorem Trace.result {F : Calls} {e : Extract} {last : Nat} {args : List Word} {w : Nat → Word}
    (h : Trace F e last args w) : e.result F args = e.outs.map (·.of w) := by
  refine List.ext_getElem? fun j => ?_
  rw [Extract.result, List.getElem?_map, List.getElem?_map]
  rcases Nat.lt_or_ge j e.outs.length with lt | ge
  · rw [List.getElem?_range lt, List.getElem?_eq_getElem lt]
    exact congrArg some (h.out (List.getElem?_eq_getElem lt))
  · rw [List.getElem?_eq_none ge, List.getElem?_eq_none (by simpa using ge)]
    rfl

/-- The results respect some bounds. -/
theorem within_outs {w : Nat → Word} : ∀ {l : List Operand} {bs : List Nat}, l.length = bs.length →
    (∀ q ∈ l.zip bs, (q.1.of w).toNat ≤ q.2) → Within (l.map (·.of w)) bs
  | [], [], _, _ => .nil
  | a :: _, b :: _, eq, h => .cons (h (a, b) (.head _))
    (within_outs (Nat.succ.inj eq) fun q mem => h q (.tail _ mem))

/-- The check of a product. The limbs have `b` bits. The second factor starts at argument `k`. -/
def Extract.multiplies (e : Extract) (Ps : List Promise) (hs bs : List Nat) (b n k m M last : Nat) :
    Bool :=
  check Ps hs e.ops [⟨weigh b 1 e.outs, (line b 1 0 n).times (line b 1 k m), M⟩] (e.outs.zip bs) &&
    e.numbered hs.length last && (line b 1 0 n).closed hs.length &&
    (line b 1 k m).closed hs.length && ((line b 1 0 n).times (line b 1 k m)).closed hs.length &&
    (line b 1 0 n).linear && (line b 1 k m).linear && e.outs.length.beq bs.length &&
    Nat.blt (k + m) Terms.width && Nat.blt n Terms.width

/-- A checked function gives a product. -/
theorem Extract.product {e : Extract} {Ps : List Promise} {hs bs : List Nat} {F : Calls}
    {b M last k : Nat} {args xs ys : List Word}
    (h : e.multiplies Ps hs bs b xs.length k ys.length M last = true) (kept : ∀ P ∈ Ps, P.Kept F)
    (fit : Within args hs) (one : ∀ (i : Nat) (x : Word), xs[i]? = some x → args[i]? = some x)
    (two : ∀ (i : Nat) (x : Word), ys[i]? = some x → args[k + i]? = some x) :
    (M : Int) ∣ limbs b (e.result F args) - limbs b xs * limbs b ys ∧
      Within (e.result F args) bs := by
  simp only [multiplies, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨ok, numbers⟩, c1⟩, c2⟩, c3⟩, l1⟩, l2⟩, size⟩, s1⟩, s2⟩ := h
  obtain ⟨w, trace, eq, bound⟩ := checked_trace ok numbers kept fit
  have length : (args.map fun x => (x.toNat : Int)).length = hs.length := by
    rw [List.length_map]
    exact fit.length_eq
  rw [← length] at c1 c2 c3
  have := eq _ (.head _)
  rw [eval_times c1 c2 c3 l1 l2, eval_line (by rw [Nat.zero_add]; exact Nat.blt_eq.mp s2)
    (by simpa using one), eval_line (Nat.blt_eq.mp s1) two, sumOf_weigh, one_mul, one_mul,
    one_mul, ← trace.result] at this
  refine ⟨this, ?_⟩
  rw [trace.result]
  exact within_outs (Nat.eq_of_beq_eq_true size) bound

end BtcLean.Impl.ISA.Tape
