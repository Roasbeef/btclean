import BtcLean.Impl.ISA.HandlerBody
import BtcLean.Impl.ISA.HandlerNumbers
import BtcLean.Impl.ISA.HandlerPush
import BtcLean.Impl.ISA.LoopLower
import BtcLean.Impl.ISA.LoopStackPart

/-!
  # The frame of a function that handles an opcode of the loop

  The proofs of the opcode functions describe a function by the facts about its
  frame and the main stack. This module connects these facts with the contract
  of the script loop. It does not depend on the architecture.

  Checked claims:
  * The contract at the entry gives an open frame.
  * The stores of a push put an item on the main stack.
  * At the end, the changes together with the new main stack give the result
    that the loop needs, and an error only needs the changes.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Handler (Body Ground Items Pushed Stage ground home)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (ExecState ScriptError)

variable {j : Job} {v : Visit} {m heap : Memory} {items : List Item} {bytes : List UInt8}
  {err link : Word} {cost d size args : Nat} {rs : List (Word × Nat)} {l : List (Nat × Word)}
  {J : Word → Prop} {res : Except ScriptError ExecState}

/-- The open frame of the function, before its first store. The word at its
base is known. -/
theorem Given.body (h : Given j v m) (deep : size + d ≤ v.a.depth) (even : size % 8 = 0)
    (only : ∀ r ∈ rs, r ∈ home (ground j v m)) :
    Body (ground j v m) (v.a.sp - word size) d size args rs m 0
      [(0, readLE m (v.a.sp - word size) 8)] m := by
  have top := h.area.2
  have c := h.stage.callee (k := size) (d := d) (top := size + 48) deep (by omega) even
  refine ⟨c, fun r mem => ?_, .refl, only⟩
  obtain rfl := List.mem_singleton.mp mem
  exact congrArg (readLE m · 8) (BitVec.add_zero _)

/-- The stores of a push put an item on the main stack whose bytes are inputs. -/
theorem _root_.BtcLean.Impl.ISA.Handler.Body.write {G : Ground} {f : Word} {first : Memory}
    {x : Item} (b : Body G f d size args (home G) first cost l m) (stack : Items G items m)
    (few : items.length < G.rows) (seen : x.At G.p G.I m)
    (inner : Handler.Avoids l 0 0 (size + 48) = true) (small : size ≤ 4096) :
    Body G f d size args (home G) first cost l (StackPush.write m G.vm G.main items.length x.ptr
        (word x.bytes.length) (word x.cap)) ∧
      Pushed G items x.bytes first (StackPush.write m G.vm G.main items.length x.ptr
        (word x.bytes.length) (word x.cap)) := by
  obtain ⟨spent, stacked⟩ := b.stage.push (J := fun _ => False) (slots := f + word 0) (n := 0)
    stack few (item_kept seen fun _ own => ⟨.inl own, rfl⟩) fun _ h => h.elim
  exact ⟨b.step spent inner (Nat.zero_le _) small, _, x, fun _ h => h.elim, rfl, stacked⟩

/-- The changes of the function, as its caller sees them. -/
theorem _root_.BtcLean.Impl.ISA.Handler.Body.outside
    (b : Body (ground j v m) (v.a.sp - word size) d size 40 rs m cost l heap) :
    GoSpent j.H v.a.sp (slots v.a.sp :: rs) cost m heap := by
  have s := b.spent
  have eq : v.a.sp - word size + word size = v.a.sp := BitVec.sub_add_cancel _ _
  rwa [word, word, BitVec.ofNat_add, ← BitVec.add_assoc, eq] at s

/-- The changes of a function as the loop counts them. -/
theorem _root_.BtcLean.Impl.ISA.Handler.Body.changed
    (b : Body (ground j v m) (v.a.sp - word size) d size 40 rs m cost l heap)
    (cheap : cost ≤ j.fee) : GoSpent j.H v.a.sp (slots v.a.sp :: rs) j.fee m heap :=
  b.outside.wider (fun _ h => h) cheap

/-- The result of a function that leaves these items on the main stack. -/
theorem _root_.BtcLean.Impl.ISA.Handler.Body.stacked
    (b : Body (ground j v m) (v.a.sp - word size) d size 40 rs m cost l heap)
    (cheap : cost ≤ j.fee) (fresh : ∀ x, J x → j.H.live heap x ∧ ¬j.H.live m x)
    (stack : Stacked j.p (fun x => v.I x ∨ J x) heap (j.pl.vm + 296) j.pl.main j.pl.rows items) :
    StackAfter j v m (.ok (items.map Item.bytes)) 0 heap := by
  refine ⟨(b.changed cheap).wider (fun r mem => ?_) le_rfl, rfl, J, items, fresh, rfl, stack⟩
  rcases List.mem_cons.mp mem with rfl | mem
  · exact .head _
  exact .tail _ (b.only r mem)

/-- The result of a function that pushes one item. -/
theorem _root_.BtcLean.Impl.ISA.Handler.Body.pushed
    (b : Body (ground j v m) (v.a.sp - word size) d size 40 rs m cost l heap)
    (cheap : cost ≤ j.fee) (old : v.st.stack = items.map Item.bytes)
    (push : Pushed (ground j v m) items bytes m heap) :
    StackAfter j v m (.ok (bytes :: v.st.stack)) 0 heap := by
  obtain ⟨J, x, fresh, rfl, stack⟩ := push
  rw [old]
  exact b.stacked cheap fresh stack

/-- The result of a function that does not change the main stack. -/
theorem _root_.BtcLean.Impl.ISA.Handler.Body.idle
    (b : Body (ground j v m) (v.a.sp - word size) d size 40 rs m cost l heap)
    (cheap : cost ≤ j.fee) (old : v.st.stack = items.map Item.bytes)
    (stack : Items (ground j v m) items heap) : StackAfter j v m (.ok v.st.stack) 0 heap := by
  rw [old]
  refine b.stacked (J := fun _ => False) cheap (fun _ h => h.elim) ?_
  have same : (fun x => v.I x ∨ False) = v.I := funext fun _ => or_false _
  rw [same]
  exact stack

/-- The result of a function that returns an error. -/
theorem _root_.BtcLean.Impl.ISA.Handler.Body.failed {e : ScriptError}
    (b : Body (ground j v m) (v.a.sp - word size) d size 40 rs m cost l heap)
    (cheap : cost ≤ j.fee) (bad : err ≠ 0) : After j v m (.error e) err heap := by
  refine .fails ((b.changed cheap).wider (fun r mem => ?_) le_rfl) bad
  rcases List.mem_cons.mp mem with rfl | mem
  · exact .head _
  have one := b.only r mem
  simp only [home, ground, List.mem_cons, List.not_mem_nil, or_false] at one
  rcases one with rfl | rfl <;> simp [cells, openWords]

end BtcLean.Impl.ISA.Loop
