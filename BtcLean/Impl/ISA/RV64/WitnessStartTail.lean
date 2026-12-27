import BtcLean.Impl.ISA.RV64.WitnessStartFinal
import BtcLean.Impl.ISA.RV64.WitnessStartLists
import BtcLean.Impl.ISA.RV64.WitnessStartStacks

/-!
  # The second half of verifyWitnessProgram on RV64

  Checked claims:
  * `Chosen.finishes`: with a script that parses, the function adds it to the list,
    replaces the main stack, and returns nil exactly if no item is too long.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessStart

open BtcLean.Impl.Btcd.RiscV (State Word)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64.WitnessKeyHash (payCost)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {A : Ask} {lib : Library} {q : ListSite} {J : Word → Prop} {script : List UInt8}
  {text : Word} {e depth fee turn copy cost size : Nat} {rest front : List Item}
  {t : State} {post : State → Prop}

/-- What the function takes from the heap at most. -/
def Ask.price (A : Ask) (turn copy : Nat) : Nat :=
  payCost A.G.H + turn + A.G.H.charge 96 + A.G.H.charge 24 + copy + A.G.H.charge 24

/-- A return with a smaller price. -/
theorem Leaving.raise {G : Handler.Ground} {f link : Word} {rs qs : List (Word × Nat)}
    {more : Nat} (h : Leaving G f rs cost link t) (sub : ∀ r ∈ rs, r ∈ qs) (le : cost ≤ more) :
    Leaving G f qs more link t :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.wider (fun r mem => (List.mem_cons.mp mem).elim
    (fun one => one ▸ .head _) fun one => .tail _ (sub r one)) le⟩

/-- The number of the items for the stack is in the frame. -/
private theorem counted (H : Asked A lib e depth fee turn copy)
    (which : q = keySite ∨ q = hashSite) (items : A.items = front ++ rest)
    (less : front.length = q.less) :
    (q.num, word (rest.length + q.less)) ∈ A.chosen q script text size := by
  have count : A.total = rest.length + q.less := by
    rw [H.total, items, List.length_append, less, Nat.add_comm]
  rw [← count]
  rcases which with rfl | rfl <;> simp [Ask.chosen, Ask.words, kept, keySite, hashSite]

/-- The function goes on with a script that parses. -/
theorem Chosen.finishes (C : Chosen A q J cost script text size t)
    (H : Asked A lib e depth fee turn copy) (which : q = keySite ∨ q = hashSite)
    (items : A.items = front ++ rest) (less : front.length = q.less) (few : rest.length ≤ 1000)
    (cheap : cost ≤ payCost A.G.H + turn)
    (good : ∀ u K arr capacity, (∀ x ∈ rest, x.bytes.length ≤ 520) →
      Started A K (A.price turn copy) script arr capacity text size rest u →
        Served A.G.p lib post u)
    (bad : ∀ u, (∃ x ∈ rest, 520 < x.bytes.length) →
      Leaving A.G A.f A.rs (A.price turn copy) A.link u → u.regs 10 ≠ 0 → Served A.G.p lib post u) :
    Served A.G.p lib post t := by
  have rich := H.rich
  have even : verify + BitVec.ofNat 64 q.done &&& ~~~1 = verify + BitVec.ofNat 64 q.done := by
    rcases which with rfl | rfl <;> decide
  refine C.lists (n := rest.length) H.toSeated (which.imp_right .inl)
    (counted H which items less) (C.site.phase.room (by omega))
    fun u arr capacity K _ R => ?_
  refine (R.stacks H.toSeated even items few (R.phase.room (by omega))).bind fun v S => ?_
  refine S.ends H.toSettled
    (S.toStocked.calls H.toSettled which (H.now S.site.phase fun _ h => h).1) H.even
    (H.copies _ (by omega)) items
    (few.trans ((by decide : 1000 ≤ 1003).trans H.stage.wide.1)) (by omega)
    (fun w short W => good w K arr capacity short
      { W with leaves := W.leaves.raise (fun _ h => h) ?_ })
    fun w long leaves some_ => bad w long (leaves.raise (fun _ h => h) ?_) some_ <;>
  · unfold Ask.price
    omega

end BtcLean.Impl.ISA.RV64.WitnessStart
