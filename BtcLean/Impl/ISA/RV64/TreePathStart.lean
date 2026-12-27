import BtcLean.Impl.ISA.RV64.TreePathStackCall
import BtcLean.Impl.ISA.RV64.WitnessStartTail

/-!
  # verifyWitnessProgram starts a tapscript on RV64

  The leaf hash is in the Taproot data. The function adds the script to the list of the
  engine, moves the other witness items to the main stack and checks their sizes.

  Checked claims:
  * `Chosen.taps`: the function returns nil exactly if no item is longer than 520
    bytes. Then the script is the last entry of the list, and the items are on the
    main stack.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessStart

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64.WitnessTree (tapCall)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {A : Ask} {lib : Library} {J : Word → Prop} {script : List UInt8} {arr text prog : Word}
  {e depth fee copy cost capacity size : Nat} {rest front : List Item} {t : State}
  {post : State → Prop}

/-- The engine holds a program of version one. -/
def Tapped (A : Ask) (prog : Word) (m : Memory) : Prop :=
  readLE m (A.G.vm + 392) 8 = prog ∧ prog ≠ 0 ∧ readLE m (A.G.vm + 384) 8 = 1

/-- The words of the program are in use, outside of all that the function changes. -/
def Untouched (A : Ask) : Prop :=
  GoOwned A.G.p A.G.H ⟨A.f + word 384, 384 + A.d, 48⟩ A.G.I (A.G.vm + 384) 32 A.G.start ∧
    ∀ r ∈ A.rs, Apart r (A.G.vm + 384, 32)

/-- The engine still holds the program. -/
theorem Tapped.now {d : Nat} {rs own : List (Word × Nat)} {l : List (Nat × Word)} {m : Memory}
    (h : Tapped A prog A.G.start) (fields : Untouched A)
    (P : Handler.Phase A.G J A.f d 384 32 rs own A.G.start cost l m) (sub : ∀ r ∈ rs, r ∈ A.rs)
    (frame : StackArea.Held A.G.p A.G.H ⟨A.f + word 384, 384 + A.d, 48⟩) : Tapped A prog m := by
  have same : ∀ x, Hits (A.G.vm + 384, 32) x → m x = A.G.start x := fun x hit => by
    obtain ⟨i, lt, rfl⟩ := hit.offset
    refine P.spent.kept _ (fields.1.safe.2 i lt) fun r mem => ?_
    rcases List.mem_cons.mp mem with rfl | mem
    · have := frame.off_high (off := 8) (n := 32) (fields.1.off.2 i lt) (by dsimp only; omega)
      rwa [show A.f + word 384 + word 8 = A.f + word (384 + 8) from BitVec.add_assoc _ _ _] at this
    · exact Nat.le_of_not_lt fun other => fields.2 r (sub r mem) _ other hit
  have span : Span (fun x => Hits (A.G.vm + 384, 32) x) (A.G.vm + 384) 32 :=
    ⟨fields.1.read.1, fun i lt => hits_offset lt⟩
  have one := Taproot.read_kept same (span.field 0 8 (by decide))
  have two := Taproot.read_kept same (span.field 8 8 (by decide))
  rw [show A.G.vm + 384 + BitVec.ofNat 64 0 = A.G.vm + 384 from BitVec.add_zero _] at one
  rw [show A.G.vm + 384 + BitVec.ofNat 64 8 = A.G.vm + 392 from BitVec.add_assoc _ _ _] at two
  exact ⟨two.trans h.1, h.2.1, one.trans h.2.2⟩

/-- What the function takes from the heap at most. -/
def Ask.tapPrice (A : Ask) (copy : Nat) : Nat :=
  A.G.H.charge 96 + A.G.H.charge 24 + copy + A.G.H.charge 24

/-- The function goes on with a tapscript. -/
theorem Chosen.taps (C : Chosen A (tapSite rest.length) J 0 script text size t)
    (H : Seated A lib e depth fee) (items : A.items = front ++ rest) (few : rest.length ≤ 1000)
    (known : Tapped A prog A.G.start) (fields : Untouched A)
    (even : A.link &&& ~~~1 = A.link) (pay : A.G.H.charge (24 * rest.length) ≤ copy)
    (rich : A.tapPrice copy ≤ A.G.H.room A.G.start)
    (good : ∀ u K arr capacity, (∀ x ∈ rest, x.bytes.length ≤ 520) →
      Started A K (A.tapPrice copy) script arr capacity text size rest u →
        Served A.G.p lib post u)
    (bad : ∀ u, (∃ x ∈ rest, 520 < x.bytes.length) →
      Leaving A.G A.f A.rs (A.tapPrice copy) A.link u → u.regs 10 ≠ 0 → Served A.G.p lib post u) :
    Served A.G.p lib post t := by
  unfold Ask.tapPrice at rich good bad
  refine C.lists (n := rest.length) H (.inr (.inr ⟨_, rfl⟩))
    (by simp [Ask.chosen, tapSite]) (C.site.phase.room (by omega)) fun u arr capacity K _ R => ?_
  refine (R.stacks H (by simp only [tapSite]; decide) items few (R.phase.room (by omega))).bind
    fun v S => ?_
  have call : CheckedArrives A.G.p v (Asks A v) := by
    have code := S.site.code H.code
    have T := known.now fields S.site.phase (fun _ h => h) H.stage.frame.held
    obtain ⟨_, r, m⟩ := v
    obtain ⟨⟨⟨pc, stack, thread, P⟩, count, -⟩, -, -⟩ := S
    dsimp only at pc stack thread P count code T
    subst pc
    have b := P.body (qs := []) nofun
    exact tapCall code.self.2.2 code.self.1 b.low.1 b.low.2.2 H.stage.read H.stage.lined.1 stack
      (P.words (392, A.G.vm) (by simp [Ask.words, WitnessStart.kept])) T.1 T.2.1 T.2.2 count
      (by omega)
  exact S.ends H.toSettled call even pay items
    (few.trans ((by decide : 1000 ≤ 1003).trans H.stage.wide.1)) (by omega)
    (fun w short W => good w K arr capacity short
    { W with leaves := W.leaves.raise (fun _ h => h) (by omega) })
    fun w long leaves some_ => bad w long (leaves.raise (fun _ h => h) (by omega)) some_

end BtcLean.Impl.ISA.RV64.WitnessStart
