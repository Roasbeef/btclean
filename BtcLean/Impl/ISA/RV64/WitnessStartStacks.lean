import BtcLean.Impl.ISA.RV64.SetStackAny
import BtcLean.Impl.ISA.RV64.WitnessStartRelisted
import BtcLean.Impl.ISA.RV64.WitnessStartRestacked

/-!
  # verifyWitnessProgram puts the witness on the main stack on RV64

  Checked claims:
  * `Relisted.stacks`: the call of setStack replaces the main stack by the first items
    of the witness.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessStart

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Handler
open BtcLean.Impl.ISA.Loop (Rows)
open BtcLean.Impl.ISA.Multisig (Item Seen)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {A : Ask} {lib : Library} {q : ListSite} {J : Word → Prop} {script : List UInt8}
  {arr text : Word} {e depth fee turn copy cost capacity size : Nat} {rest front : List Item}
  {t : State}

/-- The stack has its first depth until the call. -/
private theorem depth_kept (H : Asked A lib e depth fee turn copy)
    (R : Relisted A q J cost rest.length script arr capacity text size t) :
    readLE t.mem (A.G.vm + 296) 8 = readLE A.G.start (A.G.vm + 296) 8 := by
  have S := H.stage
  refine Taproot.read_kept (P := fun x => A.G.H.Safe (A.f + word 384) A.G.start x ∧
    Outside ((A.f + word (384 + 8), 32) :: A.own) x) (fun x mem => R.phase.spent.kept x mem.1 mem.2)
    ⟨S.depth.read.1, fun i lt => ⟨S.depth.safe.2 i lt, fun r mem => ?_⟩⟩
  rcases List.mem_cons.mp mem with rfl | mem
  · have := S.frame.held.off_high (off := 8) (n := 32) (S.depth.off.2 i lt) (by dsimp only; omega)
    rwa [show A.f + word 384 + word 8 = A.f + word (384 + 8) from BitVec.add_assoc _ _ _] at this
  · refine Nat.le_of_not_lt fun hit => ?_
    have := H.apart.2 r mem _ hit (A.G.vm + 296, 8) (.head _)
    exact absurd (hits_offset (a := A.G.vm + 296) (n := 8) lt) (Nat.not_lt.mpr this)

/-- setStack puts the items on the main stack. -/
theorem Relisted.stacks (R : Relisted A q J cost rest.length script arr capacity text size t)
    (H : Asked A lib e depth fee turn copy)
    (even : verify + word q.done &&& ~~~1 = verify + word q.done)
    (items : A.items = front ++ rest) (rich : A.G.H.charge 24 ≤ A.G.H.room t.mem) :
    Served A.G.p lib (Restacked A J (cost + A.G.H.charge 24) script arr capacity text size rest
      q.done) t := by
  have old := depth_kept H R
  obtain ⟨k, few, now⟩ := H.before
  obtain ⟨_, r, m⟩ := t
  obtain ⟨pc, ret, stack, thread, ⟨a10, a11, a12⟩, P, L⟩ := R
  dsimp only at pc ret stack thread a10 a11 a12 P L old rich
  subst pc
  have code := H.code J m P.same
  have W := (H.witness.kept (J := fun x => A.G.I x ∨ J x)
    fun x mem => ⟨.inl mem, P.same x mem⟩)
  rw [items] at W
  have W := W.below
  have some_ : rest.length ≤ 1000 := by
    have := H.few
    rw [items, List.length_append] at this
    omega
  have b := P.body (qs := home A.G) fun _ mem => mem
  refine (SavedStack.setStack_any (G := A.G.later J m) (a := ⟨A.f, A.d, 432⟩) (k := k)
    b.stage code.redeem.refill (by have := H.deep.1; dsimp only; omega) (by dsimp only; decide)
    ret even stack thread a10 a11 a12 (old.trans now) few some_
    ⟨W.table.mono fun _ s => s.2, W.table.mono fun _ s => s.1, W.lined⟩ rich).mono fun u T => ?_
  have c := b.step (o := 8) (n := 24) (T.spent) rfl (by decide) (by decide)
  rw [Nat.zero_add] at c
  have Q := (P.wider (qs := A.rs) fun _ mem => List.mem_append_left _ mem).close
    (K := fun _ => False) (mine := []) c (by decide) (fun _ mem => List.mem_append_right _ mem)
    nofun nofun nofun .nil nofun
  have keep := Phase.kept (K := fun _ => False) c
  simp only [or_false, List.append_nil] at Q
  have keep' : ∀ x, A.G.I x ∨ J x → (A.G.I x ∨ J x) ∧ u.mem x = m x :=
    fun x mem => ⟨mem, (keep x mem).2⟩
  exact ⟨⟨T.pc, T.stack, T.thread, Q⟩, P.fresh, L.kept keep', T.count, W.rows.copied T.placed⟩

end BtcLean.Impl.ISA.RV64.WitnessStart
