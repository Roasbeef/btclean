import BtcLean.Impl.ISA.X86.PayToHashCalls
import BtcLean.Impl.ISA.X86.PayToHashDrop
import BtcLean.Impl.ISA.X86.PayToHashImage

/-!
  # DropN on x86-64

  Checked claims:
  * Every run with the length of the stack as its count empties the stack.
  * With the count zero it allocates a script error and changes nothing of its
    caller.
-/

namespace BtcLean.Impl.ISA.X86.PayToHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.OpCheckSig (Items)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {main vm sp g link : Word}
  {depth d fee n cap : Nat} {I : Word → Prop} {start first : Memory} {s : State}

/-- The front part of a range. -/
theorem span_front {P : Word → Prop} {a : Word} {k n : Nat} (h : Span P a n) (le : k ≤ n) :
    Span P a k :=
  ⟨by have := h.1; omega, fun i hi => h.2 i (by omega)⟩

/-- The loop removes all items. -/
theorem drop_loop (code : Linked p I start (Drop.here, btcdAMD64DropN))
    (nip : Linked p I start (btcdAMD64NipNBase, btcdAMD64NipN)) (user : Canonical p)
    (deep : 144 ≤ depth) (canonical : link.toNat < 2 ^ 47) (j : Nat) (small : j < 2 ^ 31) :
    ∀ s : State, Stage p H Drop.layout [(vm + 296, 8)] sp g depth I start first
        (Drop.saved (vm + 288) link) 0 s.mem →
      Runs (Drop.here + 103) sp g s → s.regs 0 = vm + 288 → s.regs 3 = Drop.half j →
      Items p H ⟨sp, depth, Drop.layout.top⟩ I s.mem vm main n cap →
      readLE s.mem (vm + 296) 8 = word j →
      Source p H ⟨sp, depth, Drop.layout.top⟩ s.mem main (24 * j) →
      CheckedArrives p s fun u => Runs link (sp + word 64) g u ∧ u.regs 0 = 0 ∧
        Stage p H Drop.layout [(vm + 296, 8)] sp g depth I start first
          (Drop.saved (vm + 288) link) 0 u.mem ∧
        readLE u.mem (vm + 296) 8 = word 0 := by
  have some' : 8 ≤ depth := by omega
  induction j with
  | zero =>
    intro s b run r0 r3 items count _
    refine arrives_mono (Drop.finish b.kept code user canonical run r3) fun u ⟨run, u0, same⟩ => ?_
    rw [← same] at b count
    exact ⟨run, u0, b, count⟩
  | succ j next =>
    intro s b run r0 r3 items count slots
    refine arrives_bind (Drop.pass b.kept code user some' run r0 r3 small)
      fun t ⟨m, k, at_, t0, t3⟩ => ?_
    have b := b.turn k
    have ⟨items1, size1⟩ := items.kept k
    have source := k.source slots
    refine arrives_bind (pop_call b (.head _) at_ (by decide) nip user deep (by decide) t0 t3 items1
      small (size1.trans count) ⟨source.1.field (24 * j) 24 (by omega),
        source.2.1.field (24 * j) 24 (by omega), source.2.2.field (24 * j) 24 (by omega)⟩
      ⟨rfl, rfl, rfl⟩ (of_decide_eq_true rfl))
      fun u ⟨⟨run, _, _, _, u7⟩, e, b, items, count⟩ => ?_
    refine arrives_bind (Drop.again b.kept code user run u7) fun v ⟨run, v0, v3, same⟩ => ?_
    rw [← same] at b items count
    refine next (Nat.lt_of_succ_lt small) v (b.forget fun _ mem => .tail _ mem) run v0 v3 items
      count ?_
    rw [same]
    have le : 24 * j ≤ 24 * (j + 1) := by omega
    exact ⟨span_front source.1 le, (span_front source.2.1 le).mono fun _ h => h.grown e.grown,
      span_front source.2.2 le⟩

/-- Every run with the length of the stack as its count empties the stack. -/
theorem drop_run (enter : GoEnter p H depth 24 Drop.here btcdAMD64DropN I start s)
    (code : Linked p I start (Drop.here, btcdAMD64DropN))
    (nip : Linked p I start (btcdAMD64NipNBase, btcdAMD64NipN)) (user : Canonical p)
    (deep : 200 ≤ depth) (r0 : s.regs 0 = vm + 288) (r3 : s.regs 3 = word (n + 1))
    (small : n + 1 < 2 ^ 31)
    (items : Items p H ⟨s.regs 4, depth, 24⟩ I s.mem vm main 0 cap)
    (count : readLE s.mem (vm + 296) 8 = word (n + 1))
    (slots : Source p H ⟨s.regs 4, depth, 24⟩ s.mem main (24 * (n + 1))) :
    CheckedArrives p s fun t => Back s t ∧ t.regs 0 = 0 ∧ readLE t.mem (vm + 296) 8 = word 0 ∧
      GoEffect p writerAssert H (s.regs 4) ([(vm + 296, 8)] ++ [(s.regs 4 + 8, 16)]) 0 s.mem
        t.mem := by
  have held := enter.frame.held
  have upper : Drop.layout.top ≤ 56 + 24 := by decide
  have fits : 56 + 144 ≤ depth := deep
  obtain ⟨sp, down, run, b, close⟩ := Stage.place (L := Drop.layout) (d := 144)
    (rs := [(vm + 296, 8)]) enter fits (by decide)
  have items : Items p H ⟨sp, 144, Drop.layout.top⟩ I s.mem vm main 0 cap := by
    subst down
    exact items.within (k := 56) enter.frame fits upper
  have slots : Source p H ⟨sp, 144, Drop.layout.top⟩ s.mem main (24 * (n + 1)) := by
    subst down
    exact slots.callee (k := 56) held fits upper
  refine arrives_bind (Drop.enter b.kept code user run r0 r3 small) fun t ⟨run, t0, t3, k⟩ => ?_
  have ⟨items1, size1⟩ := items.kept k
  refine arrives_mono (drop_loop code nip user le_rfl enter.canonical (n + 1) small t (b.turn k) run
    t0 t3 items1 (size1.trans count) (k.source slots)) fun u ⟨run, u0, b, count⟩ => ?_
  have ⟨back, effect⟩ := close b run
  exact ⟨back, u0, count, effect⟩

/-- With the count zero the routine returns an error that nobody keeps. -/
theorem dropZero_run (enter : GoEnter p H depth 24 Drop.here btcdAMD64DropN I start s)
    (calls : Calls p lib H d fee) (image : Image p I start) (deep : 64 + d ≤ depth)
    (r3 : s.regs 3 = 0) (heap : H.charge 24 ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, 16)] (H.charge 24) s.mem t.mem) s := by
  have user := image.user
  have code := image.code _ (show (btcdAMD64DropNBase, btcdAMD64DropN) ∈ texts by simp [texts])
  have box := image.code _ (show (btcdAMD64ConvTBase, btcdAMD64ConvT) ∈ texts by simp [texts])
  have type := image.data _ (show (btcdAMD64ScriptErrorTypeBase, btcdAMD64ScriptErrorType) ∈
    tables by simp [tables])
  obtain ⟨sp, down, run, b, close⟩ := Stage.place (L := Drop.layout) (d := 8 + d) (rs := [])
    enter (show 56 + (8 + d) ≤ depth by omega) (by decide)
  refine .block (Drop.refuse b.kept code user (by omega) run r3) fun t ⟨m, k, at_, t0, t3⟩ => ?_
  have error : Spend.ErrorAt m (sp + word 24) 28 (Drop.here + 3389967#64) 46 :=
    ⟨known% k 24 8 (28), by rw [BitVec.add_assoc]; exact known% k 32 8 (Drop.here + 3389967#64),
      by rw [BitVec.add_assoc]; exact known% k 40 8 (46)⟩
  refine k.box calls.boxes at_ box le_rfl (by decide) type t0 t3 (by decide) (by decide) error
    (by omega) (of_decide_eq_true rfl) (by decide) fun u run k _ => ?_
  refine .block (Drop.fail k (by field_mem) code user enter.canonical run) fun v ⟨run, same⟩ => ?_
  have b := b.turn k
  rw [← same] at b
  have ⟨back, effect⟩ := close (b.weaken (more := H.charge 24) (by omega)) run
  exact .done ⟨back, effect⟩

end BtcLean.Impl.ISA.X86.PayToHash
