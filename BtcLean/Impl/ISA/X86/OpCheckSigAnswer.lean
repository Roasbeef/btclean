import BtcLean.Impl.ISA.X86.GoStores
import BtcLean.Impl.ISA.X86.OpCheckSigPush

/-!
  # The push of an answer from its test to the return on x86-64

  Checked claims:
  * Every run that knows its answer returns nil. The new top item of the stack
    is the byte one for true and the empty item for false.
-/

namespace BtcLean.Impl.ISA.X86.OpCheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.Spend (flagWord)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.SigParse (Args)

set_option maxRecDepth 32768

/-- The slice header at `slot` is the item that Script pushes for `bit`. The
byte of a true answer lies in a new object. -/
def Pushed (p : Permissions) (H : GoHeap) (bit : Bool) (slot : Word) (m heap : Memory) : Prop :=
  if bit then ∃ ptr, SliceAt heap slot ptr 1 1 ∧ New p H ptr 1 m heap ∧ Stored ptr [1] heap
  else SliceAt heap slot 0 0 0

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g link main : Word}
  {depth d n cap cost : Nat} {I : Word → Prop} {start first : Memory} {s : State} {q : Args}
  {sig : List UInt8} {rs : List (Word × Nat)} {l : Fields} {flags : Script.Flags} {bit : Bool}

/-- The new object was already free before some earlier steps. -/
theorem Pushed.before {slot : Word} {m heap : Memory} (h : Pushed p H bit slot m heap)
    (grown : H.Grown cost start m) : Pushed p H bit slot start heap := by
  cases bit with
  | false => exact h
  | true =>
    obtain ⟨ptr, header, new, stored⟩ := h
    exact ⟨ptr, header, new.before grown, stored⟩

/-- The opcode stores the byte one in the new object. -/
theorem mark (h : Kept p H layout sp g depth I start first (saved q link sig) cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpcodeCheckSig)) (user : Canonical p)
    (run : Runs (here + 2493) sp g s)
    (own : GoOwned p H ⟨sp, depth, layout.top⟩ I (s.regs 0) 1 s.mem)
    (new : New p H (s.regs 0) 1 first s.mem) :
    CheckedArrives p s fun u => Runs (here + 2512) sp g u ∧ u.regs 0 = 1 ∧
      u.regs 1 = s.regs 0 ∧ u.regs 9 = q.vm ∧ Stored (s.regs 0) [1] u.mem ∧
      GoOwned p H ⟨sp, depth, layout.top⟩ I (s.regs 0) 1 u.mem ∧
      Kept p H layout sp g depth I start first (saved q link sig) cost u.mem := by
  have ex := code.1
  have k := h
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run []
  refine k.extend user code own new.free (out := []) (fun i hi => absurd hi (Nat.not_lt_zero i))
    [1] rfl (add_zero_word _).symm (fun i hi => ?_) le_rfl (by decide)
    fun m k text own stored => ?_
  · obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    exact show (((1 : BitVec 8).zeroExtend 64 : Word) >>> (8 * 0)).truncate 8 =
      (1 : UInt8).toBitVec by decide
  go_step text 2512 run [known% k 1096 8 (q.vm)]
  exact ⟨k.get user 1096 8 (by decide), by dsimp only; decide, _, .refl,
    ⟨rfl, run.stack, run.thread, run.low, run.high⟩, rfl, rfl, rfl, stored, own, k⟩

/-- The two places outside its frame that the opcode writes: the length of the
stack and the slot of the result. -/
abbrev written (vm main : Word) (n : Nat) : List (Word × Nat) :=
  [(vm + 296, 8), (main + word (24 * n), 24)]

/-- Every run that knows its answer pushes it and returns nil. Only the answer false for a
signature that is not empty reads the mode of the script and the flags. -/
theorem push_run
    (b : Stage p H layout (written q.vm main n) sp g depth I start first (saved q link sig) cost
      s.mem)
    (site : Tested sp g q sig (if bit then 1 else 0) s ∨
      Runs (here + 2793) sp g s ∧ sig = [] ∧ bit = false)
    (code : Linked p I start (here, btcdAMD64OpcodeCheckSig)) (user : Canonical p)
    (make : Linked p I start (btcdAMD64NewObjectBase, btcdAMD64NewObject))
    (type : Constant p I start (GoType.one.base, GoType.one.image))
    (makes : GoType.Makes p lib H d) (tables : Opcodes p I start) (deep : 8 + d ≤ depth)
    (canonical : link.toNat < 2 ^ 47)
    (items : Items p H ⟨sp, depth, layout.top⟩ I s.mem q.vm main n cap)
    (count : readLE s.mem (q.vm + 296) 8 = word n)
    (untapped : bit = false → UserSpan p.readable (q.vm + 424) 8 ∧ readLE s.mem (q.vm + 424) 8 = 0)
    (flagsAt : bit = false → UserSpan p.readable q.vm 4 ∧ readLE s.mem q.vm 4 = flagWord flags)
    (room : cost + H.charge 1 ≤ H.room first) :
    Served p lib (fun u => Runs link (sp + word 1064) g u ∧ u.regs 0 = 0 ∧ u.regs 3 = 0 ∧
      Stage p H layout (written q.vm main n) sp g depth I start first [] (cost + H.charge 1)
        u.mem ∧
      readLE u.mem (q.vm + 296) 8 = word (n + 1) ∧
      Pushed p H bit (main + word (24 * n)) s.mem u.mem) s := by
  have some' : 8 ≤ depth := by omega
  have mine : (q.vm + 296, 8) ∈ written q.vm main n ∧
      (main + word (24 * n), 24) ∈ written q.vm main n := ⟨.head _, .tail _ (.head _)⟩
  have known : (1056, 8, link) ∈ saved q link sig := .head _
  rcases site with tested | ⟨run, -, rfl⟩
  · cases bit with
    | false =>
      refine .block (falsity b.kept code tested (untapped rfl) (flagsAt rfl))
        fun t ⟨run, t0, t1, t9, same⟩ => ?_
      rw [← same] at b items count
      refine .block (append b known code user canonical tables run t0 t1 t9 items count mine)
        fun u ⟨run, u0, u3, b, count, slot⟩ => .done ⟨run, u0, u3, b.weaken (by omega), count, slot⟩
    | true =>
      refine .block (truth b.kept code user some' tested) fun t ⟨at_, t0⟩ => ?_
      refine b.kept.make makes at_ make deep (by decide) type t0
        (by have := b.effect.grown.room; change 0 + H.charge 1 ≤ _; omega)
        (of_decide_eq_true rfl) (by decide) fun u run k own fresh => ?_
      refine .block (mark k code user run own fresh.toNew)
        fun v ⟨run, v0, v1, v9, stored, own', k⟩ => ?_
      obtain ⟨items', count'⟩ := items.kept k
      have c := b.turn k
      refine .block (append c.rebase known code user canonical tables run v0 v1 v9 items'
        (count'.trans count) mine) fun w ⟨run, w0, w3, e, count, slot⟩ => .done
          ⟨run, w0, w3, (c.join e).weaken (by change _ + (0 + H.charge 1) + 0 ≤ _; omega), count,
            u.regs 0, slot, (New.of_owned own' fresh.free).after e.effect.grown, fun i hi => ?_⟩
      have safe := own'.safe.2 i hi
      refine (e.effect.kept _ safe fun r mem => ?_).trans (stored i hi)
      rcases List.mem_append.mp mem with mem | mem
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl
        · exact (items.count.miss fresh.free).flip i hi
        exact (items.slot.miss fresh.free).flip i hi
      exact c.kept.clear (.owned own') r mem i hi
  refine .block (reload b.kept (.tail _ (.head _)) code user run items count)
    fun t ⟨run, t0, t2, t3, same⟩ => ?_
  rw [← same] at b items
  exact .block (drop b known code user canonical tables run t0 t2 t3 items mine)
    fun u ⟨run, u0, u3, b, count, slot⟩ => .done ⟨run, u0, u3, b.weaken (by omega), count, slot⟩

end BtcLean.Impl.ISA.X86.OpCheckSig
